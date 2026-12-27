#!/usr/bin/env python3
"""Lists the declarations in crates/*/src that look alike, for a human to judge.

What it does: extracts the declarations `fn`, `struct`, `enum`, `trait` and `const` from every
crate's `src` tree, skipping each file's `#[cfg(test)]` module. It then compares two lists:

- names, within a kind, by Levenshtein similarity (1.0 is the same name);
- bodies, within a kind, by token sequence, with local identifiers renamed in order of first use,
  so the same code under different local names scores as identical. Bodies with fewer tokens
  than --min-tokens are not compared, since short bodies match by chance.

Pairs whose lengths differ widely are skipped before the costly comparison. The top N pairs of
each list are printed with file:line for both declarations.

Passing is not evidence of no duplication. A clean list says only that no pair scored high on
these two measures. Duplication that is subtle, such as one rule computed in two layers with
different names, different shapes or different types, scores low here and must be found by
reading the code. Conversely, a high score is a lead to read, not a verdict: a short or generic
name, or a body that is a common idiom, scores high and is often fine.

Standard library only. Usage:

    python3 scripts/similar_decls.py [--top N] [--min-tokens N] [--root DIR]
"""

import argparse
import heapq
import os
import re
import sys
from collections import Counter

KINDS = ("fn", "struct", "enum", "trait", "const")

# Tokens: comments are dropped, string literals become one token, identifiers and numbers are
# whole tokens, and the two-character operators are kept together.
TOKEN = re.compile(
    r'"(?:\\.|[^"\\])*"'
    r"|//[^\n]*"
    r"|/\*.*?\*/"
    r"|[A-Za-z_]\w*"
    r"|\d\w*"
    r"|->|=>|::|==|!=|<=|>=|&&|\|\||\.\."
    r"|\S",
    re.S,
)

# Tokens after which a keyword starts an item, rather than being part of a type or an expression.
ITEM_START_PREV = {"", "}", ";", "]", "{", ")", "pub", "unsafe", "async", "const", "extern"}


class Decl:
    __slots__ = ("kind", "name", "path", "line", "tokens", "shape")

    def __init__(self, kind, name, path, line, tokens):
        self.kind = kind
        self.name = name
        self.path = path
        self.line = line
        self.tokens = tokens
        self.shape = None  # filled by normalize()


def tokenize(text):
    """Returns (token, line) pairs, with comments removed."""
    out = []
    for match in TOKEN.finditer(text):
        tok = match.group(0)
        if tok.startswith("//") or tok.startswith("/*"):
            continue
        if tok.startswith('"'):
            tok = '"S"'
        line = text.count("\n", 0, match.start()) + 1
        out.append((tok, line))
    return out


def declarations(path, text):
    """Every declaration of the kinds above in one file, outside its test module."""
    cut = text.find("#[cfg(test)]")
    if cut >= 0:
        text = text[:cut]
    toks = tokenize(text)
    words = [t for t, _ in toks]
    found = []
    for i, (tok, line) in enumerate(toks):
        prev = words[i - 1] if i > 0 else ""
        if tok not in KINDS or prev not in ITEM_START_PREV:
            continue
        kind = tok
        j = i + 1
        if kind == "const" and j < len(words) and words[j] == "fn":
            kind = "fn"
            j += 1
        if j >= len(words) or not re.fullmatch(r"[A-Za-z_]\w*", words[j]):
            continue
        name = words[j]
        if kind == "const" and name in ("_", "mut"):
            continue
        body = body_tokens(words, j + 1)
        if body is None:
            continue  # a signature without a body, such as a trait method
        found.append(Decl(kind, name, path, line, body))
    return found


def body_tokens(words, start):
    """The tokens from `start` through the end of the item, or None if it has no body.

    The item ends at a `;` outside brackets, or at the brace that closes its first brace block.
    """
    depth = 0
    i = start
    n = len(words)
    while i < n:
        w = words[i]
        if w in "([":
            depth += 1
        elif w in ")]":
            depth -= 1
        elif depth == 0 and w == ";":
            return words[start:i] if i > start else None
        elif depth == 0 and w == "{":
            brace = 0
            k = i
            while k < n:
                if words[k] == "{":
                    brace += 1
                elif words[k] == "}":
                    brace -= 1
                    if brace == 0:
                        return words[start:k + 1]
                k += 1
            return words[start:]
        i += 1
    return None


def normalize(body):
    """Renames local identifiers to $0, $1, ... in order of first use.

    Locals are the names bound by `let`, `for`, and the parameters of the item's own signature.
    Closure parameters and match bindings are not recognised, so their bodies compare as written.
    """
    locals_ = []
    seen = set()

    def bind(name):
        if name not in seen and name not in ("self", "_", "mut", "ref"):
            seen.add(name)
            locals_.append(name)

    n = len(body)
    for i, w in enumerate(body):
        if w in ("let", "for") and i + 1 < n:
            j = i + 1
            if body[j] in ("mut", "ref"):
                j += 1
            if j < n and re.fullmatch(r"[A-Za-z_]\w*", body[j]):
                bind(body[j])
    # Signature parameters: the identifiers before `:` at parenthesis depth one.
    depth = 0
    for i, w in enumerate(body):
        if w == "(":
            depth += 1
        elif w == ")":
            depth -= 1
            if depth == 0:
                break
        elif depth == 1 and w == ":" and i > 0 and re.fullmatch(r"[A-Za-z_]\w*", body[i - 1]):
            bind(body[i - 1])
    mapping = {name: "$%d" % index for index, name in enumerate(locals_)}
    out = []
    for i, w in enumerate(body):
        prev = body[i - 1] if i > 0 else ""
        if w in mapping and prev not in (".", "::"):
            out.append(mapping[w])
        else:
            out.append(w)
    return out


def levenshtein(a, b):
    if len(a) < len(b):
        a, b = b, a
    previous = list(range(len(b) + 1))
    for i, ca in enumerate(a, 1):
        current = [i]
        for j, cb in enumerate(b, 1):
            current.append(min(previous[j] + 1, current[j - 1] + 1, previous[j - 1] + (ca != cb)))
        previous = current
    return previous[-1]


def top_pairs(items, score, limit):
    """The `limit` highest-scoring pairs; `score` returns None to skip a pair."""
    heap = []
    for i in range(len(items)):
        for j in range(i + 1, len(items)):
            value = score(items[i], items[j])
            if value is None:
                continue
            entry = (value, i, j)
            if len(heap) < limit:
                heapq.heappush(heap, entry)
            elif entry > heap[0]:
                heapq.heapreplace(heap, entry)
    return sorted(heap, reverse=True)


def name_pairs(decls, limit, same_names):
    by_kind = {}
    for d in decls:
        by_kind.setdefault(d.kind, []).append(d)
    results = []
    for kind, group in sorted(by_kind.items()):
        group.sort(key=lambda d: len(d.name))

        def score(a, b, _g=group):
            la, lb = len(a.name), len(b.name)
            longest = max(la, lb)
            if a is b or lb - la > max(2, 0.4 * longest):
                return None
            if a.name == b.name and not same_names:
                return None
            distance = levenshtein(a.name, b.name)
            return 1.0 - distance / longest

        for value, i, j in top_pairs(group, score, limit):
            results.append((value, kind, group[i], group[j]))
    results.sort(key=lambda r: r[0], reverse=True)
    return results[:limit]


def body_pairs(decls, limit, min_tokens):
    from difflib import SequenceMatcher

    by_kind = {}
    for d in decls:
        if len(d.tokens) >= min_tokens:
            d.shape = normalize(d.tokens)
            by_kind.setdefault(d.kind, []).append(d)
    results = []
    for kind, group in sorted(by_kind.items()):
        group.sort(key=lambda d: len(d.shape))
        counts = [Counter(d.shape) for d in group]
        sizes = [len(d.shape) for d in group]

        # Pairs are formed only with bodies of similar size: the window for body i is
        # the bodies whose token count is within 0.7x to 1/0.7x of its own.
        heap = []
        for i in range(len(group)):
            for j in range(i + 1, len(group)):
                if sizes[j] * 0.7 > sizes[i]:
                    break
                cutoff = heap[0][0] if len(heap) >= limit else -1.0
                # quick_ratio is an upper bound on the ratio: skip pairs that cannot reach the cutoff.
                shared = sum((counts[i] & counts[j]).values())
                bound = 2.0 * shared / (sizes[i] + sizes[j])
                if bound <= cutoff:
                    continue
                value = SequenceMatcher(None, group[i].shape, group[j].shape, autojunk=False).ratio()
                entry = (value, i, j)
                if len(heap) < limit:
                    heapq.heappush(heap, entry)
                elif entry > heap[0]:
                    heapq.heapreplace(heap, entry)
        for value, i, j in sorted(heap, reverse=True):
            results.append((value, kind, group[i], group[j]))
    results.sort(key=lambda r: r[0], reverse=True)
    return results[:limit]


def collect(root):
    decls = []
    crates = os.path.join(root, "crates")
    for crate in sorted(os.listdir(crates)):
        src = os.path.join(crates, crate, "src")
        if not os.path.isdir(src):
            continue
        for dirpath, _, files in os.walk(src):
            for name in sorted(files):
                if not name.endswith(".rs"):
                    continue
                path = os.path.join(dirpath, name)
                with open(path, encoding="utf-8") as handle:
                    text = handle.read()
                rel = os.path.relpath(path, root)
                decls.extend(declarations(rel, text))
    return decls


def where(d):
    return "%s:%d" % (d.path, d.line)


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--top", type=int, default=30, help="pairs to print for each list")
    parser.add_argument("--min-tokens", type=int, default=15, help="smallest body compared")
    parser.add_argument(
        "--same-names",
        action="store_true",
        help="also list pairs with identical names (NONE, ALL, new, fmt ...), which are mostly coincidence",
    )
    parser.add_argument(
        "--root",
        default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        help="repository root (default: the parent of scripts/)",
    )
    args = parser.parse_args(argv)

    decls = collect(args.root)
    print("declarations: %d" % len(decls))
    for kind in KINDS:
        print("  %-6s %d" % (kind, sum(1 for d in decls if d.kind == kind)))
    print()
    print("NOTE: passing is not evidence of no duplication; read the code as well.")
    print()

    print("== top %d name pairs (1.0 = same name; identical names are left out unless --same-names)"
          % args.top)
    for value, kind, a, b in name_pairs(decls, args.top, args.same_names):
        print("%.2f  %-6s %s (%s)  <->  %s (%s)" % (value, kind, a.name, where(a), b.name, where(b)))
    print()

    print("== top %d body pairs (ratio over tokens, locals renamed; bodies of %d+ tokens)"
          % (args.top, args.min_tokens))
    for value, kind, a, b in body_pairs(decls, args.top, args.min_tokens):
        print("%.2f  %-6s %s (%s)  <->  %s (%s)" % (value, kind, a.name, where(a), b.name, where(b)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
