"""An expression tree built from a depth and a seed, then evaluated modulo a prime."""

from __future__ import annotations

from dataclasses import dataclass

MODULUS = 1_000_003


@dataclass
class Lit:
    value: int


@dataclass
class Add:
    left: Expr
    right: Expr


@dataclass
class Mul:
    left: Expr
    right: Expr


Expr = Lit | Add | Mul


def build(depth: int, seed: int) -> Expr:
    if depth == 0:
        return Lit(seed % 1000)
    if seed % 2 == 0:
        return Add(build(depth - 1, seed * 3 + 1), build(depth - 1, seed + 7))
    return Mul(build(depth - 1, seed * 3 + 2), build(depth - 1, seed + 5))


def evaluate(expr: Expr) -> int:
    match expr:
        case Lit(value):
            return value
        case Add(left, right):
            return (evaluate(left) + evaluate(right)) % MODULUS
        case Mul(left, right):
            return (evaluate(left) * evaluate(right)) % MODULUS


print(evaluate(build(17, 1)))
