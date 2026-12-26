"""A complete binary tree built from a depth and a value, then folded into a sum."""

from __future__ import annotations

from dataclasses import dataclass


@dataclass
class Node:
    left: Node | None
    value: int
    right: Node | None


def build(depth: int, value: int) -> Node | None:
    if depth == 0:
        return None
    return Node(build(depth - 1, value * 2), value, build(depth - 1, value * 2 + 1))


def total(node: Node | None) -> int:
    if node is None:
        return 0
    return total(node.left) + node.value + total(node.right)


print(total(build(19, 1)))
