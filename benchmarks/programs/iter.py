"""Iteration benchmark: populate N integers and run sum, count, map, and filter."""

N = 50_000

xs = list(range(N))
total = sum(xs)
evens = sum(1 for x in xs if x % 2 == 0)
doubled = [x * 2 for x in xs]
upper = [x for x in xs if x >= 25_000]
print(total + evens + len(doubled) + len(upper))
