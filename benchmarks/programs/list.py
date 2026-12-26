"""Build a list of numbers, reverse it, and sum it."""

N = 2_000_000

values = [i for i in range(1, N + 1)]
values.reverse()
total = 0
for value in values:
    total += value
print(total)
