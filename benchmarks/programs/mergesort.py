"""Merge sort of pseudo-random numbers, then a position-weighted checksum of the sorted list."""


def generate(n: int, seed: int) -> list[int]:
    values = []
    for _ in range(n):
        values.append(seed % 100000)
        seed = (seed * 1103515245 + 12345) % 2147483648
    return values


def merge(a: list[int], b: list[int]) -> list[int]:
    merged = []
    i = j = 0
    while i < len(a) and j < len(b):
        if a[i] <= b[j]:
            merged.append(a[i])
            i += 1
        else:
            merged.append(b[j])
            j += 1
    merged.extend(a[i:])
    merged.extend(b[j:])
    return merged


def merge_sort(xs: list[int]) -> list[int]:
    if len(xs) < 2:
        return xs
    middle = len(xs) // 2
    return merge(merge_sort(xs[:middle]), merge_sort(xs[middle:]))


sorted_values = merge_sort(generate(100000, 7))
checksum = 0
for position, value in enumerate(sorted_values, start=1):
    checksum = (checksum + value * position) % 1000000007
print(checksum)
