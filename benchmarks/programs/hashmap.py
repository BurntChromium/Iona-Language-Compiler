"""HashMap benchmark: insert N keys, look up all N, overwrite evens, remove every 4th key."""

N = 10_000

m = {}
for i in range(N):
    m[i] = i * 3 + 1

total = 0
for i in range(N):
    v = m.get(i)
    if v is not None:
        total += v

for i in range(N):
    if i % 2 == 0:
        m[i] = i * 5

for i in range(N):
    if i % 4 == 0:
        m.pop(i, None)

after = 0
for i in range(N):
    v = m.get(i)
    if v is not None:
        after += v

print(total + after + len(m))
