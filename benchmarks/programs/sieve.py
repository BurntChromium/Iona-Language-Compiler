"""Count the primes up to N with the sieve of Eratosthenes, over a list of flags."""

N = 200_000

flags = [True] * N
flags[0] = flags[1] = False
i = 2
while i * i < N:
    if flags[i]:
        for j in range(i * i, N, i):
            flags[j] = False
    i += 1
print(sum(flags))
