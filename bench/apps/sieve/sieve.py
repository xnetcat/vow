# Sieve of Eratosthenes: the primes below 20,000,000.
# Prints how many there are, the largest, and their sum modulo 1,000,000,007.

N = 20000000


def main():
    composite = bytearray(N)
    p, sq = 2, 4
    while sq < N:
        if not composite[p]:
            composite[sq::p] = b"\x01" * len(range(sq, N, p))
        sq += p + p + 1
        p += 1
    count = last = total = 0
    for i in range(2, N):
        if not composite[i]:
            count += 1
            last = i
            total += i
    print(count, last, total % 1000000007, sep="\n")


main()
