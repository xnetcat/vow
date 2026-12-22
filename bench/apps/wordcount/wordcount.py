# Word frequencies: generates about 12 MB of text, counts its words in an open-addressing
# hash table with linear probing, and prints the ten most frequent.
import re

WORDS = 2000000
SLOTS = 65536


def nxt(x):
    return (x * 1366 + 150889) % 714025


# A consonant-like letter b..u and one of a..e, for 0 <= k < 100.
SYLLABLES = [bytes((98 + k // 5, 97 + k % 5)) for k in range(100)]


# Word number `number` (below 30,000): two syllables, or three from 10,000 on.
def word(s, number):
    s += SYLLABLES[number % 100]
    rest = number // 100
    s += SYLLABLES[rest % 100]
    if number >= 10000:
        s += SYLLABLES[rest // 100]


# Half of the words are among 100, three in ten among 3,000, the rest among 30,000.
def text(words):
    s = bytearray()
    x = 5
    for i in range(words):
        y = nxt(x)
        x = nxt(y)
        kind = y % 10
        word(s, x % (100 if kind < 5 else 3000 if kind < 8 else 30000))
        s.append(10 if i % 12 == 11 else 32)
    return bytes(s)


def count_words(t, starts, lens, hashes, counts):
    # `re` finds the words, as a Python programmer would; the hash is the same.
    for match in re.finditer(rb"[a-z]+", t):
        start, end = match.span()
        w = t[start:end]
        h = 0
        for c in w:
            h = h * 31 + c
        length = end - start
        i = h % SLOTS
        while True:
            if not counts[i]:
                starts[i] = start
                lens[i] = length
                hashes[i] = h
                counts[i] = 1
                break
            if hashes[i] == h and lens[i] == length and t[starts[i] : starts[i] + length] == w:
                counts[i] += 1
                break
            i = (i + 1) % SLOTS


# Prints the ten most frequent words (earlier words first among equals).
def top(t, starts, lens, counts, left):
    limit, after = 1000000000, -1
    for _ in range(left):
        best = -1
        for i in range(SLOTS):
            c = counts[i]
            if not c or not (after < starts[i] if c == limit else c < limit):
                continue
            if best < 0 or (starts[i] < starts[best] if c == counts[best] else counts[best] < c):
                best = i
        if best < 0:
            break
        s = starts[best]
        print(t[s : s + lens[best]].decode("ascii"), counts[best])
        limit, after = counts[best], s


def main():
    t = text(WORDS)
    print(len(t))
    starts, lens = [0] * SLOTS, [0] * SLOTS
    hashes, counts = [0] * SLOTS, [0] * SLOTS
    count_words(t, starts, lens, hashes, counts)
    print(sum(counts), SLOTS - counts.count(0), sep="\n")
    top(t, starts, lens, counts, 10)


main()
