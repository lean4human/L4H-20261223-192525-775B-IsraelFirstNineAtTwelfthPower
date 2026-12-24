from itertools import product
from math import comb
from time import perf_counter

start = perf_counter()
histogram = [0] * 11
largest_block = 0
largest_small_position = 0
triples = 0
for a, b in product(range(1, 10), repeat=2):
    for k in range(1, 11):
        blocks = [comb(k, j) * a ** (k-j) * b**j for j in range(k+1)]
        if max(blocks) < 10**8 and any("9" in str(c) for c in blocks[:4]):
            histogram[k] += 1
            largest_block = max(largest_block, max(blocks))
            break
    else:
        raise AssertionError((a, b))
    for e in range(1, 8):
        low = a + b * 10**e
        cutoff = 3*e + 8
        choices = [(i,k) for k in range(1,11)
                   for i,d in enumerate(reversed(str(low**k))) if d == "9" and i < cutoff]
        position, k = min(choices)
        largest_small_position = max(largest_small_position, position)
        triples += 1

print("Large gaps, all 81 pairs, by first certifying exponent:", histogram[1:])
print("Maximum coefficient in chosen expansions:", largest_block)
print("Small gaps, all", triples, "cases. Maximum witness position:", largest_small_position)
for a, b, e, tail, trailing in [(1, 2, 1, 7, 0), (1, 2, 8, 7, 3), (5, 6, 12, 23456, 5)]:
    cutoff = 3 * e + 8
    prefix = a + b * 10**e
    full = (prefix + tail * 10**cutoff) * 10**trailing
    k = next(k for k in range(1, 11) if "9" in str(prefix**k % 10**cutoff))
    i = next(i for i in range(cutoff) if prefix**k // 10**i % 10 == 9)
    original = prefix**k // 10**i % 10
    extended = full**k // 10**(i + trailing*k) % 10
    assert original == extended == 9
    print(f"Positions 0,{e}, cutoff {cutoff}, tail {tail}, trailing zeros {trailing}: "
          f"power {k}, digits {original} and {extended}")
print("Completed in", round(perf_counter()-start, 4), "seconds")
