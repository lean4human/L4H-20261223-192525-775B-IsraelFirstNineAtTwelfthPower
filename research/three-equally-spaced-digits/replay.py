from collections import Counter
from itertools import product

def expand(old, coefficients):
    result = [0] * (len(old) + len(coefficients) - 1)
    for i, x in enumerate(old):
        for j, y in enumerate(coefficients):
            result[i + j] += x * y
    return result

digits = tuple(product(range(1, 10), repeat=3))
wide = Counter()
max_block = 0
for triple in digits:
    coefficients = [1]
    for exponent in range(1, 8):
        coefficients = expand(coefficients, triple)
        if any("9" in str(c) for c in coefficients) and max(coefficients) < 10**6:
            wide[exponent] += 1
            max_block = max(max_block, max(coefficients))
            # Repack at the smallest wider gap and test against an exact power.
            radix = 10**6
            value = sum(d * radix**i for i, d in enumerate(triple))
            assert sum(c * radix**i for i, c in enumerate(coefficients)) == value**exponent
            assert "9" in str(value**exponent)
            break
    else:
        raise AssertionError(triple)
print("wide", len(digits), "triples: exponents", dict(sorted(wide.items())), "max block", max_block)

for gap in range(1, 6):
    radix = 10**gap
    narrow = Counter()
    for triple in digits:
        value = sum(d * radix**i for i, d in enumerate(triple))
        exponent = next((k for k in range(1, 8) if "9" in str(value**k)), None)
        assert exponent is not None, (gap, triple)
        narrow[exponent] += 1
    print("gap", gap, "checked", sum(narrow.values()), "max exponent", max(narrow))
powers_111 = [111**k for k in range(1, 8)]
assert all("9" not in str(p) for p in powers_111[:6]) and "9" in str(powers_111[6])
print("111 powers through first nine:", powers_111)
