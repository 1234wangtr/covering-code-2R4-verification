"""Check one finite instance directly. Run with Python 3.10 or later."""
import sys


def require(test, reason):
    if not test:
        raise ValueError(reason)


from itertools import combinations, product

# All nonzero linear forms over the four-bit vectors, as in Section III.
V = [v for v in range(16) if v.bit_count() >= 2]
forms = range(1, 16)
rows = [tuple((v & f).bit_count() % 2 for f in forms) for v in V]
require(len(set(rows)) == 11, "wrong number of rows")
count = 0
for cols in combinations(range(15), 3):
    values = {tuple(row[j] for j in cols) for row in rows}
    require(any(all(x in values for x in product(range(2), repeat=3)
                    if sum(x) % 2 == b) for b in (0, 1)), cols)
    count += 1
for x in [(0, 0, 0, 0, 0), (1, 0, 0, 0, 0)]:
    require(all(sum(row[j - 1] != a for j, a in zip((1, 2, 3, 4, 5), x)) > 1
                for row in rows), x)
print(f"PASS 11 x 15 array, {count} triples, two opposite-parity obstructions to P5")
