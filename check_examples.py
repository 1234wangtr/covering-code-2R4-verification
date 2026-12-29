"""Check finite arithmetic and examples in the two ISIT manuscripts.

Python 3.10+, standard library. For the 13-column exclusion see verify.cpp.
These computations do not prove the asymptotic or projection arguments.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import log2


def require(condition, message):
    if not condition:
        raise ValueError(message)


def diagonal():
    x = F(3, 8)
    require(x*(1+x)**3 < 1 and (1+x)**3/x == F(1331, 192) < 8,
            "diagonal matching estimate")
    x = F(2, 13)
    require(x*(1+x)**3 < 1, "cutoff monotonicity")
    require(15**30 < 2**21 * 13**26, "first-round junction")
    require(3**63 < 2**100, "entropy comparison")
    require(F(4, 3)**8 < 3**3, "first-round geometric factor")
    require(F(4, 3)**4 / 3 * F(15, 16)**2 == F(25, 27) < 1,
            "second-round geometric factor")
    E = 2 - 0.75 * log2(3)
    print(f"Diagonal constants OK. H_2(1/4) = {E:.10f}, reciprocal = {1/E:.10f}")


def dist(x, code):
    return min((x ^ y).bit_count() for y in code)


def prefixes():
    a = (0, 1, 2, 15, 23, 28)
    b = (7, 12, 20, 25, 26, 27)
    freq = Counter((dist(x, a), dist(x, b)) for x in range(32))
    require(freq == {(0, 1): 3, (0, 2): 3, (1, 0): 3, (1, 1): 20, (2, 0): 3},
            "distance pairs for the upper bound")
    print("Binary prefix distances OK.", sorted(freq.items()))


def parity_counts(cols, j):
    # Use literal distances to all targets, independently of the C++ search.
    # At even widths, both parities must pass to cover the whole smaller cube.
    radius = j // 2 - 1
    classes = [tuple(t for t in range(1 << j) if t.bit_count() % 2 == b)
               for b in range(2)]
    counts = Counter()
    for masks in combinations(cols, j):
        rows = {sum(((mask >> i) & 1) << k for k, mask in enumerate(masks))
                for i in range(11)}
        counts[sum(all(dist(x, rows) <= radius for x in cs) for cs in classes)] += 1
    return counts


def check_thirteen():
    # Section III-B. This example passes the weaker tests but fails P5.
    cols = (237, 599, 696, 820, 842, 930, 1182, 1574, 1595, 1728, 1804, 1912, 1921)
    expected = {2: {2: 78}, 3: {1: 189, 2: 97}, 4: {2: 715},
                5: {0: 13, 1: 750, 2: 524}}
    for j, freq in expected.items():
        actual = parity_counts(cols, j)
        require(actual == freq, f"thirteen columns, width {j}")
        print(f"11 x 13 example at width {j}, covered parities:", dict(sorted(actual.items())))
    selected = (237, 599, 930, 1182, 1912)
    require(set(selected) <= set(cols), "indicated subarray")
    weights = [sum((col >> row) & 1 for col in selected) for row in range(11)]
    require(set(weights) == {2, 3}, "opposite-parity targets 00000 and 11111")


def projections():
    cols = (7, 11, 51, 92, 403, 707, 849, 866, 1234, 1249, 1347, 1555)
    for j, expected in ((3, {1: 180, 2: 40}), (5, {1: 666, 2: 126})):
        actual = parity_counts(cols, j)
        require(actual == expected, f"twelve columns, P{j}")
        print(f"11 x 12 control P{j} OK.", dict(actual))
    pts = [v for v in range(16) if v.bit_count() >= 2]
    forms = {a: sum(((a & v).bit_count() % 2) << i for i, v in enumerate(pts))
             for a in range(1, 16)}
    require(not parity_counts(tuple(forms.values()), 3)[0], "linear forms, P3")
    example = [forms[a] for a in (1, 2, 3, 4, 5)]
    require(parity_counts(example, 5)[0] == 1, "linear forms, failure of P5")
    print("11 x 15 example satisfies P3 and fails P5 on the displayed five forms.")


if __name__ == "__main__":
    diagonal()
    prefixes()
    projections()
    check_thirteen()
