# Eleven-row binary projection check and Lean 4 formalization

Verification artifacts for *Twelve Words Are Necessary and Sufficient to Cover the Binary $(2R+4)$-Cube at Radius $R$*.

- [`Twelve.lean`](Twelve.lean) — Lean 4.24.0 formalization of `Binary.twelve_exact`, `Binary.twelve_upper`, and `Binary.zero_radius` (using only Lean `Std` and standard axioms).
- [`verify.cpp`](verify.cpp) — Standalone C++20 exhaustive verifier for the 13-column exclusion (`./verify`, reference output [`expected.txt`](expected.txt) / [`run.log`](run.log)) and small-radius base cases $R=0,1,2,3$ (`./verify --bases`, reference output [`expected-bases.txt`](expected-bases.txt) / [`bases.log`](bases.log)).
- [`projections.py`](projections.py) and [`check_examples.py`](check_examples.py) — Independent Python 3.10+ finite-instance checks for the constructions in Section III.

`verify.cpp` searches for an 11 by 13 binary array with both properties below. Rows may repeat.

- **P3** requires the rows on every three columns to contain all four triples of at least one parity.
- **P5** requires the rows on every five columns to cover all 16 targets of at least one parity within Hamming distance one.

The parity can change with the projection. Before the search, the program compares two ways of testing projections on the paper's 11 by 12 and 11 by 13 examples and on a separate three-column negative control, then runs an end-to-end positive search control at target width 12.

## Build and run

Use a C++20 compiler with 32-bit or wider unsigned integers and a standard library supporting threads. From this directory, on a Unix-like system with GCC, run

```sh
g++ -O3 -march=native -std=c++20 -pthread verify.cpp -o verify
./verify
./verify --bases
lean -DwarningAsError=true Twelve.lean
```

On Windows with MinGW-w64, use `-o verify.exe` and run `.\verify.exe` in PowerShell. Omit `-march=native` for a portable build. Use `--bases` for the smaller cases. Neither mode needs input files or network access. It uses four workers and reports the same counts regardless of scheduling.

## Projection checks before the search

For each example and each size `k` in {3, 5}, the program takes every set of `k - 1` fixed columns in turn. For each remaining column, `classes` forms the union of balls about the projected rows and counts the parity classes it covers. The search routine `Graph<4>::triple` or `Graph<4>::five` then filters the pool of remaining columns in one call. A column must survive exactly when the direct count is positive.

The control repeats the example's columns cyclically over 256 positions in four 64-bit words. Copies of the fixed columns start outside the pool. It checks every output bit, including both sides of each word boundary, and the return value with the threshold set to the initial pool size. This threshold is met exactly when every candidate survives.

Each projection occurs once with each of its columns last. The `(none, one, both)` totals count each set once, when its highest-index column comes last. They give the numbers covering neither parity, exactly one parity, or both. The last-column counts include all choices of the last column, counting each candidate once regardless of its copies in the pool. The program checks all four distributions and verifies that each last-column count is `k` times the corresponding set count.

Across both examples, 1,354 calls to the bit-set routines check 11,913 distinct choices of projection and last column (1,518 for triples and 10,395 for five-sets). The 13 failing five-sets in the wider example account for all 65 rejections.

The separate P3 control uses column masks `(1080, 806, 213)`. Each pair contains all four patterns. The distinct rows are the six nonconstant triples, so the even class lacks `000` and the odd class lacks `111`. With each column last in turn, the program checks the pair and triple patterns, requires the direct test to reject the triple and verifies that the bit-set test empties a one-candidate pool and fails its threshold of one. These three checks are separate from the 11,913 above.

## End-to-end positive search control

Before starting the 13-column search, `positive_search_control` exercises the full search pipeline at target width 12 using separate local task lists and counters. First, it checks that the canonical witness `(1792, 1664, 1632, 464, 1612, 1603, 1562, 1557, 1113, 1078, 598, 569)` is obtained from the published 11 by 12 example by orienting columns to weight at most five, permuting rows, and sorting by column key, and confirms its P3 and P5 distributions `(0, 180, 40)` and `(0, 666, 126)`. It then runs the same `first` prefix generator from all 1,012 admissible masks with target width 12 (producing 58,492 tasks), requires the canonical five-column prefix `(1792, 1664, 1632, 464, 1612)` to appear uniquely with all seven remaining canonical masks retained in its candidate pool, and runs the same `Graph<B>::search` routine (graph construction, forward degree pruning, and `branch`) on that task. Finally, it verifies that the recovered 12-column array consists of distinct admissible masks and passes `direct` on all 220 triples and 792 five-sets.

## How to audit the search

1. **Normalize columns.** Deleting one bit from a full parity class of triples gives all four pairs. Each side of a column must therefore have at least two rows. Complement each column to have weight at most five. This leaves the 11-bit masks of weights two through five. Repeated columns cannot occur.
2. **Generate five-column prefixes.** Minimize the sequence of keys `2048 * weight - mask` over row and column permutations. Within identical prefix rows, pack ones into high bits. For each weight-preserving order of the selected columns, sorting the row strings gives the best row order. A future column with a strictly smaller packed key than the chosen column would improve the sequence. Keep ties and retain the original masks for future choices. Check pairs, P3 and P5 directly whenever a fixed column and one future candidate complete a projection. Keep at least `target - k` candidates after fixing `k` columns (`13 - k` in the main search).
3. **Construct one graph per prefix.** Vertices are the surviving masks in increasing numerical order. Test a pair against the prefix on all new triples and five-sets. For a given parity, the last bit of each target is prescribed by its earlier bits. The sets `yes[g]` and `no[g]` identify candidate columns taking the required bit on at least one row of mask `g`. At distance one on four bits this bit is necessary, while an exact four-bit match already covers either extension. Take the union over the two possible parities for each projection. In a forward pass discard vertices with fewer than seven remaining neighbors.
4. **Search for eight further columns.** With `d` columns still needed, delete the first vertex encountered with degree below `d - 1`. If none exists, choose a vertex of minimum degree, breaking ties by smaller mask. Branch on inclusion and exclusion. For `d > 1`, inclusion intersects the pool with the neighborhood and enforces all new projection tests using a column beyond the initial five. For `d = 1`, inclusion calls `branch` with an empty pool because the selected column completes the array. Stop if fewer than `d` candidates remain. Reaching 13 columns terminates the program with an error.

## Reference output

```text
11 x 12 P3 (none, one, both) 0 180 40, last-column checks 660, rejected 0
11 x 12 P5 (none, one, both) 0 666 126, last-column checks 3960, rejected 0
11 x 13 P3 (none, one, both) 0 189 97, last-column checks 858, rejected 0
11 x 13 P5 (none, one, both) 13 750 524, last-column checks 6435, rejected 65
11 x 3 P3 negative control, last-column checks 3, rejected 3
11 x 12 end-to-end search control: prefix found in 58492 tasks, pool retained all 7 tail columns, valid 12-column array recovered (all 220 triples and 792 five-sets pass direct checks)
13-column array checks, initial tasks 57238
weight 2 tasks 4195 max vertices 160 nodes[5..13] 3628 121324 1140119 2064083 172437 26 0 0 0
weight 3 tasks 25556 max vertices 219 nodes[5..13] 21868 972956 13467741 42402910 7263009 7281 6 0 0
weight 4 tasks 25381 max vertices 249 nodes[5..13] 21580 1039121 18027877 98975869 44336142 66402 31 0 0
weight 5 tasks 2106 max vertices 162 nodes[5..13] 1646 62105 884109 4732531 2833405 11196 0 0 0
PASS: no 11 x 13 array satisfies P3 and P5.
```

Each task is a five-column prefix, grouped by minimum column weight. The vertex maximum precedes the forward pass. The nine node counts record calls to `branch` with five through thirteen selected columns. The exclusion branch is a loop inside each call. Some tasks end in the forward pass, so the depth-five count can be smaller than the task count.

## Scope

The controls exercise the projection routines on two fixed examples and the negative triple, and exercise the full prefix-generation and graph-search pipeline at target width 12. All control task lists, candidate pools, and counts are local to the checks. The thirteen-column search starts from all eligible masks and uses no control data or classification of smaller arrays. Its conclusion applies to larger widths by deleting columns. This computation only establishes the local array obstruction. The parity extension, short-length covering bounds and deduction for general radii require the mathematical argument in the paper.

## Connection to the Lean proof

[Source](Twelve.lean) uses only Std from Lean 4.24.0. The theorem `Binary.twelve_exact` states that for every positive radius and every row count k, a binary covering matrix exists at length 2R+4 exactly when k ≥ 12. Repeating rows pads a code to k rows, and the twelve rows of the upper construction are distinct. The proof of the upper bound uses six five-bit seeds, their complements, and two constant tails. The radius-zero obstruction is also proved in Lean.

The lower bound has four explicit finite inputs. The executable checks these outside the Lean kernel. Compare the runs with [expected-bases.txt](expected-bases.txt) and [expected.txt](expected.txt).

| Lean input | Run | Test |
| --- | --- | --- |
| `¬ Possible 6 1 11` | `--bases` | Translate one center to zero. At each step branch on all centers covering a chosen uncovered point. At most seven new points can be covered per remaining center. A separate run accepts twelve centers. |
| `¬ HasShort 2` | `--bases` | Search width 9, requiring P3, P5, common row parity and coverage at radius 2. |
| `¬ HasShort 3` | `--bases` | Apply the same test at width 11 and radius 3. |
| `¬ Has13` | default | Exclude 13-column arrays using P3 and P5 alone. |

For widths 9 and 11, column complements may change the common row parity. The XOR of the column masks must be zero or the all-ones mask, so the preceding columns determine the last mask up to complement. Only one orientation has weight at most five. A target prefix of length one less than the width has a unique completion of the required parity. Its distance to a row is at most R after completion exactly when its prefix distance is at most R, since a prefix distance of R forces agreement at the omitted position. The last step can therefore reject noncovers using every prefix, even without testing all last-column projections.

The Lean proof applies the projection argument at radii 2 and 3 and then uses strong induction. Every larger counterexample would produce the excluded 13-column array. The C++ searches and their symmetry reductions remain part of the computational proof.
