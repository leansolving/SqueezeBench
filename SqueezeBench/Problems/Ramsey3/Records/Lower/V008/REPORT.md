# Ramsey3 lower record V008

The record now equals the known `R(3,k)` for every `k <= 9` (18, 23 and 28 at `k = 6, 7, 8`, before
16, 19 and 22). It also improves at infinitely many `k`, because the base of V006's recursion
now grows by 45 vertices per 10 of independence number instead of 35 per 8.

| k | V007 | V008 | known |
|---|---|---|---|
| 6 | 16 | 18 | 18 |
| 7 | 19 | 23 | 23 |
| 8 | 22 | 28 | 28 |
| 10 | 38 | 39 | 40 to 41 |
| 11 | 41 | 46 | at least 47 |

## How the graphs were found

- 17 vertices (independence number 5) and 22 vertices (6): one Boolean variable per class of
  edges under a cyclic symmetry, a clause for every triangle, and clauses for independent sets
  added when a solver's answer contained one. Solvers: SpinSAT 0.5.19 (integrates the
  differential equations of a digital memcomputing machine) and Kissat (sc2026). Both found
  graphs of both sizes; the two used here are SpinSAT's.
- 27 vertices (7): one variable per edge, all 2,223,000 clauses, solved by YalSAT.
- 38 vertices (9) and 45 vertices (10): exhaustive search over the triangle-free circulant graphs.

None of these values is new mathematics. The graphs were not copied from a published list.

## Proof

`noK` walks a fixed vertex list and certifies that no `k` vertices are pairwise unrelated,
stopping when fewer than `k` candidates remain. The kernel runs it on the adjacency matrix of
each solver graph, and on the non-neighbours of `0` for the two circulants. The base is a
knapsack of disjoint unions; union and fibration lemmas are those of V005 and V006.
`budget-probe` measured 78749 heartbeats in total.

## Setup

Claude Code (Claude Opus 5.6) wrote the search programs and the Lean files, working for Sean
Bearden, in a 4-core Linux container, in one session of under two hours. Computation outside Lean: the
searches above.

## Sources

- Known values: S. Radziszowski, *Small Ramsey Numbers*, Electronic Journal of Combinatorics,
  Dynamic Survey DS1, as quoted in this problem's README.
- Solvers used to find graphs (no code taken): SpinSAT, https://github.com/seanbearden/SpinSAT
  (MIT); Kissat as entered in SAT Competition 2026; YalSAT,
  https://github.com/arminbiere/yalsat at a0fd39f.
- Lean code reused: V005, V006 and V007 of this track.
