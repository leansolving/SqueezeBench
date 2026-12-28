# RuzsaSzemeredi lower record V011

The record improves at 84 of the sizes `n <= 100` and at most larger ones we computed. Some values:

| n | 5 | 8 | 12 | 14 | 20 | 24 | 26 | 32 | 40 | 50 | 64 | 100 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| V010 | 1 | 1 | 7 | 7 | 15 | 21 | 21 | 46 | 52 | 91 | 126 | 285 |
| V011 | 2 | 4 | 9 | 12 | 22 | 32 | 40 | 55 | 81 | 115 | 168 | 360 |

For `n <= 13` the record now equals the exhaustive values in this problem's README.

## How the bound was obtained

- **Graphs up to 64 vertices.** A local search over sets of triples in which each covered pair
  lies in one triple and no other triangle appears: it inserts a random triple, removes the ones
  in conflict, and accepts a loss of one or two triangles with a falling probability. Up to 36
  vertices two or more runs with different seeds or lengths gave the same value; above that
  longer runs still gained a little, so those values are probably not best possible.
- **Removing a vertex.** Some vertex lies in at most `3 t / n` of the `t` triangles. Removing it,
  with the edge opposite to it in each of its triangles, leaves a locally linear graph, so
  `f (n - 1) >= t - floor (3 t / n)`. The record applies this up to 8 times.
- **Products and disjoint unions** are V009's lemmas, applied to the new table.

The values at 13, 15 and 27 are those of V009 and V010. We make no claim that the other values are new to mathematics.
Open pull request 18 reaches the same values at 14 and 26 by removing a vertex from V009's graphs.

## Proof

`ok` checks an adjacency mask in V009's format in `n^2` steps instead of `n^3`: the common
neighbours of two vertices are the meet of two rows, and a power of two means exactly one.
The edges are counted by degrees. `cut_ll` and `del_le` prove the vertex removal.
`budget-probe` measured 164793 heartbeats in total.

## Setup

Claude Code (Claude Opus 5.6) wrote the search program and the Lean files, working for Sean
Bearden, in a 4-core Linux container, in about two hours. Computation outside Lean: the local
search, about one core-hour.

## Sources

- Lean code reused: V009 (operations and mask format) and V010 of this track.
- Exhaustive values: this problem's README.
- No outside code or graph data was used.
