# ExGirthFive lower record V013

The record improves at 70 of the sizes `n <= 100` and at 90 sizes below 200, the largest being 122. Some values:

| n | 13 | 16 | 20 | 24 | 28 | 32 | 33 | 52 | 53 | 54 | 64 | 72 | 82 | 90 | 94 | 100 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| V012 | 20 | 27 | 40 | 51 | 66 | 82 | 86 | 175 | 175 | 175 | 186 | 195 | 246 | 294 | 318 | 357 |
| V013 | 21 | 28 | 41 | 54 | 68 | 85 | 87 | 178 | 181 | 185 | 229 | 269 | 319 | 363 | 383 | 418 |

For `n <= 20`, and at 50, 53 and 54, the record equals the values listed in this problem's README.

## How the bound was obtained

- **Graphs up to 100 vertices.** A local search over graphs with no triangle and no 4-cycle: it
  adds a random edge, removes one random edge from each short cycle that this closes, and accepts
  a loss of one or two edges with a falling probability. Sizes above 50 start from the
  Hoffman-Singleton graph with isolated vertices added. Above 54 vertices the values are only what
  runs of about a minute found, so they are probably not best possible.
- **Removing a vertex.** Some vertex has degree at most `2 m / n`, so
  `f (n - 1) >= m - floor (2 m / n)`. The record applies this up to 3 times.
- **Adding a vertex of degree one** gives `f (n + 1) >= f n + 1`, used for the sizes just above 100 and 114.

We make no claim that any of these values is new to mathematics.
Open pull request 15 has the same version number. Its gains begin at `n = 78` and come from
projective planes; this record's gains at smaller sizes do not overlap with it.

## Proof

`ok` checks an `n^2`-bit adjacency mask. For each vertex `x` it walks over the neighbours of `x`
and checks that their rows, without `x`, are disjoint from each other and from the row of `x` and
its neighbours. That is one step per edge end instead of one per pair of vertices, and it rules out triangles
and 4-cycles together. Edges are counted by clearing the lowest one of each row.
`del_le` and `leaf_le` prove the two general steps. `budget-probe` measured 141085 heartbeats in total.

## Setup

Claude Code (Claude Opus 5.6) wrote the search program and the Lean files, working for Sean
Bearden, in a 4-core Linux container, in about two hours. Computation outside Lean: the local
search, about two core-hours.

## Sources

- Lean code reused: V008's `transport_le` family and V012 of this track.
- The Hoffman-Singleton graph (its standard pentagon-pentagram description).
- Known values: this problem's README.
- No outside code or graph data was used.
