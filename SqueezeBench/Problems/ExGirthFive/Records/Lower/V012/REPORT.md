# ExGirthFive lower record V012

Credit goes to Gonçalo Perdigão. A single pendant edge extends the Hoffman–Singleton
construction to 51 vertices and raises the lower bound from 175 to 176 edges.

## Proof

Each cycle of length three or four would avoid the new vertex because it has just
one neighbor. The lemmas `leaf_cliqueFree` and `leaf_noTwo` establish these two facts.
The proof maps V011's 175 numbered edges into the larger graph and adds the pendant
edge. V008's `transport_le` uses the injection to bound `f 51`.

## Sources

The graph, its girth certificate, and its edge indexing come from V011. The
[SqueezeBench evaluation report](https://github.com/leansolving/SqueezeBench/blob/main/evaluation/runs/ExGirthFive-Lower/REPORT.md)
records 176 as the known exact value for 51 vertices.

## Setup

Codex (GPT-6) prepared the record in a Windows x86-64 workspace using pinned Lean 4.31.0
and Mathlib v4.31.0. A local source replay with the required Mathlib modules took
173 seconds once the previous record was compiled. It accepted `valid`, `improves`,
and `strict` with the permitted axioms. The local proof budget probe measured 8506
heartbeats, and the kernel evaluated the record at the witness and every input from 1
to 100 within the fuel limit. The full benchmark verification requires Linux with Landlock.
