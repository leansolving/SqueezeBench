# ExC4 lower record V009

Credit goes to Gonçalo Perdigão. The record raises the lower bound from 467 to 486 edges
using a 100-vertex graph with no four-cycle.

## Proof

The witness is an induced subgraph of the orthogonal polarity graph of the projective
plane over the field with 11 elements. A local script chose 33 vertices to delete using
minimum-degree deletions with randomized tie-breaking and vertex swaps. A separate check
counted the 486 edges and verified that every pair of vertices has at most one common
neighbor. Lean checks the supplied adjacency rows and edge count with V007's `tbl_of`.
The pointwise obligations use the Core patch lemmas.

## Sources

The polarity construction is already formalized in V006 of this track. The specific
induced subgraph was generated locally. No external code was copied.

## Setup

Codex (GPT-6) prepared the record in a Windows x86-64 workspace using the pinned Lean 4.31.0
and Mathlib v4.31.0 toolchain. A local source replay with the required Mathlib modules
took 202 seconds once the previous record was compiled. It accepted `valid`, `improves`,
and `strict` with the permitted axioms. The local proof budget probe measured 51632
heartbeats, and the kernel evaluated the record at the witness and every input from 1
to 100 within the fuel limit. The full benchmark verification requires Linux with Landlock.
