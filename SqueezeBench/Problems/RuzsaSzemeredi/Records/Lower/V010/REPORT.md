# RuzsaSzemeredi lower record V010

Credit goes to Gonçalo Perdigão. At 13 vertices the record raises the lower bound from
7 to 10 triangles in a locally linear graph.

## Proof

A local randomized greedy search selected ten triples of the thirteen vertices. It added
a triple only when its new edges had no previous occurrence and introduced no other
triangle. The adjacency rows were independently checked for one common neighbor per edge
and encoded as a single natural number. V009's `MaskOk` and `ll_gM` verify local linearity.
The edge count of 30 and `LocallyLinear.card_edgeFinset` give ten triangles.

## Sources

The benchmark's problem README reports the value 10 from exhaustive search. The explicit
witness here was generated locally. No outside code or data was copied.

## Setup

Codex (GPT-6) prepared the record in a Windows x86-64 workspace using the pinned Lean 4.31.0
and Mathlib v4.31.0 toolchain. A local source replay with the required Mathlib modules
took 234 seconds. It accepted `valid`, `improves`, and `strict` with the permitted axioms.
The local proof budget probe measured 3567 heartbeats, and the kernel evaluated the record
at the witness and at every input from 3 to 100 within the fuel limit.
The full benchmark verification requires Linux with Landlock.
