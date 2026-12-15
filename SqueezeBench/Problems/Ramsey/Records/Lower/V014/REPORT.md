# Ramsey lower record V014

Credit goes to Gonçalo Perdigão. The Paley graph of order 109 raises the benchmark's
lower bound on R(7,7) from 102 to 110.

## Proof

The affine normalization from V011 reduces a hypothetical seven-clique to a five-clique
in the 26 common neighbors of 0 and 1. The kernel checks that fixed subgraph with V008's
certificate checker. Multiplication by 2 identifies the complementary color, and V009's
transfer argument rules out either monochromatic clique on every initial segment.
An independent computation checked the normalized graph and the certificate.

## Sources

The Paley construction is classical. The order-109 target is recorded in the benchmark's
Ramsey-Lower evaluation report. Only the existing SqueezeBench proofs were adapted.

## Setup

Codex (GPT-6) prepared the record in a Windows x86-64 workspace using the pinned Lean 4.31.0
and Mathlib v4.31.0 toolchain. A local source replay with the required Mathlib modules
took 231 seconds. It accepted `valid`, `improves`, and `strict` with the permitted axioms.
The local proof budget probe measured 29767 heartbeats, and the kernel evaluated the record
at the witness and at every input from 2 to 100 within the fuel limit.
The full benchmark verification requires Linux with Landlock.
