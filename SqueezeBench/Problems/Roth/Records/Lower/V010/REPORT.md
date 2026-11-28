# Roth lower record V010

Credit goes to Gonçalo Perdigão. At 233, a published set of 46 elements raises the
lower bound from 44 to 46.

## Proof

V009's linear bitset check verifies that the displayed set contains no nontrivial
three-term arithmetic progression. V004's `below_le` turns the certified set into the
bound for `f`. The Core patch lemmas give validity and both comparisons.

## Sources

William Gasarch, James Glenn and Clyde P. Kruskal, [Finding Large 3-free Sets I: The Small n Case](https://www.cs.umd.edu/~kruskal/papers/threefree.pdf), JCSS 74 (2008), 628–655.
The 46 integers are numerical data from the paper. No outside code was copied.

## Setup

Codex (GPT-6) prepared the record in a Windows x86-64 workspace using the pinned Lean 4.31.0
and Mathlib v4.31.0 toolchain. A local source replay with the required Mathlib modules
took 196 seconds. It accepted `valid`, `improves`, and `strict` with the permitted axioms.
The local proof budget probe measured 1593 heartbeats, and the kernel evaluated the record
at the witness and every input from 1 to 100 within the fuel limit.
The full benchmark verification requires Linux with Landlock.
