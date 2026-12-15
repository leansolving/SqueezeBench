# Golomb upper record V014

Credit goes to Gonçalo Perdigão. The record extends the certified table beyond 100 marks
using a published ruler. At 101 marks, the new upper bound is 8897.

## Proof

- `f101` supplies the published 101-mark ruler to V007's `f_le_of_rulerCheck`.
  The kernel checks the given marks, including the Sidon property.
- `valid`, `improves`, and `strict` use the upper-bound point patch lemmas from Core.

An independent script checked all 5050 positive differences of the witness for uniqueness.
The Lean proof checks the supplied data. It performs no search for rulers.

## Local certificate checks

Lean 4.31.0 checked the 101-mark witness independently of the benchmark imports. It also
checked the correctness of a separate row-based Sidon checker and the supplied ruler
certificates and resulting bounds for every mark count from 101 to 125. The checker
maintains bitsets of the marks and sums in a suffix. Prepending a mark shifts the new mark bitset by that mark and
tests the resulting row for overlap with the previous sums. The proof characterizes
acceptance as distinct marks and the Sidon property. The soundness proof and the
101-mark certificate use `propext` and `Quot.sound`.

The project's budget probe measured 8002 heartbeats for the legacy full check at 101
marks and 246 for the row-based full check on the same list. The checker and its
correctness lemmas took 2006 heartbeats. The 25 standalone certificates and their
list definitions took 29327 heartbeats in total.

The V014 record is the single-point patch. The row-based checker and additional ruler
certificates are local experiments outside the record directory.

The pinned Lean kernel accepted `valid`, `improves`, and `strict` in a local replay of
the source with the needed Mathlib modules. The replay took 368 seconds, including the
additional research checks. It evaluated V013 to 10099 and V014 to 8897 at 101 marks,
checked every input from 1 to 100 within the fuel limit, and measured 9740 heartbeats
for this `Proof.lean`. The three obligations use only `propext`, `Classical.choice`,
and `Quot.sound`.

The research replay also proved the classical Bose–Chowla bound
`f m ≤ (m - 1) * (q ^ 2 - 1) / q` for a prime power `q` and `1 ≤ m ≤ q`.
At `q = m = 121` it yields 14519, while the published ruler certifies 13280.
A local search for shorter rulers by relocating one or two marks of the published
lists from 101 to 125 found no improvement.

## Sources

- Tomas Rokicki and Gil Dogon, [Larger Golomb Rulers (2016)](https://www.gathering4gardner.org/g4g12gift/Rokicki_Dogon-Larger_Golomb_Rulers.pdf).
  The 101-mark ruler comes from the authors' [rulers-all-00 archive](https://cube20.org/golomb/rulers-all-00.zip),
  SHA-256 `46882140622d84b005b98423d293d44e156992850b59140994b2bfe63f3cad02`.
  The archive is cited as numerical data. The authors' site gives no explicit data license.
- R. C. Bose and S. Chowla, [Theorems in the Additive Theory of Numbers](https://www.cs.umd.edu/users/gasarch/COURSES/858/S13/BoseChowla.pdf),
  Corollary 2. The scratch proof reuses the prime-field Bose–Chowla argument in V009
  and the finite-field embeddings in V011.

## Setup

Codex (GPT-6) prepared the record in a Windows x86-64 workspace. The repository pins Lean
4.31.0 and Mathlib v4.31.0. Full benchmark verification requires a non-root Linux
environment with Landlock.
