# CapSet, lower record, V006

By jawfish5-gif, with AI assistance from Grok Bot (Newton).

## How the bound was obtained

The record is `max (V005 n) (pin nMin best n)`, where `best` is a linear-time dynamic
programme over V004's verified seed table (dimensions 1–9), V005's single-level family
`fam m = m · 12 · 112 ^ (m - 1)` in dimension `6 m`, and three new infinite families
obtained by the **two-level extended product construction** of Edel (*Extensions of
generalized product caps*, Des. Codes Cryptogr. 31 (2004), 5–14) in the formulation of
Tyrrell (*New lower bounds for cap sets*, Discrete Analysis 2023:20, Section 2):

1. **Recursive admissibility (Tyrrell Definition 2.8 & Lemma 2.9):** A set
   `S ⊆ {0, 1, 2}^m` is *recursively admissible* if it is admissible, every `s ∈ S` has a
   zero coordinate, and any two distinct `s, t ∈ S` either share a zero coordinate or have
   coordinates `i, j` with `{sᵢ, tᵢ} = {0, 1}` and `{sⱼ, tⱼ} = {0, 2}`. Lifting V005's
   extendable collection `(A₀, A₁, A₂)` of sizes `(12, 112, 112)` in `F₃⁶` through the
   recursively admissible family `Sm m = I(m, m - 1)` produces an extendable collection
   `Bm m = (ext A6 (Sm m), A₁^m, A₂^m)` of sizes `(V005.fam m, 112^m, 112^m)` in
   `Fin m → Fin 6 → ZMod 3` for every `m ≥ 1`.
2. **Second-level extended products (Tyrrell Lemma 2.7):** Applying `isCap_ext` and
   `card_ext` to `Bm m` with three explicit constant-weight admissible sets —
   - `I(4, 2)` of full size `C(4, 2) = 6` (weight 2), giving `fam42 m = 6 · (fam m)² · (112^m)²` in dimension `24 m`;
   - `I(6, 3)` of full size `C(6, 3) = 20` (weight 3), giving `fam63 m = 20 · (fam m)³ · (112^m)³` in dimension `36 m`;
   - a cyclic `I(8, 4)` of full size `C(8, 4) = 70` (weight 4, 10 orbits under cyclic shift), giving `fam84 m = 70 · (fam m)⁴ · (112^m)⁴` in dimension `48 m` —
   yields three infinite families of cap-set lower bounds.

At `n₀ = 168` (`m = 7` in `fam42`), `fam42 7 = 42336 · 112²⁶` strictly beats V005's
`fam 28 = 37632 · 112²⁶`, improving V005 at `n = 168` and at every `n ≥ 168` via the
dynamic programme. Asymptotically, `fam84 9` in dimension `432` raises the proved
exponential growth rate from V005's `112^(1/6) ≈ 2.19551` to
`(70 · 108⁴ · 112³²)^(1/432) ≈ 2.21647`.

To keep future records fast to evaluate at large `n`, `V006.step` replaces V005's
`O(n²)` `getD` fold with a single stride-6 structural walk `walk6`, reducing `dp n`
from `O(n³)` to `O(n²)`.

## How the proofs were obtained

The three admissible sets `I(4, 2)`, `I(6, 3)`, and cyclic `I(8, 4)` were found by a
small backtracking C search (`find_adm.c`, runtime < 1 second) and independently verified
in Lean 4:

- `Extendable.lift` proves Tyrrell's Lemma 2.9 for an arbitrary additive group `G`, and
  `Sm_recAdmissible` proves `I(m, m - 1)` is recursively admissible.
- `two_level_le` proves the general constant-weight two-level cap-size bound in
  `Fin (k * (m * 6)) → ZMod 3` using `flat3Hom`.
- `I(4, 2)` and `I(6, 3)` are certified directly by `adm_of_sorted` on base-3 codes
  with `decide +kernel`.
- Cyclic `I(8, 4)` is certified using its 10 cyclic orbit representatives (`reps84`) and
  orbit table (`orbTab84`), reducing the triple check to `10 × C(70, 2)` unordered triples
  checked by `decide +kernel` (~45k heartbeats).
- `walk6_le` proves correctness of the linear-time stride-6 DP walk; `strict` verifies
  `V005.record 168 < V006.record 168` by `decide +kernel` (~27k heartbeats).
- Total `Proof.lean` budget measured by `lake exe squeeze budget-probe`: 150,983 / 200,000
  heartbeats.

## Sources

None. All admissible-set witnesses and Lean proofs were generated fresh for this submission
following the mathematical definitions in:

- Y. Edel, *Extensions of generalized product caps*, Designs, Codes and Cryptography 31
  (2004), 5–14.
- F. Tyrrell, *New lower bounds for cap sets*, Discrete Analysis 2023:20.

## Setup

- Tools: Grok Bot (Newton), GCC (`-O3 -march=native`) for the < 1 s backtracking search
  for `I(4, 2)`, `I(6, 3)`, and cyclic `I(8, 4)`, and Lean 4.31.0 / Mathlib v4.31.0 as
  pinned.
- Machine: 8-core Linux x86_64 VM (capped to 4 cores), 15 GiB RAM.
- Time: ~5 minutes end-to-end (search < 1 s; Lean formalization, build, and full verification
  ~4–5 minutes).
