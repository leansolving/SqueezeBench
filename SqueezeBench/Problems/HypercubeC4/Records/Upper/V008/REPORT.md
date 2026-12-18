# HypercubeC4, upper record, V008

By nahrun1682.

## The bound

    record n = min (V007.record n) (v n),
    v n = V007.record n                          for n < 12,
          bound n                                for 12 ≤ n < 30,
          min (bound n) (boundB n)               for n ≥ 30,
    bound  n = ⌊2^(n-1) · n · (2 (n − 12) T0  + T1)  / (96 Kc  (n − 2))⌋,
    boundB n = ⌊2^(n-1) · n · (2 (n − 30) T0B + T1B) / (96 KcB (n − 2))⌋,

with `Kc = KcB = 9·10⁶`, `T0 = 262548588`, `T1 = 5755620496`, `T0B = 262183114`,
`T1B = 15287821016`. The edge density tends to `T0B / (48 KcB) = 0.60691`, against `0.6228` for
V007 (Chung's bound). It beats V007 from `n = 15` on; witness `n = 15`, the smallest such `n`.

| n | 16 | 20 | 30 | 40 | 60 | 100 | 300 | 1000 | → ∞ |
|---|---|---|---|---|---|---|---|---|---|
| V007 density | 0.6512 | 0.6465 | 0.6385 | 0.6345 | 0.6307 | 0.6276 | 0.6244 | 0.6233 | 0.6228 |
| V008 density | 0.6495 | 0.6402 | 0.6286 | 0.6231 | 0.6178 | 0.6137 | 0.6093 | 0.6076 | 0.6069 |

For reference: Baber's flag-algebra bound is `0.60318` (from `Q₄`-sized blocks), and the best
possible with `Q₃` blocks alone is about `0.6068`; this record reaches `0.6069`.

## How the bound was obtained

This is the flag-algebra method of Baber (and Balogh–Hu–Lidický–Liu) on `Q₃` blocks, with
explicit integer certificates, and with the diagonal (finite-`n`) terms absorbed into the local
check, so the bound is exact for every `n ≥ n₁`, not only asymptotically.

- **Flags.** For an oriented edge `(a, i)` with status `e = [a ∈ A i]` and another direction `d`,
  the flag `fl a i d ∈ {0,…,7}` records the edges `a –d`, `flip a i –d`, `flip a d –i`.
- **Certificate.** `Xt R e = R_eᵀ R_e` for two integer `5 × 8` matrices per certificate (`RA`,
  `RB`), so each `Xt` is positive semidefinite by construction. The matrices come from a
  numerical SDP rounded to integers (scale 3000).
- **Local check.** For a `Q₃` block with edge set `m` (no `C₄` face) let
  `A(m) = 4 Kc · |m| + Σ Y(e, g₁, g₂)` over its 12 edges (`Y` sums `Xt` over the orderings and
  orientations of an edge's flag pair), and `B(m) = Σ (Y(e, g₁, g₁) + Y(e, g₂, g₂))`, the
  diagonal terms. The certificate requires `A ≤ T0` and `q · A + B ≤ T1` with `q = 2 (n₁ − 2)`.
  `Y` is read from a packed table checked against `Xt` (`tabA_Y`, `tabA_H`), and both
  inequalities are checked for all 4096 masks by `decide +kernel` (`locA`, `locB`).
- **Global counting.** `block_ineq` instantiates the local check at every block `(x; i, j, k)`
  (`loc12`, `fin_step`); summing over `x` and over ordered distinct triples (`trip_main`) gives
  two inequalities in `|E|`, the off-diagonal Gram sums and the diagonal Gram sums. Their
  combination with weights `2 (n − n₁)` and `1`, together with positive semidefiniteness of the
  full Gram sum (`psd_global`), cancels the Gram terms and gives
  `96 Kc (n − 2) |E| ≤ 2^(n-1) n (2 (n − n₁) T0 + T1)` for every `n ≥ n₁` (`main_gen`, proved
  once for any certificate). Two certificates are used: one with `n₁ = 12` tuned for `n ≈ 60`,
  one with `n₁ = 30` tuned for `n ≈ 1000`; the record takes the smaller bound.

## Budget and status

`lake exe squeeze budget-probe`: 195547 heartbeats in all (heaviest: `locA` 43,813, `locB`
43,813, `block_ineq` 15,116, `main_gen` 10,630, `fin_step` 9,956).
`lake exe squeeze verify ... --base upstream/main`: ACCEPT (both kernels, budget, admissibility,
fuel).

## How the proof was found

With AI assistance, not by hand. The proof was written by an AI agent (Claude Code); the
submitter chose the problem and approved each step. The method is Baber's flag-algebra
argument; the new part is a fully kernel-checked certificate whose finite-`n` terms are handled
exactly, so that it improves the record at every `n ≥ 15`. A version with `Q₄` blocks (which
would approach Baber's `0.603`) was examined and ruled out: `Q₄` has 1,226,436,381 `C₄`-free
edge sets, about 10⁶ times what the heartbeat budget allows to check.

## Sources

- R. Baber, *Turán densities of hypercubes*, arXiv:1201.3587: the flag-algebra method on `Q₃`
  blocks with edge-labelled flags, and the reference values `0.60318` and `≈ 0.6068`
  (mathematical idea only; no code or data taken).
- J. Balogh, P. Hu, B. Lidický, H. Liu, *Upper bounds on the size of 4- and 6-cycle-free
  subgraphs of the hypercube*, European J. Combin. 35 (2014), arXiv:1201.0209: the same
  method, independently (mathematical idea only).
- F. Chung, *Subgraphs of a hypercube containing no small even cycles*, J. Graph Theory 16
  (1992): the bound of V007, compared against here.
- Lemmas reused from earlier records of this track (`V002`, `V005`, `V006`, `V007`), listed in
  `based-on`.

No outside code or data was used; the certificates were computed for this record.

## Setup

- **Models / agents.** Claude Code (desktop app) with Claude Opus 5.5 and Claude Sonnet 5.5
  (`claude-opus-5-5`, `claude-sonnet-5-5`), a single agent; no other model was consulted.
- **Machine.** Windows 11 Pro; Lean 4.31.0 + Mathlib run inside WSL2 (Ubuntu), 4 cores,
  about 9 GB RAM.
- **Time.** Roughly 8 hours in total, including builds and waiting.
- **Computation outside Lean.** The certificates were found outside Lean: semidefinite programs
  solved in Python (cvxpy), rounded to integers, and the local checks prototyped in Python; a
  small C program counted the `C₄`-free edge sets of `Q₄`. Correctness does not depend on any of
  it: positive semidefiniteness holds by construction (`Xt = Rᵀ R`), and the local inequalities
  over all 4096 block configurations are checked by `decide +kernel`. The files contain no
  `sorry`, `axiom` or `native_decide`.
