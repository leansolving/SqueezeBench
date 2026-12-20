# Ramsey, upper record, V003

By Reid Ryo Kawane (`mrsoarer-rgb`).

## How the bound was obtained

Three improvements over V002 are combined inside a single-pass sliding antidiagonal table (`slide` / `rows`):

1. **Off-diagonal `R(3, k)` cap from `Ramsey3.Upper.V002` and `V003`.** Every interior
   `R(3, k)` entry is capped by Shearer's degree-sequence bound
   `R(3, k) ≤ ⌊(k - 1)/f(k - 1)⌋ + 1` and its closed-neighborhood deletion refinement
   (`cand`). To keep kernel evaluation `O(1)` per antidiagonal (and well inside the
   memory cap at `n = 100`), `rows` carries a 7-entry rolling window of `shearer`
   values (`shStep`) and evaluates `cand` at offsets `3, 4, 5` below `D = k - 1`, which
   matches the full `List.range k` search of `Ramsey3.Upper.V003` on every `k` from `3`
   through `199`.

2. **Degree-bounded Walker counting inequality.** In a graph on `V` vertices avoiding
   `K_{s+2}` and `I_{t+2}`, every vertex satisfies
   `V - R(s+2, t+1) ≤ deg(u) ≤ R(s+1, t+2) - 1`, so the degree sum `D = Σ deg(u)` lies
   in `[V·lo, V·hi]`. Combined with V002's length-two path bound
   `3·D² + (V - C - 1)(V - 1)·V² ≤ (A + 3V - C - 3)·V·D`, convexity of
   `f(D) = 3D² - bVD + cV²` excludes `V` whenever the unconstrained discriminant is
   negative, or the vertex lies to the right of `hi` with `f(V·hi) > 0` (`critBnd`,
   evaluated directly with `Bool` primitives `Nat.blt` / `Nat.ble`). Starting from
   V002's `walker` bound `b0`, two Newton steps on the `hi` endpoint quadratic
   (`newtHi`) give a tight `O(1)` candidate, re-checked by `critBnd` so the proof
   depends only on the check.

3. **`R(5, 5) ≤ 57` by excluding `srg(57, 28, 13, 14)`.** At `s = t = 5, V = 57` with
   `A = C = 14` (`R(3, 5) ≤ 14`), the counting inequality forces
   `3(57 S - D²) + 3(D - 1596)² ≤ 0`, so every step holds with equality: every vertex
   has degree `28`, every adjacent pair has `13` common neighbours, and every
   non-adjacent pair has `14` common neighbours. The bordered `58 × 58` Seidel matrix
   `S` satisfies `S² = 57 I_{58}`. Using the `4 × 4` orthogonal-similitude block for
   `57 = 7² + 2² + 2² + 0²` on the first `56 = 14 · 4` coordinates and eliminating one
   variable at a time yields `q₁² + q₂² = 57` over `ℚ`, which is impossible by infinite
   descent modulo `19` (`19 ≡ 3 (mod 4)` divides `57` to the first power).

## Sources

- K. Walker, *Dichromatic graphs and Ramsey numbers*, J. Combin. Theory 5 (1968)
  238–243; Y. Li, C. C. Rousseau, W. Zang, *An upper bound on Ramsey numbers*,
  Appl. Math. Lett. 17 (2004) 663–665.
- C. Huang, K. Zhang, *A note on upper bounds for Ramsey numbers*, JCMCC 28 (1998)
  (degree-range refinement to the counting quadratic).
- J. B. Shearer, *On the independence number of sparse graphs*, Random Structures
  Algorithms 7 (1995) 269–271 (reused via `Ramsey3.Upper.V002` and `V003`).
- V. Belevitch (1950); J. H. van Lint and J. J. Seidel, *Equilateral point sets in
  elliptic geometry*, Indag. Math. 28 (1966) 335–348 (non-existence of symmetric
  conference matrices of order `v + 1 ≡ 2 (mod 4)` when `v` is not a sum of two
  squares).

## Improvements over V002

| `n` | V002 | V003 | Saved | Ratio |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 18 | 18 | 0 | 1.0000 |
| 5 | 58 | 57 | 1 | 0.9828 |
| 6 | 198 | 194 | 4 | 0.9798 |
| 7 | 690 | 658 | 32 | 0.9536 |
| 8 | 2,474 | 2,342 | 132 | 0.9466 |
| 9 | 8,946 | 8,298 | 648 | 0.9276 |
| 10 | 33,018 | 30,354 | 2,664 | 0.9193 |
| 11 | 122,314 | 110,270 | 12,044 | 0.9015 |
| 12 | 459,106 | 410,254 | 48,852 | 0.8936 |
| 13 | 1,723,562 | 1,514,538 | 209,024 | 0.8787 |
| 14 | 6,539,386 | 5,699,862 | 839,524 | 0.8716 |
| 20 | 20,614,553,026 | 16,890,282,362 | 3,724,270,664 | 0.8193 |
| 100 | `9,820,277,261,586,238,902,464,507,890,304,291,453,599,346,148,478,492,297,134` | `5,698,262,492,820,849,690,197,184,516,402,131,986,508,939,876,633,456,779,006` | `4,122,014,768,765,389,212,267,323,373,902,159,467,090,406,271,845,035,518,128` | 0.5803 |

## How the proofs were obtained

- `valid`: `ramsey_stats` factors V002's double-counting bookkeeping and records the
  equality implications used by `forcesOn_5_5_57`. `forcesOn_critBnd` induces onto an
  exact `x`-vertex subset and closes the unconstrained-discriminant and `hi`-endpoint
  convexity branches in `critBnd_arith` with explicit quadratic identities (no
  `nlinarith`). `no_srg57` constructs the `58 × 58` Seidel matrix over `ℚ`, reduces
  `56 = 14 · 4` variables with `H4`, applies the inductive linear-form elimination
  `elim_forms`, and finishes with `no_nat_two_sq_57` modulo `19`. `r3Bound_forces`
  reuses `Ramsey3.Upper.V002.forcesOn_v` and `Ramsey3.Upper.V003.forcesOn_cand` via the
  rolling window invariant `rows_shWin`. `slide_forces` verifies the padless
  single-pass `O(1)`-per-cell recurrence using `pickR2`/`pickC`, `slide_r2_forces`,
  `slide_c_forces`, and `slide_step_forces`.
- `improves`: `SqueezeBench.minWith_improves` (wrapping `V002.record` with `minWith`).
- `strict`: witness `n₀ = 5`, `58 → 57`, by `decide +kernel`.
- Independently cross-checked in Python on ARM64 (`629,757` exhaustive `(V, A, C, R1, R2)`
  triples for `critBnd`, `H4^T H4 = 57 I`, and `ZMod 19` sum-of-two-squares table).

## Setup

- Tools: AI-assisted drafting and Lean 4 proof engineering (Antigravity with Gemini) in
  one session; Lean 4.31.0 and Mathlib v4.31.0 as pinned by the repository; Python 3
  for numeric verification and table cross-checks.
- Machine: Linux x86_64 host (32 threads, 128 GB unified RAM) running `lake exe squeeze
  verify` with Landlock and Comparator/`nanoda`, plus WSL2 Ubuntu and ARM64 cross-check
  nodes.
- Verification receipt (`lake exe squeeze verify SqueezeBench/Problems/Ramsey/Records/Upper/V003 --base origin/main`):
  - **`ACCEPT: SqueezeBench/Problems/Ramsey/Records/Upper/V003`**
  - `[1/6]` diff confined to `SqueezeBench/Problems/Ramsey/Records/Upper/V003`
  - `[2/6]` `Def.lean` `6,492` bytes (limit `65,536`), record `85,603` bytes (limit `1,048,576`); imports `[SqueezeBench.Problems.Ramsey.Records.Upper.V002.Def]`
  - `[3/6]` Comparator `fd2e25d` · `lean4export 8554815` · Lean `v4.31.0`: `nanoda` accepts, Lean default kernel accepts
  - `[4/6]` `195,215` heartbeats in all (limit `200,000`; heaviest: `ramsey_stats 39543`, `forcesOn_5_5_57 18342`, `no_srg57 16107`, `critBnd_arith 12568`, `walker_quad_le 12203`)
  - `[5/6]` computable and reaches no oracle
  - `[6/6]` witness `n₀ = 5` and range `n = 2..100` pass `decide +kernel` within `200,000` heartbeats and `8,192 MB`
