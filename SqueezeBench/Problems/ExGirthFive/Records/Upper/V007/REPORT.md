# ExGirthFive, upper record, V007

By Reid Ryo Kawane.

## How the bound was obtained

Bound: `record n = min (V006.record n) (min (boundR3 n) (boundSq n))`.

Write `N = n - 1`, `q = ⌊√N⌋`, and `r = N - q²`. Record V006 matches the degree-pair LP
(variables `x_d`, `e_{d,d'}` subject to `∑ x_d = 1`, `∑_{d'} e_{d,d'} = d x_d`, and
`∑_{d'} d' e_{d,d'} ≤ N x_d`) inside `2 ≤ r ≤ q - 3`, but leaves the upper part of each
interval `[q² + 1, (q + 1)²]` to V005. Solving the primal and dual LP symbolically yielded
two exact closed-form `O(1)` families (no loop over degrees `0..N` in `Def.lean`):

* **`boundR3`** (`2 ≤ q`, `q ≤ r ≤ min(q + 4, 2q - 1)`, active degrees `{q, q + 1}`):
  `2m ≤ n · q (3q + 2 - r) / (3q + 1 - r)`.
* **`boundSq`** (`n = p²`, `p ≥ 3`): `2m ≤ p³ - p`, giving `m ≤ p (p² - 1) / 2`.

Checked in Python against V006 over `n ∈ [1, 3000]`, V007 strictly improves V006 at **252**
values (`202` from `boundR3` and `50` from `boundSq`; maximum gain `26` at `n = 2761`:
`72522 → 72496`), starting at witness `n₀ = 14`: `25 → 24` (`q = 3`, `r = 4`). Both families
hold for infinitely many `n`, and agree with all known exact values (`n ≤ 53`, OEIS A006856).

## How the proofs were obtained

Written with AI assistance (Antigravity / Gemini) and verified locally in Lean 4.31.0 / Mathlib
and `lake exe squeeze verify` (Comparator + `nanoda`).

The core lemma `cert_gb` states the general dual LP inequality over `ℚ`: for any functions
`g b : ℕ → ℚ` and constant `L : ℚ` with `0 ≤ b d`, `g d + g d' ≤ b d * d' + b d' * d` for
all adjacent degree pairs (`1 ≤ d, d' ≤ n - 1`, `d + d' ≤ n`), and
`d + b d * (n - 1) ≤ d * g d + L` for all `d ≤ n - 1`, every girth-`≥ 5` graph satisfies
`2m ≤ n L`. Double counting uses `V003.nbr_sum_le` and triangle-freeness (`d + d' ≤ n`), with
no assumption of concavity on `g`.

For both families, degrees below the active window take `b d = 0`, `g d = 1 - L / d`, the
active degrees take their exact rational dual values, and degrees above take the vertex-tight
Möbius value `b d`. Every inequality reduces to elementary algebra over `ℚ`.

`Def.lean` performs only `O(1)` integer arithmetic and `Nat.sqrt`.

## Setup

- Agents / models: Google Antigravity (orchestration, Lean 4 proofs, verification scripts),
  Python 3 with NumPy / SciPy (HiGHS) / SymPy for LP exploration and symbolic algebra.
- Machines: Linux x86_64 workstation (WSL2 Ubuntu, 24T, 48 GB RAM) and Linux x86_64 server
  (32T, 128 GB unified RAM, Landlock-enabled for `lake exe squeeze verify`).
- No external computation enters the Lean proofs.

## Sources

- `V003.nbr_sum_le` from `SqueezeBench.Problems.ExGirthFive.Records.Upper.V003.Proof`.
- `V005` / `V006` problem framing and record definitions from this repository.
- NumPy, SciPy (BSD-3-Clause), and SymPy (BSD-3-Clause) used purely as offline exploration tools.
