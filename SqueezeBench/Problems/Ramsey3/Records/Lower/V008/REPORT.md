# Ramsey3, lower record, V008

By Reid Ryo Kawane (`mrsoarer-rgb`).

## How the bound was obtained

V007 proves `R(3, k) ≥ p³ + 1` whenever `p` is prime and `2 p² ≤ k - 1`, using the
ordered point–line incidence graph on `ZMod p³` (flags `(x, s, b)` with line
`(s, b)` and point `(x, s·x + b)`).

V008 generalizes that construction to **arbitrary finite fields `GF(q)`** where
`q = p^e` (`p` prime, `e ≥ 1`), via Mathlib's `GaloisField p e`. Fixing a bijection
`gfFin : GaloisField p e ≃ Fin (p ^ e)` orders points by
`(gfFin x).val * q + (gfFin y).val`. The same two-points-determine-a-line argument
(`two_points`) shows the graph is triangle-free (`ig_cliqueFree`), and splitting an
independent set into top-flag-per-line and non-top-flag-per-point subsets gives
`α(G) ≤ 2 q²` (`ig_indep_card_le`).

`Def.lean` finds the largest prime power `q = p^e` with `2 q² ≤ k - 1` (`incPP`,
using `minDiv`, `stripFactorAux`, `isPrimePow`, and `ppBelow`) and folds `q³ + 1`
into `V007.record` via `maxWith`.

## Sources

- B. Codenotti, P. Pudlák, G. Resta, *Some structural properties of low-rank matrices
  related to matrix rigidity*, Theoret. Comput. Sci. 235 (2000) 89–107.
- A. Kostochka, P. Pudlák, V. Rödl, *Some constructive bounds on Ramsey numbers*,
  J. Combin. Theory Ser. B 100 (2010) 439–445.
- T. Kocbek, *Lower bounds for Ramsey numbers via ordered incidence graphs*
  (`arXiv:2507.09235`), as formalized for prime fields in `Ramsey3.Lower.V007`.

## Improvements over V007

Evaluated directly against `SqueezeBench.Ramsey3.Lower.V007.record` in Lean 4.31.0:

- **`2 ≤ k ≤ 3,000`:** **`78` strict improvements** (first at `k = 1,459`, last at
  `k = 1,536`).
- **`2 ≤ k ≤ 10,000`:** **`894` strict improvements** (last at `k = 5,618`; largest
  gain `+13,826` at `k = 4,803`).

| `k` | `q` | V007 | V008 | Gain | Ratio |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1,459 | `27 = 3³` | 19,441 | 19,684 | +243 | 1.0125 |
| 1,536 | `27 = 3³` | 19,657 | 19,684 | +27 | 1.0014 |
| 4,803 | `49 = 7²` | 103,824 | 117,650 | +13,826 | 1.1332 |
| 5,618 | `49 = 7²` | 116,641 | 117,650 | +1,009 | 1.0087 |

## How the proofs were obtained

- `good_inc` proves `Good (q³) (2 q²)` for every prime power `q = p^e` (`p` prime,
  `e ≥ 1`) by transporting `ig p e he` on `Flag p e = (GaloisField p e)³` to
  `Fin (q³)` via `Fintype.equivFinOfCardEq`.
- `isPrimePow_spec` certifies `stripFactorAux` preserves `n * p^e` and `V007.isPrime_prime`
  ensures `minDiv n` is prime.
- `ppBelowAux_le` and `ppBelowAux_spec` certify `incPP m` is either `0` or a valid
  prime-power cube with `2 q² ≤ m`.
- `valid`: `SqueezeBench.maxWith_valid V007.valid v_valid`.
- `improves`: `SqueezeBench.maxWith_improves`.
- `strict`: witness `n₀ = 1459` (`19,441 → 19,684`), by `decide +kernel`.
- Cross-checked independently in Python on ARM64 (`27³ + 1 = 19,684`, `23³ + 1 = 12,168`).

## Setup

- Tools: AI-assisted drafting and Lean 4 proof engineering (Antigravity with Gemini) in
  one session; Lean 4.31.0 and Mathlib v4.31.0 as pinned by the repository; Python 3
  for cross-checks.
- Machine: Linux x86_64 host (32 threads, 128 GB unified RAM) running `lake exe squeeze
  verify` with Landlock and Comparator/`nanoda`, plus WSL2 Ubuntu and ARM64 cross-check
  node.
- Verification receipt (`lake exe squeeze verify SqueezeBench/Problems/Ramsey3/Records/Lower/V008 --base origin/main`):
  - **`ACCEPT: SqueezeBench/Problems/Ramsey3/Records/Lower/V008`**
  - `[1/6]` diff confined to `SqueezeBench/Problems/Ramsey3/Records/Lower/V008`
  - `[2/6]` `Def.lean` `2,330` bytes (limit `65,536`), record `14,980` bytes (limit `1,048,576`); imports `[SqueezeBench.Problems.Ramsey3.Def, SqueezeBench.Problems.Ramsey3.Records.Lower.V007.Def]`
  - `[3/6]` Comparator `fd2e25d` · `lean4export 8554815` · Lean `v4.31.0`: `nanoda` accepts, Lean default kernel accepts
  - `[4/6]` `37,741` heartbeats in all (limit `200,000`; heaviest: `ptc_inj 26209`, `ig_indep_card_le 3217`, `two_points 2093`, `ig_cliqueFree 1479`, `incPP_spec 799`)
  - `[5/6]` computable and reaches no oracle
  - `[6/6]` witness `n₀ = 1459` and range `n = 2..100` pass `decide +kernel` within `200,000` heartbeats and `8,192 MB`
