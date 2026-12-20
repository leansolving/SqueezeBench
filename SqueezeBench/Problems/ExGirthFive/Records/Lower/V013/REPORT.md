# ExGirthFive, lower record, V013

By Reid Ryo Kawane.

## How the bound was obtained

Bound: `record n = max (V012.record n) (blocksPP n)`, where `blocksPP n` takes the maximum of
`blkPP q n` over all `q` in `qList`.

1. **Finite-field projective planes `PG(2, q)`:** Record V010 instantiates `PG(2, p)` only over
   `ZMod p` for `V008.primes` (108 primes, omitting `V007.primes`, five primes `≤ 127`, and all
   proper prime powers). Generalizing the incidence graph to any finite field `F` and instantiating
   with `GaloisField p e` covers:
   - all 109 primes in `V007.primes`,
   - all 108 primes in `V008.primes`,
   - the 5 missing primes `≤ 127`: `[59, 71, 97, 101, 109]`,
   - all 25 proper prime powers `p ^ e ≤ 1000` (`e ≥ 2`).
2. **Partial-grid deletion (`pg_grid_le`):** When `r = n % N q` is near `N q = 2(q² + q + 1)`,
   let `d = N q - r`. Rather than rebuilding a partial plane from scratch (`part3`), `fastGrid`
   deletes `d` vertices from one `PG(2, q)`: `a` vertical lines (`x ∈ A`), `b` horizontal lines
   (`y ∈ B`), `t ≤ a · b` intersection points in `A × B`, and optionally the corresponding points
   at infinity (`iv`, `ih`) and the line at infinity (`li`). This preserves
   `(q - a) q + (q - b) q + (q² - t)(q - 1) + (1 - iv)(q - a) + (1 - ih)(q - b) + (q - 1) q + (1 - li)(q + 1 - iv - ih)`
   edges and strictly beats `part3` for `d ≲ 5 q` (and includes star deletions `a = 0, ih = 1`).

Checked in Python against V012 over `n ∈ [1, 3000]`, V013 strictly improves V012 at **2,310**
values, starting at witness `n₀ = 78`: `225 → 226` (via `PG(2, 7)` with a partial-grid deletion),
with maximum gain `+4,445` at `n = 2114` (`30,436 → 34,881`, `PG(2, 32)`). Consistent with all
known exact values (`n ≤ 53`, OEIS A006856).

## How the proofs were obtained

Written with AI assistance (Antigravity / Gemini) and verified locally in Lean 4.31.0 / Mathlib
and `lake exe squeeze verify` (Comparator + `nanoda`).

- `pg_part_le` lifts V010's `pg_le` from `ZMod p` to an arbitrary finite field `F` of cardinality `q`.
- `pg_grid_le` exhibits the kept vertices and edges directly as an injective pullback along
  `V008.transport_le` into `PG2 (k + 1) F`, with eight pairwise-disjoint edge families.
- `blkPP_le` instantiates both lemmas with `GaloisField p e` and `GaloisField.card p e he.ne'`.
- `qList_valid` reuses `V007.primes_prime` and `V008.primes_prime`, and discharges `extraPrimes`
  and `primePows` by `decide`.

`Def.lean` performs only pure `ℕ` arithmetic, `Nat.sqrt`, and a fixed `foldr max 0` over `qList`.

## Setup

- Agents / models: Google Antigravity (orchestration, Lean 4 proofs, verification scripts),
  Python 3 (NumPy / SymPy) and macOS ARM64 helper checks for deletion sweeps.
- Machines: Linux x86_64 workstation (WSL2 Ubuntu, 24T, 48 GB RAM), macOS ARM64 workstation
  (15T, 24 GB RAM), and Linux x86_64 server (32T, 128 GB unified RAM, Landlock-enabled for
  `lake exe squeeze verify`).
- No external computation enters the Lean proofs.

## Sources

- `V008.transport_le`, `V008.comap_cliqueFree`, `V008.comap_noTwo` from
  `SqueezeBench.Problems.ExGirthFive.Records.Lower.V008.Proof`.
- `V010.pg_le` incidence-graph construction from
  `SqueezeBench.Problems.ExGirthFive.Records.Lower.V010.Proof`.
- `V007.primes_prime` and `V008.primes_prime` from this repository.
- `Mathlib.FieldTheory.Finite.GaloisField` (`GaloisField.card`).
