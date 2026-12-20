import SqueezeBench.Problems.ExGirthFive.Records.Upper.V006.Def

/-! Record V007 for ExGirthFive, upper direction, by Reid Ryo Kawane: the record function.
Keep the statement of `record` as written; it is copied from
`Challenges/ExGirthFive/Upper/V007.lean`. This file may hold only plain `def` and `abbrev`
(docs/CONTRIBUTING.md). -/

namespace SqueezeBench.ExGirthFive.Upper.V007

-- Closed-form degree-pair LP upper bound for `N = n - 1 = q² + r` in the middle transition
-- `q ≤ r ≤ min(q + 4, 2q - 1)` (active degrees `{q, q + 1}`):
-- `2m ≤ n · q (3q + 2 - r) / (3q + 1 - r)`.
def boundR3 (n : ℕ) : ℕ :=
  let N := n - 1
  let q := Nat.sqrt N
  let r := N - q * q
  if 2 ≤ q ∧ q ≤ r ∧ r ≤ q + 4 ∧ r < 2 * q then
    n * (q * (3 * q + 2 - r)) / (2 * (3 * q + 1 - r))
  else n * (n - 1) / 2

-- Closed-form bound at exact squares `n = p²` (`p ≥ 3`): `2m ≤ p³ - p`, so `m ≤ p (p² - 1) / 2`.
def boundSq (n : ℕ) : ℕ :=
  let p := Nat.sqrt n
  if 3 ≤ p ∧ p * p = n then p * (p * p - 1) / 2 else n * (n - 1) / 2

def v : SqueezeBench.BoundFn := fun n => min (boundR3 n) (boundSq n)

def record : SqueezeBench.BoundFn :=
  SqueezeBench.minWith SqueezeBench.ExGirthFive.Upper.V006.record v

end SqueezeBench.ExGirthFive.Upper.V007
