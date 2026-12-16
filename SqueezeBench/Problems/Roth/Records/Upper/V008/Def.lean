import SqueezeBench.Problems.Roth.Records.Upper.V007.Def

/-! Record V008 for Roth, upper direction: the record function.
Keep the statement of `record` as written; it is copied from
`Challenges/Roth/Upper/V008.lean`. This file may hold only plain `def` and `abbrev`
(docs/CONTRIBUTING.md). -/

namespace SqueezeBench.Roth.Upper.V008

/-- The exact values `r₃ 0, …, r₃ 46` (OEIS A003002), each proved in `Proof.lean` by a
kernel-checked exhaustive search. -/
def T : List ℕ :=
  [0,1,2,2,3,4,4,4,4,5,5,6,6,7,8,8,8,8,8,8,9,9,9,9,10,10,11,11,11,11,12,12,13,13,13,13,
   14,14,14,14,15,16,16,16,16,16,16]

/-- `r₃ 46 = 16`, so `r₃ n ≤ 16 ⌊n/46⌋ + r₃ (n mod 46)`: slope `16/46 < 4/11`. -/
def w : SqueezeBench.BoundFn := fun n => 16 * (n / 46) + T.getD (n % 46) 0

def record : SqueezeBench.BoundFn := SqueezeBench.minWith SqueezeBench.Roth.Upper.V007.record w

end SqueezeBench.Roth.Upper.V008
