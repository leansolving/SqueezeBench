import SqueezeBench.Problems.Roth.Records.Lower.V010.Def
import SqueezeBench.Problems.Roth.Records.Lower.V009.Proof

namespace SqueezeBench.Roth.Lower.V010

/-- The published set, translated from `[1, 233]` to `[0, 233)`. -/
private def marks : List ℕ :=
  [0, 3, 4, 10, 12, 13, 15, 25, 28, 29, 34, 49, 51, 57, 60, 61, 67, 72, 75, 76, 79, 81, 96, 136, 151, 153,
    156, 157, 160, 165, 171, 172, 175, 181, 183, 198, 203, 204, 207, 217, 219, 220, 222, 228, 229, 232]

private theorem witness_bound : 46 ≤ f 233 := by
  have hsorted : V009.sorted marks = true := by decide +kernel
  have hcheck : V009.chk2 marks 233 = true := by decide +kernel
  have hcount : V004.below marks 233 = 46 := by decide +kernel
  rw [← hcount]
  exact V004.below_le marks (V009.sorted_nodup hsorted) (V009.free_of_chk2 hcheck) 233

theorem valid : SqueezeBench.LowerBoundHolds SqueezeBench.Roth.f record :=
  SqueezeBench.patch_valid SqueezeBench.Roth.Lower.V009.valid witness_bound

theorem improves : SqueezeBench.ImprovesLower SqueezeBench.Roth.Lower.V009.record record :=
  SqueezeBench.patch_improves (by decide +kernel)

theorem strict :
    SqueezeBench.StrictlyImprovesLower SqueezeBench.Roth.nMin SqueezeBench.Roth.Lower.V009.record record :=
  SqueezeBench.patch_strict (by decide) (by decide +kernel)

end SqueezeBench.Roth.Lower.V010
