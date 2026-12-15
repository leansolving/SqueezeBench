import SqueezeBench.Problems.RuzsaSzemeredi.Records.Lower.V010.Def
import SqueezeBench.Problems.RuzsaSzemeredi.Records.Lower.V009.Proof

namespace SqueezeBench.RuzsaSzemeredi.Lower.V010

open SimpleGraph

private def graphMask : ℕ := 100221610044342384563182052215413251408741987398674

/-- Transfer the edge count of a supplied locally linear graph to its triangle bound. -/
private theorem bound_of_mask {M n t : ℕ} (hn : nMin ≤ n) (h : V009.Mask.MaskOk M n)
    (hedges : (V009.Mask.gM M n).edgeFinset.card = 3 * t) : t ≤ f n := by
  have hlinear := V009.Mask.ll_gM h
  have htri := hlinear.card_edgeFinset
  have hbound := le_f_of_locallyLinear hn _ hlinear
  rw [hedges] at htri
  omega

private theorem witness_bound : 10 ≤ f 13 :=
  bound_of_mask (M := graphMask) (by decide) (by decide +kernel) (by decide +kernel)

theorem valid : SqueezeBench.LowerBoundHolds SqueezeBench.RuzsaSzemeredi.f record :=
  SqueezeBench.patch_valid SqueezeBench.RuzsaSzemeredi.Lower.V009.valid witness_bound

theorem improves : SqueezeBench.ImprovesLower SqueezeBench.RuzsaSzemeredi.Lower.V009.record record :=
  SqueezeBench.patch_improves (by decide +kernel)

theorem strict :
    SqueezeBench.StrictlyImprovesLower SqueezeBench.RuzsaSzemeredi.nMin SqueezeBench.RuzsaSzemeredi.Lower.V009.record record :=
  SqueezeBench.patch_strict (by decide) (by decide +kernel)

end SqueezeBench.RuzsaSzemeredi.Lower.V010
