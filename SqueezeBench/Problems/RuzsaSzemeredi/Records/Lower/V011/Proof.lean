import SqueezeBench.Problems.RuzsaSzemeredi.Records.Lower.V011.Def
import SqueezeBench.Problems.RuzsaSzemeredi.Records.Lower.V010.Proof

namespace SqueezeBench.RuzsaSzemeredi.Lower.V011

open SimpleGraph

/-- In V009's KG(6,2), omit vertex zero and all three triangles through it. -/
private def mask14 : ℕ :=
  312660896106314181010494044721482471716864744131499669728

/-- In V009's GQ(2,4), omit vertex zero and all five triangles through it. -/
private def mask26 : ℕ :=
  5891689247277851230186644729758632940972334500329304385020332789974239611204908940945701243398162916872415205854650737081652518124769069545569749365827005718277589543966582537571279582060703792413740960

/-- Count triangles from checked edges, following the transfer in Lower V010. -/
private theorem from_edges {M n t : ℕ} (hn : nMin ≤ n)
    (hm : V009.Mask.MaskOk M n)
    (he : (V009.Mask.gM M n).edgeFinset.card = 3 * t) : t ≤ f n := by
  have hl := V009.Mask.ll_gM hm
  have hcount := hl.card_edgeFinset
  have hbound := le_f_of_locallyLinear hn _ hl
  rw [he] at hcount
  omega

private theorem bound14 : 12 ≤ f 14 :=
  from_edges (M := mask14) (by decide) (by decide +kernel) (by decide +kernel)

private theorem bound26 : 40 ≤ f 26 :=
  from_edges (M := mask26) (by decide) (by decide +kernel) (by decide +kernel)

theorem valid : SqueezeBench.LowerBoundHolds SqueezeBench.RuzsaSzemeredi.f record :=
  SqueezeBench.patch_valid (SqueezeBench.patch_valid V010.valid bound14) bound26

theorem improves : SqueezeBench.ImprovesLower SqueezeBench.RuzsaSzemeredi.Lower.V010.record record :=
  SqueezeBench.ImprovesLower.trans
    (SqueezeBench.patch_improves (l := V010.record) (n₀ := 14) (y₀ := 12) (by decide +kernel))
    (SqueezeBench.patch_improves (l := SqueezeBench.patch V010.record 14 12)
      (n₀ := 26) (y₀ := 40) (by decide +kernel))

theorem strict :
    SqueezeBench.StrictlyImprovesLower SqueezeBench.RuzsaSzemeredi.nMin SqueezeBench.RuzsaSzemeredi.Lower.V010.record record :=
  ⟨14, by decide, by decide +kernel⟩

end SqueezeBench.RuzsaSzemeredi.Lower.V011
