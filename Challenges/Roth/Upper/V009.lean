import SqueezeBench.Core
import SqueezeBench.Problems.Roth.Records.Upper.V008.Def

/-!
# Challenge — Roth, upper direction, V009

The trusted statement of record for version V009. `record` is the definition hole
`Records/Upper/V009/Def.lean` fills; the three obligations are stated against `SqueezeBench.Roth.f`,
`nMin` and the previous record `SqueezeBench.Roth.Upper.V008.record`, fully qualified so that no
`open` in the record can redirect them. Written once, when V008 was accepted; never edited.
-/

namespace SqueezeBench.Roth.Upper.V009

def record : SqueezeBench.BoundFn := sorry

theorem valid : SqueezeBench.UpperBoundHolds SqueezeBench.Roth.f record := sorry
theorem improves : SqueezeBench.ImprovesUpper SqueezeBench.Roth.Upper.V008.record record := sorry
theorem strict :
    SqueezeBench.StrictlyImprovesUpper SqueezeBench.Roth.nMin SqueezeBench.Roth.Upper.V008.record record := sorry

end SqueezeBench.Roth.Upper.V009
