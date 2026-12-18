import SqueezeBench.Problems.HypercubeC4.Records.Lower.V008.Def

namespace SqueezeBench.HypercubeC4.Lower.V009

def recordAtNine : SqueezeBench.BoundFn :=
  SqueezeBench.patch SqueezeBench.HypercubeC4.Lower.V008.record 9 1532

/-- Give finite certificates at dimensions nine and eleven. -/
def record : SqueezeBench.BoundFn := SqueezeBench.patch recordAtNine 11 7296

end SqueezeBench.HypercubeC4.Lower.V009
