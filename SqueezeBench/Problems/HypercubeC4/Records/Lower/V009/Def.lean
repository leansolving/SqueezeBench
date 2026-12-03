import SqueezeBench.Problems.HypercubeC4.Records.Lower.V008.Def

namespace SqueezeBench.HypercubeC4.Lower.V009

/-- Record the 1532-edge witness in dimension nine and keep V008 elsewhere. -/
def record : SqueezeBench.BoundFn :=
  SqueezeBench.patch SqueezeBench.HypercubeC4.Lower.V008.record 9 1532

end SqueezeBench.HypercubeC4.Lower.V009
