import SqueezeBench.Problems.CapSet.Records.Upper.V008.Def

/- Natsuki Yamaguchi (Copull) · https://copull.ai · https://github.com/copull-ai/proofs -/

namespace SqueezeBench.CapSet.Upper.V009

def count (n d : ℕ) :=
  V007.msum ((1 + (3 ^ n + 1) + (3 ^ n + 1)^2)^n) (3 ^ n + 1) d

/-- Separate two disjoint interpolation sets for a cap-supported space using
polynomials of degree at most 2d − 2n + 1. -/
def bound (n : ℕ) :=
  let d := (4*n - 1) / 3
  3^n - count n d + count n (2*d - 2*n + 1) / 2

def nextChain : ℕ → ℕ
  | 0 => 45
  | k+1 => V008.step (3^(k+5)) (nextChain k)

def early (n : ℕ) := if 5 ≤ n then nextChain (n-5) else V008.record n

def record : SqueezeBench.BoundFn :=
  SqueezeBench.minWith SqueezeBench.CapSet.Upper.V008.record (SqueezeBench.minWith early bound)

end SqueezeBench.CapSet.Upper.V009
