import SqueezeBench.Problems.HypercubeC4.Records.Upper.V007.Def

namespace SqueezeBench.HypercubeC4.Upper.V008

def Kc : ℕ := 9000000
def T0 : ℕ := 262548588
def T1 : ℕ := 5755620496
def N1 : ℕ := 12

def bound (n : ℕ) : ℕ := 2 ^ (n - 1) * n * (2 * (n - N1) * T0 + T1) / (96 * Kc * (n - 2))

def KcB : ℕ := 9000000
def T0B : ℕ := 262183114
def T1B : ℕ := 15287821016
def N1B : ℕ := 30

def boundB (n : ℕ) : ℕ := 2 ^ (n - 1) * n * (2 * (n - N1B) * T0B + T1B) / (96 * KcB * (n - 2))

def v : SqueezeBench.BoundFn := fun n =>
  if n < N1 then SqueezeBench.HypercubeC4.Upper.V007.record n
  else if n < N1B then bound n else min (bound n) (boundB n)

def record : SqueezeBench.BoundFn := SqueezeBench.minWith SqueezeBench.HypercubeC4.Upper.V007.record v

end SqueezeBench.HypercubeC4.Upper.V008
