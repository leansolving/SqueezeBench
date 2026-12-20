import SqueezeBench.Problems.Ramsey3.Def
import SqueezeBench.Problems.Ramsey3.Records.Lower.V007.Def

/-! Record V008 for Ramsey3, lower direction: the record function.

Generalizes V007's ordered point–line incidence graph from prime fields `ZMod p` to arbitrary
finite fields `GF(q)` (`q = p^e`, `p` prime, `e ≥ 1`). For every prime power `q` with
`2 q² ≤ k - 1`, the graph on `q³` flags `(x, s, b) ∈ GF(q)³` is triangle-free with independence
number at most `2 q²`, giving `R(3, k) ≥ q³ + 1`. Folded into V007's record via `maxWith`. -/

namespace SqueezeBench.Ramsey3.Lower.V008

open SqueezeBench

/-- Divide out all factors of `p` from `n`, returning `(remaining, exponent)`. -/
def stripFactorAux (p : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, n, e => (n, e)
  | fuel + 1, n, e =>
    if 2 ≤ p ∧ 0 < n ∧ n % p = 0 then stripFactorAux p fuel (n / p) (e + 1)
    else (n, e)

/-- Smallest divisor `d ≥ 2` of `n` (or `n` if `n` is prime). -/
def minDivAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel + 1, d =>
    if n < d * d then n
    else if n % d = 0 then d
    else minDivAux n fuel (d + 1)

def minDiv (n : ℕ) : ℕ := minDivAux n n 2

/-- Returns `some (p, e)` with `p` prime, `e ≥ 1`, and `n = p ^ e`, when `n` is a prime power. -/
def isPrimePow (n : ℕ) : Option (ℕ × ℕ) :=
  if n < 2 then none
  else
    let p := minDiv n
    if SqueezeBench.Ramsey3.Lower.V007.isPrime p then
      let res := stripFactorAux p n n 0
      if res.1 = 1 ∧ 0 < res.2 then some (p, res.2) else none
    else none

/-- The largest prime power `≤ t`, or `0`. -/
def ppBelowAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, t => if (isPrimePow t).isSome then t else ppBelowAux fuel (t - 1)

def ppBelow (t : ℕ) : ℕ := ppBelowAux t t

/-- `q³` for the largest prime power `q` with `2 q² ≤ m` (`0` if there is none). -/
def incPP (m : ℕ) : ℕ :=
  let q := ppBelow (SqueezeBench.Ramsey3.Lower.V007.isqrt (m / 2))
  q * (q * q)

/-- The new bound, padded with `0` below `nMin`. -/
def v : SqueezeBench.BoundFn := pin nMin (fun k => incPP (k - 1) + 1)

/-- Folded into V007's record (`q = 27 = 3³` first wins at `k = 1459: 19,441 → 19,684`). -/
def record : SqueezeBench.BoundFn := maxWith SqueezeBench.Ramsey3.Lower.V007.record v

end SqueezeBench.Ramsey3.Lower.V008
