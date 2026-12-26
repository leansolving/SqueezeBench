import SqueezeBench.Problems.ExC4.Records.Upper.V005.Def

/- Natsuki Yamaguchi (Copull) · https://copull.ai · https://github.com/copull-ai/proofs -/

namespace SqueezeBench.ExC4.Upper.V006

/-- Two chords for the restricted cherry count, and a parity correction. -/
def cost (n d p b : ℕ) : ℕ :=
  (n - d) * (n - d - 1) + (n - d - 1) * (p * (p+1)) + d * (b * (b+1)) +
  2 * (p-b) * (n-1) + 2 * p * (d + (n-1) - d%2)

def need (n d : ℕ) : ℕ := d*(d-1) + d%2 - (n-1)

def low (n d : ℕ) : ℕ :=
  let a := need n d + (d-1)
  (n*d - (n * need n d + a - 1)/a) / 2

/-- Two trace obstructions to regularity at orders with little slack. -/
def capped (n d : ℕ) : ℕ :=
  if (3 ≤ d ∧ n = d*(d-1)+1) ∨ (n = d*(d-1)+2 ∧ ¬ 3 ∣ n * (d - d%2)) then
    min (low n d) ((n*d - 1)/2)
  else low n d

/-- For fixed slopes b ≤ p, the difference between the two sides is quadratic
    in the number j of full vertices. An interval needs only its two endpoints. -/
def lhs (n d p b : ℕ) := 2*p*d + 1 + p*(p+1) + 2*(p-b)*need n d

def rhs (d p b : ℕ) := b*(b+1) + 2*(p-b)*(d+(d-2))

def fails (n d l p b j : ℕ) : Bool :=
  j*j + rhs d p b*j + n*(p*(p+1)) < lhs n d p b*j + 2*(p-b)*(d-2)*l

def segment (n d l i j : ℕ) : Bool :=
  let a := d*j + (d-2)*(j-l) - need n d*j
  let b := a / j
  let p := max b ((d*j-a)/(n-j))
  fails n d l p b i && fails n d l p b j

/-- Cut a range in two only if one chord pair does not exclude it all. -/
def discard (n d l : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, i, j => segment n d l i j
  | k+1, i, j =>
    if segment n d l i j then true
    else if i < j then
      let z := (i+j)/2
      discard n d l k i z && discard n d l k (z+1) j
    else false

def reject (n d m : ℕ) : Bool :=
  let h := n*d - 2*(m+1)
  let l := n-h
  let u := min n (((d-3)*h + 2*n)/(need n d + 2))
  decide (h ≤ n) && (decide (u < l) || discard n d l 6 l u)

def descend (n d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | k+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      if reject n d mid then descend n d k lo mid
      else descend n d k (mid+1) hi
    else hi

def refineCap (n d : ℕ) : ℕ :=
  let u := capped n d
  if 3 ≤ d ∧ 0 < need n d ∧ n*(d-1) < 2*u then
    descend n d (d.log2+4) (u-4*d) u
  else u

/-- Test one cut for the maximum degree. Above this cut the numerator is no larger
    than at the cut itself, so no loop through all the possible degrees is needed. -/
def cut (n d p u : ℕ) : ℕ :=
  if 0 < p ∧ 3*p + d ≤ n then
    max (refineCap n (d-1)) (cost n d p (min p ((n-1) / d)) / (4*p))
  else u

def tighten (n u : ℕ) : ℕ :=
  let d := 2*u / n + 1
  min (min (cut n d (d-3) u) (cut n d (d-2) u))
    (min (cut n (d+1) (d-1) u) (cut n (d+1) (d-2) u))

/-- Small orders where the degree classes and their incidences can be pinned down. -/
def patch (n u : ℕ) : ℕ :=
  if n = 8 then 11 else if n = 9 then 13 else if n = 10 then 16 else if n = 11 then 18
  else if n = 12 then 21 else if n = 13 then 24 else if n = 14 then 27
  else if n = 17 then 36 else if n = 18 then 39 else if n = 19 then 42 else u

def refined (n u : ℕ) := min u (patch n (tighten n u))

/-- A new odd chord near the square root, with the iteration count set by the input. -/
def start (n : ℕ) :=
  let q := 2 * (V001.sqrtIter (n.log2+4) n (n+1) / 2) + 1
  min (V003.record n) (V003.tangentBound n q)

def quick (n : ℕ) := refined n (start n)

/-- A single degree can witness the comparison with the old maximum.
    Guard this shortcut by checking that the V005 table has no entry. -/
def shortcut (n : ℕ) : Bool :=
  if n ≤ 1509 then false else
  let k := (2*quick n + n-1)/n
  decide (V005.lookup n = none ∧ k < n ∧ quick n ≤ V004.cand n k (V004.pOf n))

def record : SqueezeBench.BoundFn := fun n =>
  if shortcut n then quick n else refined n (V005.record n)

end SqueezeBench.ExC4.Upper.V006
