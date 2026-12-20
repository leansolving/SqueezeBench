import SqueezeBench.Problems.Ramsey.Records.Upper.V002.Def

/-! Record V003 for Ramsey, upper direction: the record function.
Keep the statement of `record` as written; it is copied from
`Challenges/Ramsey/Upper/V003.lean`. This file may hold only plain `def` and `abbrev`
(docs/CONTRIBUTING.md).

Three improvements over V002:
1. Off-diagonal `R(3, k)` entries are capped by the Shearer degree-sequence bound and its
   closed-neighborhood deletion refinement (from `Ramsey3.Upper.V002` and `V003`). To keep
   kernel evaluation `O(1)` per antidiagonal, `rows` carries a 7-entry rolling window of
   `shearer` values (`shStep`) and evaluates the deletion candidate at offsets `3, 4, 5`
   below `D = k - 1`, which matches the full `List.range k` search of `Ramsey3.Upper.V003`
   on every `k` from `3` through `199`.
2. Every interior counting step adds the vertex degree bounds
   `V - R(s+2, t+1) ≤ deg u ≤ R(s+1, t+2) - 1` to the length-two path quadratic of V002.
   Because `f(D) = 3 D² - b V D + c V` is convex, `f(D) > 0` holds on `[V·lo, V·hi]` whenever
   the unconstrained discriminant is negative, or the vertex lies to the right of `hi` with
   `f(V·hi) > 0` (checked directly in `Bool` by `critBnd`). Two Newton steps on the `hi`
   endpoint quadratic starting from V002's `walker` bound give a tight `O(1)` candidate
   (`newtHi`), re-checked by `critBnd` so the proof depends only on the check.
3. At `R(5, 5)`, `V = 57` forces equality in every step of the counting inequality, making any
   counterexample a conference graph `srg(57, 28, 13, 14)`. Its `58 × 58` Seidel matrix
   satisfies `S² = 57 I`, which is impossible because `57 = 3 · 19` is not a sum of two
   squares (4-square block reduction from `58` to `2` forms over `ℚ`, then mod `19` descent).
   This lowers `R(5, 5)` from `58` to `57` right at `n₀ = 5`.

Rows are computed in a single `O(k)` sliding pass (`slide`) without padding or indexing. -/

namespace SqueezeBench.Ramsey.Upper.V003

open SqueezeBench

/-- Next pair in Shearer's sequence (`Ramsey3.Upper.V002.shearer`). -/
def shStep (d : ℕ) (pq : ℕ × ℕ) : ℕ × ℕ :=
  (pq.2 + (d + 1) * d * pq.1, ((d + 1) * (d + 1) + 1) * pq.2)

/-- `R(3, k)` deletion candidate given precomputed `shearer r` (`p`) and `shearer (r+1)` (`p', q'`). -/
def candFrom (D r p p' q' fb : ℕ) : ℕ :=
  let B := p * ((r + 1) * (r + 1) + 1) - p'
  let A := p * ((r + 1) * (r + 1) + 1) + r * B
  if A ≤ B * D then fb
  else max (4 * D) (((D - 1) * q' + A * (D + 1) - 2 * B * D * D) / (A - B * D) + 1)

/-- Try offset `o` (`r = k - o`, `r + 1 = k - o + 1`) from rolling window `w` (`w[j] = shearer (k - j)`). -/
def tryOff (k o fb : ℕ) (w : List (ℕ × ℕ)) : ℕ :=
  if 1 ≤ o ∧ o ≤ k then
    match w[o]?, w[o - 1]? with
    | some pq, some pq' => min fb (candFrom k (k - o) pq.1 pq'.1 pq'.2 fb)
    | _, _ => fb
  else fb

/-- `R(3, k + 1)` upper bound from rolling window `w` (`w[0] = shearer k`). -/
def r3Bound (k : ℕ) (w : List (ℕ × ℕ)) (fb : ℕ) : ℕ :=
  if k < 2 then fb
  else
    let v2 := match w[0]? with
      | some pq => min fb (k * pq.2 / pq.1 + 1)
      | none => fb
    tryOff k 5 (tryOff k 4 (tryOff k 3 v2 w) w) w

/-- Degree-bounded counting criterion on `V` vertices with `A = R(s, t+2)`, `C = R(s+2, t)`,
`R1 = R(s+1, t+2)`, `R2 = R(s+2, t+1)`: returns `true` when no counterexample exists on `V` vertices. -/
def critBnd (A C R1 R2 V : ℕ) : Bool :=
  if R1 == 0 then false
  else if Nat.ble V 1 then false
  else
    let hi := R1 - 1
    if Nat.blt hi (V - R2) then true
    else if Nat.ble V (C + 1) then false
    else
      let b := A + 3 * V - C - 3
      let vc := (V - C - 1) * (V - 1)
      if Nat.blt (b * b) (12 * vc) then true
      else if Nat.ble (6 * hi) b then Nat.blt (b * hi) (3 * hi * hi + vc)
      else false

/-- Newton step decreasing `v` toward the positive root of `V² + qp = P·V + qn` (`2V > P`). -/
def newtHi (P qp qn : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | fuel + 1, v =>
    let lhs := v * v + qp
    let rhs := P * v + qn
    if Nat.blt rhs lhs && Nat.blt P (2 * v) then
      let dv := (lhs - rhs) / (2 * v - P)
      if dv == 0 then v else newtHi P qp qn fuel (v - dv)
    else v

/-- `O(1)` degree-bounded Walker step: 2 Newton steps from V002's `walker`, certified by `critBnd`. -/
def walkerBnd (A C R1 R2 es : ℕ) : ℕ :=
  let b0 := SqueezeBench.Ramsey.Upper.V002.walker A C es
  if R1 == 0 then b0
  else
    let hi := R1 - 1
    if Nat.blt (A + 3 * b0) (6 * hi + C + 6) then b0
    else
      let P3 := 3 * hi + C + 2
      let v := newtHi P3 (3 * hi * hi + (C + 3) * hi + C + 1) (A * hi) 2 b0
      let vc := max (C + 2) v
      if Nat.blt 0 vc && Nat.blt vc b0 && critBnd A C R1 R2 vc then vc else b0

/-- Single-pass `O(1)`-per-cell half-antidiagonal builder (output in reverse order).
`p1` starts at index `i + 1` of antidiagonal `k + 1` (sum `k + 3`), and `p2` starts at
index `i` of antidiagonal `k` (sum `k + 2`). At the midpoint, `r2` mirrors to `r1` and `c`
mirrors to `a` (when `k` is even) or `p2[i+1]` (when `k` is odd). -/
def slide (k : ℕ) (evenK : Bool) (w : List (ℕ × ℕ)) (i rem : ℕ) (p1 p2 acc : List ℕ) : List ℕ :=
  match rem, p1, p2 with
  | 0, _, _ => acc
  | rem + 1, r1 :: p1t, a :: p2t =>
    let r2 := match p1t with | x :: _ => x | [] => r1
    let c := match p2t with | _ :: x :: _ => x | [x] => if evenK then a else x | [] => a
    let es0 := SqueezeBench.Ramsey.Upper.V001.stepVal r1 r2
    let es := if i == 1 then r3Bound k w es0 else es0
    let b := walkerBnd a c r1 r2 es
    let b := if k == 6 && i == 3 then min b 57 else b
    slide k evenK w (i + 1) rem p1t p2t (b :: acc)
  | _, _, _ => acc

/-- Build the first `(k + 4) / 2 + 1` entries of antidiagonal `k + 2`. -/
def nextL (k : ℕ) (p1 p2 : List ℕ) (w : List (ℕ × ℕ)) : List ℕ :=
  0 :: 1 :: (slide k (k % 2 == 0) w 0 ((k + 4) / 2 - 1) p1.tail p2 []).reverse

/-- `rows k = (antidiagonal (k + 1), antidiagonal k, [shearer k, shearer (k-1), ...])`. -/
def rows : ℕ → List ℕ × List ℕ × List (ℕ × ℕ)
  | 0 => ([0, 1, 1], [0, 1], [(1, 1)])
  | k + 1 =>
    let r := rows k
    let nxt := match r.2.2 with
      | pq :: _ => (shStep k pq :: r.2.2).take 7
      | [] => [(1, 1)]
    (nextL k r.1 r.2.1 r.2.2, r.1, nxt)

def v : SqueezeBench.BoundFn := fun n => (rows (2 * n - 3)).1[n]?.getD 0

def record : SqueezeBench.BoundFn := SqueezeBench.minWith SqueezeBench.Ramsey.Upper.V002.record v

end SqueezeBench.Ramsey.Upper.V003
