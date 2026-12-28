import SqueezeBench.Problems.Ramsey3.Def
import SqueezeBench.Problems.Ramsey3.Records.Lower.V007.Def

-- Record V008 for Ramsey3, lower direction.
--
-- V006's recursion (`g m = max (base m) (6 * g (m / 4))`) over a better base. The base is a
-- knapsack of disjoint unions; the new pieces, as (vertices, independence number), are
-- `(17, 5)`, `(22, 6)` and `(27, 7)`, the largest possible for `R(3,6) = 18`, `R(3,7) = 23` and
-- `R(3,8) = 28`, and the circulants `(38, 9)` on `Z_38` and `(45, 10)` on `Z_45`.
-- Definitions only; the graphs and the proof of validity are in `Proof.lean`.

namespace SqueezeBench.Ramsey3.Lower.V008

open SqueezeBench

-- The best single piece for independence number `r < 10`.
def tab : ℕ → ℕ
  | 0 => 0 | 1 => 2 | 2 => 5 | 3 => 8 | 4 => 13 | 5 => 17 | 6 => 22 | 7 => 27 | 8 => 35 | _ => 38

-- As many copies of the 45-vertex graph as fit, and one piece for the rest.
def big (m : ℕ) : ℕ := 45 * (m / 10) + tab (m % 10)

-- `j` copies of the 35-vertex graph first, for the best `j` up to the given one. Four copies
-- `(140, 32)` are the most worth trying: five have independence number `40`, where four copies
-- of the 45-vertex graph are larger.
def mix : ℕ → ℕ → ℕ
  | 0, m => big m
  | j + 1, m => max (mix j m) (if 8 * (j + 1) ≤ m then 35 * (j + 1) + big (m - 8 * (j + 1)) else 0)

def base (m : ℕ) : ℕ := mix 4 m

-- Iterate the fibration, as in V005 and V006.
def gAux : ℕ → ℕ → ℕ
  | 0, m => base m
  | fuel + 1, m => if m < 4 then base m else max (base m) (gAux fuel (m / 4) * 6)

def g (m : ℕ) : ℕ := gAux m m

-- The new bound, padded with `0` below `nMin`.
def v : SqueezeBench.BoundFn := pin nMin (fun k => g (k - 1) + 1)

-- Folded into the previous record.
def record : SqueezeBench.BoundFn := maxWith SqueezeBench.Ramsey3.Lower.V007.record v

end SqueezeBench.Ramsey3.Lower.V008
