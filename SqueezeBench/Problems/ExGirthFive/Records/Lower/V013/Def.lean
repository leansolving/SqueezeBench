import SqueezeBench.Problems.ExGirthFive.Records.Lower.V012.Def

namespace SqueezeBench.ExGirthFive.Lower.V013

-- Edges of the graphs in `Proof.lean`; `0` where V012 is kept.
def tab : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 23, 26, 28, 31, 34, 38, 41, 44,
   47, 50, 54, 57, 61, 65, 68, 72, 76, 80, 85, 87, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 178, 181, 185, 189, 193, 197, 201, 207, 212, 216, 220, 224, 229, 232,
   236, 241, 246, 251, 255, 262, 269, 270, 278, 280, 287, 292, 297, 302, 309, 312, 319, 323, 328, 335, 340, 347,
   352, 356, 363, 367, 373, 379, 383, 390, 398, 401, 409, 413, 418]

-- The graphs the two steps below start from: those of `tab`, and V012's at 114 vertices.
def h (n : ℕ) : ℕ := if n = 114 then V012.record 114 else tab.getD n 0

-- `v` edges on `n + j` vertices, after removing a vertex of least degree `j` times.
def low (n : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | j + 1, v => low n j (v - 2 * v / (n + j + 1))

-- The best of `h (n + j)`, `j ≤ k`, cut down to `n` vertices.
def cuts (n : ℕ) : ℕ → ℕ
  | 0 => h n
  | k + 1 => max (low n (k + 1) (h (n + (k + 1)))) (cuts n k)

-- The best of `h (n - j)`, `1 ≤ j ≤ k`, with `j` vertices of degree one added.
def leaves (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (if n ≤ k + 1 then 0 else h (n - (k + 1)) + (k + 1)) (leaves n k)

-- The largest graph of the table with vertices of degree one added.
def tail (n : ℕ) : ℕ := if n < 100 then 0 else tab.getD 100 0 + (n - 100)

def record : SqueezeBench.BoundFn :=
  SqueezeBench.maxWith SqueezeBench.ExGirthFive.Lower.V012.record
    fun n => if n = 0 then 0 else max (max (cuts n 3) (leaves n 8)) (tail n)

end SqueezeBench.ExGirthFive.Lower.V013
