import SqueezeBench.Problems.RuzsaSzemeredi.Records.Lower.V010.Def

namespace SqueezeBench.RuzsaSzemeredi.Lower.V011

-- `tab[n]` triangles are reached on `n` vertices, for `n ≤ 64`, by the graphs in `Proof.lean`.
def tab : List ℕ :=
  [0, 0, 0, 1, 1, 2, 2, 3, 4, 6, 6, 7, 9, 10, 12, 15, 15, 17, 18, 21, 22,
   25, 27, 30, 32, 36, 40, 45, 45, 47, 48, 51, 55, 60, 62, 67, 69, 72, 74, 78, 81, 85, 88,
   91, 96, 99, 103, 107, 109, 112, 115, 120, 123, 127, 130, 136, 139, 141, 144, 150, 152, 157, 162, 166, 168]

-- The table, held constant above 64.
def t (n : ℕ) : ℕ := tab.getD (min n 64) 0

-- The best tensor product with an `a`-vertex graph of the table, `a ≤ k + 2`, together with a
-- disjoint graph on the `n % a` vertices left over.
def prod (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (6 * t (k + 3) * t (n / (k + 3)) + t (n % (k + 3))) (prod n k)

-- Up to 64 the table; above, a disjoint union of two graphs of the table, or a product.
def g (n : ℕ) : ℕ := max (t n) (if n ≤ 64 then 0 else max (t 64 + t (n - 64)) (prod n 62))

-- `v` triangles on `n + j` vertices, after removing a vertex of least degree `j` times.
def low (n : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | j + 1, v => low n j (v - 3 * v / (n + j + 1))

-- The best of `g (n + j)`, `j ≤ k`, cut down to `n` vertices.
def cuts (n : ℕ) : ℕ → ℕ
  | 0 => g n
  | k + 1 => max (low n (k + 1) (g (n + (k + 1)))) (cuts n k)

def record : SqueezeBench.BoundFn :=
  SqueezeBench.maxWith SqueezeBench.RuzsaSzemeredi.Lower.V010.record
    fun n => if n < 3 then 0 else cuts n 8

end SqueezeBench.RuzsaSzemeredi.Lower.V011
