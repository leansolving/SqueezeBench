import SqueezeBench.Problems.ExGirthFive.Records.Lower.V012.Def

/-! Record V013 for ExGirthFive, lower direction, by Reid Ryo Kawane: the record function.
Keep the statement of `record` as written; it is copied from
`Challenges/ExGirthFive/Lower/V013.lean`. This file may hold only plain `def` and `abbrev`
(docs/CONTRIBUTING.md). -/

namespace SqueezeBench.ExGirthFive.Lower.V013

-- Point–line incidence graph parameters of `PG(2, q)` for any prime power `q = p^e`.
def N (q : ℕ) : ℕ := 2 * (q * q + q + 1)
def E (q : ℕ) : ℕ := (q + 1) * (q * q + q + 1)

-- Partial plane `part3` (as in V010, now for arbitrary prime powers `q`).
def candB (q r s : ℕ) : ℕ :=
  if s * (q + 1) + 1 ≤ r then s * (min (r - 1 - s * (q + 1)) (q * q) + q + 1) else 0

def part3 (q r : ℕ) : ℕ :=
  max (candB q r ((r + q) / (2 * (q + 1)))) (candB q r ((r + q) / (2 * (q + 1)) + 1))

-- Induced subgraph of `PG(2, q)` obtained by deleting `d` vertices formed from:
-- `a` vertical lines (`x ∈ A`), `b` horizontal lines (`y ∈ B`), `t ≤ a·b` points of `A × B`,
-- `iv ∈ {0, 1}` (vertical point at infinity), `ih ∈ {0, 1}` (horizontal point at infinity),
-- and `li ∈ {0, 1}` (line at infinity). Returns `0` unless all side conditions hold.
def gridEdges (q d a b t iv ih li : ℕ) : ℕ :=
  if a ≤ q ∧ b ≤ q ∧ t ≤ a * b ∧ iv ≤ 1 ∧ ih ≤ 1 ∧ li ≤ 1 ∧
      a + b + t + iv + ih + li = d then
    (q - a) * q + (q - b) * q + (q * q - t) * (q - 1) +
      (1 - iv) * (q - a) + (1 - ih) * (q - b) + (q - 1) * q +
      (1 - li) * (q + 1 - iv - ih)
  else 0

-- Try a small `O(1)` set of star and near-square partial-grid deletions of `d` vertices.
def gridFor (q d iv ih li : ℕ) : ℕ :=
  if d < iv + ih + li then 0 else
    let rd := d - iv - ih - li
    let s := Nat.sqrt d
    let tryAB (a b : ℕ) : ℕ :=
      if a + b ≤ rd then gridEdges q d a b (rd - a - b) iv ih li else 0
    let tryA (a : ℕ) : ℕ :=
      if a = 0 then 0 else
        let b0 := rd / (a + 1)
        max (tryAB a b0) (tryAB a (b0 + 1))
    max (tryA (s - 1)) (max (tryA s) (tryA (s + 1)))

def fastGrid (q d : ℕ) : ℕ :=
  if d = 0 then E q
  else if 6 * q + 6 < d then 0
  else
    let star :=
      max (if 1 ≤ d ∧ d ≤ q + 1 then gridEdges q d 0 (d - 1) 0 0 1 0 else 0)
          (if d = q + 2 then gridEdges q d 0 q 0 0 1 1 else 0)
    let g1 := gridFor q d 0 1 0
    let g2 := gridFor q d 1 1 0
    let g3 := gridFor q d 1 1 1
    max star (max g1 (max g2 g3))

-- `⌊n / N q⌋` full planes `PG(2, q)` plus either a partial plane `part3` or a deleted plane.
def blkPP (q n : ℕ) : ℕ :=
  if 2 ≤ q then
    let r := n % N q
    E q * (n / N q) + if r = 0 then 0 else max (part3 q r) (fastGrid q (N q - r))
  else 0

-- Primes `≤ 127` omitted from `V007.primes` and `V008.primes`.
def extraPrimes : List ℕ := [59, 71, 97, 101, 109]

-- Proper prime powers `(p, e)` with `e ≥ 2` and `p ^ e ≤ 1000`.
def primePows : List (ℕ × ℕ) :=
  [(2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9),
   (3, 2), (3, 3), (3, 4), (3, 5), (3, 6),
   (5, 2), (5, 3), (5, 4),
   (7, 2), (7, 3),
   (11, 2), (13, 2), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2)]

def qList : List ℕ :=
  SqueezeBench.ExGirthFive.Lower.V007.primes ++
  SqueezeBench.ExGirthFive.Lower.V008.primes ++
  extraPrimes ++
  primePows.map (fun pe => pe.1 ^ pe.2)

def blocksPP : SqueezeBench.BoundFn := fun n =>
  (qList.map fun q => blkPP q n).foldr max 0

def record : SqueezeBench.BoundFn :=
  SqueezeBench.maxWith SqueezeBench.ExGirthFive.Lower.V012.record blocksPP

end SqueezeBench.ExGirthFive.Lower.V013
