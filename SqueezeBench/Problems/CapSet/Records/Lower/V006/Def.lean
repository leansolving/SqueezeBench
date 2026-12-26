import SqueezeBench.Problems.CapSet.Records.Lower.V005.Def

/-! Record V006 for CapSet, lower direction, by jawfish5-gif, with AI assistance from Grok Bot (Newton): the record function.
Keep the statement of `record` as written; it is copied from
`Challenges/CapSet/Lower/V006.lean`. This file may hold only plain `def` and `abbrev`
(docs/CONTRIBUTING.md).

Two-level extended product construction (Edel 2004; Tyrrell 2023, Lemma 2.9 + Lemma 2.7):
iterating V005's extendable collection `(12, 112, 112)` in `F₃⁶` through the recursively
admissible family `I(m, m-1)` yields an extendable collection of sizes `(fam m, 112^m, 112^m)`
in `F₃^(6m)` for every `m ≥ 1`. Applying Lemma 2.7 with full constant-weight admissible sets
`I(4, 2)` (size 6), `I(6, 3)` (size 20), and cyclic `I(8, 4)` (size 70) gives three infinite
families of cap-set lower bounds, achieving asymptotic growth rate `2.21646...` (at `m = 9`,
dimension 432) and strictly improving V005 from `n = 168` onward. -/

namespace SqueezeBench.CapSet.Lower.V006

def fam42 (m : ℕ) : ℕ := 6 * SqueezeBench.CapSet.Lower.V005.fam m ^ 2 * (112 ^ m) ^ 2
def fam63 (m : ℕ) : ℕ := 20 * SqueezeBench.CapSet.Lower.V005.fam m ^ 3 * (112 ^ m) ^ 3
def fam84 (m : ℕ) : ℕ := 70 * SqueezeBench.CapSet.Lower.V005.fam m ^ 4 * (112 ^ m) ^ 4

def fam6 (m : ℕ) : ℕ :=
  max (SqueezeBench.CapSet.Lower.V005.fam m)
    (max (if m % 4 == 0 then fam42 (m / 4) else 0)
      (max (if m % 6 == 0 then fam63 (m / 6) else 0)
        (if m % 8 == 0 then fam84 (m / 8) else 0)))

def walk6 (m : ℕ) (acc : ℕ) : List ℕ → ℕ
  | _ :: _ :: _ :: _ :: _ :: b :: rest => walk6 (m + 1) (max acc (fam6 m * b)) rest
  | _ => acc

def step (prev : List ℕ) : ℕ :=
  walk6 1 (SqueezeBench.CapSet.Lower.V004.tbl.foldl
    (fun acc p => max acc (p.2 * prev.getD (p.1 - 1) 0)) 0) prev

def dp : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => step (dp k) :: dp k

def best (n : ℕ) : ℕ := (dp n).headD 0

def v : SqueezeBench.BoundFn := SqueezeBench.pin SqueezeBench.CapSet.nMin best

def record : SqueezeBench.BoundFn := SqueezeBench.maxWith SqueezeBench.CapSet.Lower.V005.record v

end SqueezeBench.CapSet.Lower.V006
