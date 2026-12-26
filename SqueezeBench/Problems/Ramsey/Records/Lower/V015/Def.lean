import SqueezeBench.Problems.Ramsey.Records.Lower.V014.Def

/- Natsuki Yamaguchi (Copull) · https://copull.ai · https://github.com/copull-ai/proofs -/

namespace SqueezeBench.Ramsey.Lower.V015

/-- Four doubled Paley graphs and weighted five-cycle constructions. -/
def bound : SqueezeBench.BoundFn := fun n =>
  if 17 ≤ n then 2821 else if 16 ≤ n then 1747 else if 15 ≤ n then 1453
  else if 14 ≤ n then 1333 else if 13 ≤ n then 1241 else if 12 ≤ n then 1163
  else if 11 ≤ n then 1141 else if 10 ≤ n then 749
  else if 9 ≤ n then 565 else if 7 ≤ n then 205 else 0

/-- Count n-sets meeting a fixed n-set in at least two vertices. -/
def degree (n N : ℕ) :=
  max 1 (SqueezeBench.Ramsey.Lower.V013.binom N n -
    SqueezeBench.Ramsey.Lower.V013.binom (N - n) n -
    n * SqueezeBench.Ramsey.Lower.V013.binom (N - n) (n - 1))

/-- Lopsided local lemma test for a single prescribed colour. -/
def feasible (n N : ℕ) : Bool :=
  2 * (degree n N + 1) * 2718281829 ≤ 2 ^ (n * (n - 1) / 2 + 1) * 10 ^ 9

def refineBound (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if hi ≤ lo + 1 then lo else if feasible n mid then refineBound n fuel mid hi
    else refineBound n fuel lo mid

/-- Recheck the local lemma at the final candidate returned from the search. -/
def localBound (n : ℕ) : ℕ :=
  if 18 ≤ n then
    let lo := SqueezeBench.Ramsey.Lower.V013.spencerE n
    let N := refineBound n n lo (2 * lo + 1)
    if feasible n N then N + 1 else 0
  else 0

def record : SqueezeBench.BoundFn :=
  SqueezeBench.maxWith SqueezeBench.Ramsey.Lower.V014.record
    (SqueezeBench.maxWith bound localBound)

end SqueezeBench.Ramsey.Lower.V015
