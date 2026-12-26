import SqueezeBench.Problems.Schur.Records.Upper.V003.Def

/- Natsuki Yamaguchi (Copull) · https://copull.ai · https://github.com/copull-ai/proofs -/

namespace SqueezeBench.Schur.Upper.V004

/-- For 2i + 4 colours, a triangle is forced on 2 * level i + 1 points.
A handshake argument saves one point at each even stage. -/
def level : ℕ → ℕ
  | 0 => 32
  | i + 1 => (i + 3) * ((2 * i + 5) * (2 * level i) + 1)

/-- The odd-colour Schur bound from this level. -/
def step (i : ℕ) := (2 * i + 5) * (2 * level i)

def next (j : ℕ) :=
  if j % 2 = 0 then
    if (step (j / 2) + 1) % 3 = 0 then step (j / 2) - 1 else step (j / 2)
  else (j + 5) * step (j / 2) + 1

def record : SqueezeBench.BoundFn := fun k =>
  if 4 ≤ k then
    min (SqueezeBench.Schur.Upper.V003.record k) (if k = 4 then 44 else next (k - 5))
  else SqueezeBench.Schur.Upper.V003.record k

end SqueezeBench.Schur.Upper.V004
