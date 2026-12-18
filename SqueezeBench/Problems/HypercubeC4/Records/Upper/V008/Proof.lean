import SqueezeBench.Problems.HypercubeC4.Records.Upper.V008.Def
import SqueezeBench.Problems.HypercubeC4.Records.Upper.V007.Proof

/-! Record V008 for HypercubeC4, upper direction, by nahrun1682: the three obligations.
Keep the statements as written; they are copied from
`Challenges/HypercubeC4/Upper/V008.lean`. -/

namespace SqueezeBench.HypercubeC4.Upper.V008

open Finset SimpleGraph

/-! ## Certificates

A certificate is a list `R` of `80` integers (two `5 × 8` matrices `R₀, R₁`, row by row) and a
packed table `TB`. `Xt R e = R_eᵀ R_e` is positive semidefinite by construction. -/

def Rc (R : List ℤ) (e r f : ℕ) : ℤ := R.getD (e * 40 + r * 8 + f) 0

def Xt (R : List ℤ) (e f1 f2 : ℕ) : ℤ :=
  Rc R e 0 f1 * Rc R e 0 f2 + Rc R e 1 f1 * Rc R e 1 f2 + Rc R e 2 f1 * Rc R e 2 f2
    + Rc R e 3 f1 * Rc R e 3 f2 + Rc R e 4 f1 * Rc R e 4 f2

theorem Xt_symm (R : List ℤ) (e f1 f2 : ℕ) : Xt R e f1 f2 = Xt R e f2 f1 := by
  unfold Xt; ring

-- Swap the first two bits of a flag.
def sw (f : ℕ) : ℕ := f / 4 * 4 + f % 2 * 2 + f / 2 % 2

def OFFY : ℕ := 33554432

-- Entry `(e, f1, f2)` of the table: `ylo`, the `Xt` sum over the orderings and orientations of an
-- edge plus `OFFY`, and `yhi`, the sum of the two diagonal entries `ylo (f1, f1) + ylo (f2, f2)`.
def ylo (TB e f1 f2 : ℕ) : ℕ := (TB >>> (64 * (e * 64 + f1 * 8 + f2))) % 4294967296

def yhi (TB e f1 f2 : ℕ) : ℕ := (TB >>> (64 * (e * 64 + f1 * 8 + f2) + 32)) % 4294967296

/-! ## The local check on a block `Q₃` -/

def bt (m k : ℕ) : ℕ := m / 2 ^ k % 2

def gf (m a b c : ℕ) : ℕ := bt m a + 2 * bt m b + 4 * bt m c

def yl (TB m pe a1 b1 c1 a2 b2 c2 : ℕ) : ℕ := ylo TB (bt m pe) (gf m a1 b1 c1) (gf m a2 b2 c2)

def yh (TB m pe a1 b1 c1 a2 b2 c2 : ℕ) : ℕ := yhi TB (bt m pe) (gf m a1 b1 c1) (gf m a2 b2 c2)

def SA (TB m : ℕ) : ℕ :=
  yl TB m 0 4 5 1 8 9 2
    + yl TB m 1 4 5 0 10 11 3
    + yl TB m 2 6 7 3 8 9 0
    + yl TB m 3 6 7 2 10 11 1
    + yl TB m 4 0 1 5 8 10 6
    + yl TB m 5 0 1 4 9 11 7
    + yl TB m 6 2 3 7 8 10 4
    + yl TB m 7 2 3 6 9 11 5
    + yl TB m 8 0 2 9 4 6 10
    + yl TB m 9 0 2 8 5 7 11
    + yl TB m 10 1 3 11 4 6 8
    + yl TB m 11 1 3 10 5 7 9

def SB (TB m : ℕ) : ℕ :=
  yh TB m 0 4 5 1 8 9 2
    + yh TB m 1 4 5 0 10 11 3
    + yh TB m 2 6 7 3 8 9 0
    + yh TB m 3 6 7 2 10 11 1
    + yh TB m 4 0 1 5 8 10 6
    + yh TB m 5 0 1 4 9 11 7
    + yh TB m 6 2 3 7 8 10 4
    + yh TB m 7 2 3 6 9 11 5
    + yh TB m 8 0 2 9 4 6 10
    + yh TB m 9 0 2 8 5 7 11
    + yh TB m 10 1 3 11 4 6 8
    + yh TB m 11 1 3 10 5 7 9

def Ec (m : ℕ) : ℕ := bt m 0 + bt m 1 + bt m 2 + bt m 3 + bt m 4 + bt m 5 + bt m 6 + bt m 7 + bt m 8 + bt m 9 + bt m 10 + bt m 11

def nofacB (m : ℕ) : Bool := (bt m 0 + bt m 4 + bt m 5 + bt m 1 != 4)
    && (bt m 2 + bt m 6 + bt m 7 + bt m 3 != 4)
    && (bt m 0 + bt m 8 + bt m 9 + bt m 2 != 4)
    && (bt m 1 + bt m 10 + bt m 11 + bt m 3 != 4)
    && (bt m 4 + bt m 8 + bt m 10 + bt m 6 != 4)
    && (bt m 5 + bt m 9 + bt m 11 + bt m 7 != 4)


def chk (K T0 T1 q e a b : ℕ) : Bool :=
  decide (4 * K * e + a ≤ T0 + 12 * OFFY) && decide (q * (4 * K * e + a) + b ≤ T1 + q * (12 * OFFY) + 24 * OFFY)

def locOK (TB K T0 T1 q m : ℕ) : Bool :=
  !nofacB m || chk K T0 T1 q (Ec m) (SA TB m) (SB TB m)

def allBelow (TB K T0 T1 q : ℕ) : ℕ → Bool
  | 0 => true
  | N + 1 => locOK TB K T0 T1 q N && allBelow TB K T0 T1 q N

theorem allBelow_spec (TB K T0 T1 q : ℕ) :
    ∀ (N : ℕ), allBelow TB K T0 T1 q N = true → ∀ m < N, locOK TB K T0 T1 q m = true
  | 0, _, m, hm => absurd hm (Nat.not_lt_zero _)
  | N + 1, h, m, hm => by
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
    · exact allBelow_spec TB K T0 T1 q N h.2 m hm
    · rw [hm]; exact h.1

theorem bt_enc0 {b : ℕ} (r : ℕ) (hb : b ≤ 1) : bt (b + 2 * r) 0 = b := by
  unfold bt; omega

theorem bt_encS {b : ℕ} (r k : ℕ) (hb : b ≤ 1) : bt (b + 2 * r) (k + 1) = bt r k := by
  unfold bt
  have h : (b + 2 * r) / 2 = r := by omega
  rw [pow_succ', ← Nat.div_div_eq_div_mul, h]

theorem bt_one {b : ℕ} (hb : b ≤ 1) : bt b 0 = b := by
  unfold bt; omega

theorem loc12 {TB K T0 T1 q : ℕ} (hL : allBelow TB K T0 T1 q 4096 = true)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : ℕ) (h0 : b0 ≤ 1) (h1 : b1 ≤ 1) (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1) (h5 : b5 ≤ 1) (h6 : b6 ≤ 1) (h7 : b7 ≤ 1) (h8 : b8 ≤ 1) (h9 : b9 ≤ 1) (h10 : b10 ≤ 1) (h11 : b11 ≤ 1) (f0 : b0 + b4 + b5 + b1 ≠ 4) (f1 : b2 + b6 + b7 + b3 ≠ 4) (f2 : b0 + b8 + b9 + b2 ≠ 4) (f3 : b1 + b10 + b11 + b3 ≠ 4) (f4 : b4 + b8 + b10 + b6 ≠ 4) (f5 : b5 + b9 + b11 + b7 ≠ 4) :
    4 * K * (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11) + (ylo TB b0 (b4 + 2 * b5 + 4 * b1) (b8 + 2 * b9 + 4 * b2) + ylo TB b1 (b4 + 2 * b5 + 4 * b0) (b10 + 2 * b11 + 4 * b3) + ylo TB b2 (b6 + 2 * b7 + 4 * b3) (b8 + 2 * b9 + 4 * b0) + ylo TB b3 (b6 + 2 * b7 + 4 * b2) (b10 + 2 * b11 + 4 * b1) + ylo TB b4 (b0 + 2 * b1 + 4 * b5) (b8 + 2 * b10 + 4 * b6) + ylo TB b5 (b0 + 2 * b1 + 4 * b4) (b9 + 2 * b11 + 4 * b7) + ylo TB b6 (b2 + 2 * b3 + 4 * b7) (b8 + 2 * b10 + 4 * b4) + ylo TB b7 (b2 + 2 * b3 + 4 * b6) (b9 + 2 * b11 + 4 * b5) + ylo TB b8 (b0 + 2 * b2 + 4 * b9) (b4 + 2 * b6 + 4 * b10) + ylo TB b9 (b0 + 2 * b2 + 4 * b8) (b5 + 2 * b7 + 4 * b11) + ylo TB b10 (b1 + 2 * b3 + 4 * b11) (b4 + 2 * b6 + 4 * b8) + ylo TB b11 (b1 + 2 * b3 + 4 * b10) (b5 + 2 * b7 + 4 * b9)) ≤ T0 + 12 * OFFY ∧
    q * (4 * K * (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11) + (ylo TB b0 (b4 + 2 * b5 + 4 * b1) (b8 + 2 * b9 + 4 * b2) + ylo TB b1 (b4 + 2 * b5 + 4 * b0) (b10 + 2 * b11 + 4 * b3) + ylo TB b2 (b6 + 2 * b7 + 4 * b3) (b8 + 2 * b9 + 4 * b0) + ylo TB b3 (b6 + 2 * b7 + 4 * b2) (b10 + 2 * b11 + 4 * b1) + ylo TB b4 (b0 + 2 * b1 + 4 * b5) (b8 + 2 * b10 + 4 * b6) + ylo TB b5 (b0 + 2 * b1 + 4 * b4) (b9 + 2 * b11 + 4 * b7) + ylo TB b6 (b2 + 2 * b3 + 4 * b7) (b8 + 2 * b10 + 4 * b4) + ylo TB b7 (b2 + 2 * b3 + 4 * b6) (b9 + 2 * b11 + 4 * b5) + ylo TB b8 (b0 + 2 * b2 + 4 * b9) (b4 + 2 * b6 + 4 * b10) + ylo TB b9 (b0 + 2 * b2 + 4 * b8) (b5 + 2 * b7 + 4 * b11) + ylo TB b10 (b1 + 2 * b3 + 4 * b11) (b4 + 2 * b6 + 4 * b8) + ylo TB b11 (b1 + 2 * b3 + 4 * b10) (b5 + 2 * b7 + 4 * b9))) + (yhi TB b0 (b4 + 2 * b5 + 4 * b1) (b8 + 2 * b9 + 4 * b2) + yhi TB b1 (b4 + 2 * b5 + 4 * b0) (b10 + 2 * b11 + 4 * b3) + yhi TB b2 (b6 + 2 * b7 + 4 * b3) (b8 + 2 * b9 + 4 * b0) + yhi TB b3 (b6 + 2 * b7 + 4 * b2) (b10 + 2 * b11 + 4 * b1) + yhi TB b4 (b0 + 2 * b1 + 4 * b5) (b8 + 2 * b10 + 4 * b6) + yhi TB b5 (b0 + 2 * b1 + 4 * b4) (b9 + 2 * b11 + 4 * b7) + yhi TB b6 (b2 + 2 * b3 + 4 * b7) (b8 + 2 * b10 + 4 * b4) + yhi TB b7 (b2 + 2 * b3 + 4 * b6) (b9 + 2 * b11 + 4 * b5) + yhi TB b8 (b0 + 2 * b2 + 4 * b9) (b4 + 2 * b6 + 4 * b10) + yhi TB b9 (b0 + 2 * b2 + 4 * b8) (b5 + 2 * b7 + 4 * b11) + yhi TB b10 (b1 + 2 * b3 + 4 * b11) (b4 + 2 * b6 + 4 * b8) + yhi TB b11 (b1 + 2 * b3 + 4 * b10) (b5 + 2 * b7 + 4 * b9)) ≤ T1 + q * (12 * OFFY) + 24 * OFFY := by
  have hM : b0 + 2 * (b1 + 2 * (b2 + 2 * (b3 + 2 * (b4 + 2 * (b5 + 2 * (b6 + 2 * (b7 + 2 * (b8 + 2 * (b9 + 2 * (b10 + 2 * (b11))))))))))) < 4096 := by omega
  have key := allBelow_spec TB K T0 T1 q 4096 hL _ hM
  have e0 : bt (b0 + 2 * (b1 + 2 * (b2 + 2 * (b3 + 2 * (b4 + 2 * (b5 + 2 * (b6 + 2 * (b7 + 2 * (b8 + 2 * (b9 + 2 * (b10 + 2 * (b11)))))))))))) 0 = b0 := by rw [bt_enc0 _ h0]
  have e1 : bt (b0 + 2 * (b1 + 2 * (b2 + 2 * (b3 + 2 * (b4 + 2 * (b5 + 2 * (b6 + 2 * (b7 + 2 * (b8 + 2 * (b9 + 2 * (b10 + 2 * (b11)))))))))))) 1 = b1 := by rw [bt_encS _ _ h0, bt_enc0 _ h1]
  have e2 : bt (b0 + 2 * (b1 + 2 * (b2 + 2 * (b3 + 2 * (b4 + 2 * (b5 + 2 * (b6 + 2 * (b7 + 2 * (b8 + 2 * (b9 + 2 * (b10 + 2 * (b11)))))))))))) 2 = b2 := by rw [bt_encS _ _ h0, bt_encS _ _ h1, bt_enc0 _ h2]
  have e3 : bt (b0 + 2 * (b1 + 2 * (b2 + 2 * (b3 + 2 * (b4 + 2 * (b5 + 2 * (b6 + 2 * (b7 + 2 * (b8 + 2 * (b9 + 2 * (b10 + 2 * (b11)))))))))))) 3 = b3 := by rw [bt_encS _ _ h0, bt_encS _ _ h1, bt_encS _ _ h2, bt_enc0 _ h3]
  have e4 : bt (b0 + 2 * (b1 + 2 * (b2 + 2 * (b3 + 2 * (b4 + 2 * (b5 + 2 * (b6 + 2 * (b7 + 2 * (b8 + 2 * (b9 + 2 * (b10 + 2 * (b11)))))))))))) 4 = b4 := by rw [bt_encS _ _ h0, bt_encS _ _ h1, bt_encS _ _ h2, bt_encS _ _ h3, bt_enc0 _ h4]
  have e5 : bt (b0 + 2 * (b1 + 2 * (b2 + 2 * (b3 + 2 * (b4 + 2 * (b5 + 2 * (b6 + 2 * (b7 + 2 * (b8 + 2 * (b9 + 2 * (b10 + 2 * (b11)))))))))))) 5 = b5 := by rw [bt_encS _ _ h0, bt_encS _ _ h1, bt_encS _ _ h2, bt_encS _ _ h3, bt_encS _ _ h4, bt_enc0 _ h5]
  have e6 : bt (b0 + 2 * (b1 + 2 * (b2 + 2 * (b3 + 2 * (b4 + 2 * (b5 + 2 * (b6 + 2 * (b7 + 2 * (b8 + 2 * (b9 + 2 * (b10 + 2 * (b11)))))))))))) 6 = b6 := by rw [bt_encS _ _ h0, bt_encS _ _ h1, bt_encS _ _ h2, bt_encS _ _ h3, bt_encS _ _ h4, bt_encS _ _ h5, bt_enc0 _ h6]
  have e7 : bt (b0 + 2 * (b1 + 2 * (b2 + 2 * (b3 + 2 * (b4 + 2 * (b5 + 2 * (b6 + 2 * (b7 + 2 * (b8 + 2 * (b9 + 2 * (b10 + 2 * (b11)))))))))))) 7 = b7 := by rw [bt_encS _ _ h0, bt_encS _ _ h1, bt_encS _ _ h2, bt_encS _ _ h3, bt_encS _ _ h4, bt_encS _ _ h5, bt_encS _ _ h6, bt_enc0 _ h7]
  have e8 : bt (b0 + 2 * (b1 + 2 * (b2 + 2 * (b3 + 2 * (b4 + 2 * (b5 + 2 * (b6 + 2 * (b7 + 2 * (b8 + 2 * (b9 + 2 * (b10 + 2 * (b11)))))))))))) 8 = b8 := by rw [bt_encS _ _ h0, bt_encS _ _ h1, bt_encS _ _ h2, bt_encS _ _ h3, bt_encS _ _ h4, bt_encS _ _ h5, bt_encS _ _ h6, bt_encS _ _ h7, bt_enc0 _ h8]
  have e9 : bt (b0 + 2 * (b1 + 2 * (b2 + 2 * (b3 + 2 * (b4 + 2 * (b5 + 2 * (b6 + 2 * (b7 + 2 * (b8 + 2 * (b9 + 2 * (b10 + 2 * (b11)))))))))))) 9 = b9 := by rw [bt_encS _ _ h0, bt_encS _ _ h1, bt_encS _ _ h2, bt_encS _ _ h3, bt_encS _ _ h4, bt_encS _ _ h5, bt_encS _ _ h6, bt_encS _ _ h7, bt_encS _ _ h8, bt_enc0 _ h9]
  have e10 : bt (b0 + 2 * (b1 + 2 * (b2 + 2 * (b3 + 2 * (b4 + 2 * (b5 + 2 * (b6 + 2 * (b7 + 2 * (b8 + 2 * (b9 + 2 * (b10 + 2 * (b11)))))))))))) 10 = b10 := by rw [bt_encS _ _ h0, bt_encS _ _ h1, bt_encS _ _ h2, bt_encS _ _ h3, bt_encS _ _ h4, bt_encS _ _ h5, bt_encS _ _ h6, bt_encS _ _ h7, bt_encS _ _ h8, bt_encS _ _ h9, bt_enc0 _ h10]
  have e11 : bt (b0 + 2 * (b1 + 2 * (b2 + 2 * (b3 + 2 * (b4 + 2 * (b5 + 2 * (b6 + 2 * (b7 + 2 * (b8 + 2 * (b9 + 2 * (b10 + 2 * (b11)))))))))))) 11 = b11 := by rw [bt_encS _ _ h0, bt_encS _ _ h1, bt_encS _ _ h2, bt_encS _ _ h3, bt_encS _ _ h4, bt_encS _ _ h5, bt_encS _ _ h6, bt_encS _ _ h7, bt_encS _ _ h8, bt_encS _ _ h9, bt_encS _ _ h10, bt_one h11]
  have hn : nofacB (b0 + 2 * (b1 + 2 * (b2 + 2 * (b3 + 2 * (b4 + 2 * (b5 + 2 * (b6 + 2 * (b7 + 2 * (b8 + 2 * (b9 + 2 * (b10 + 2 * (b11)))))))))))) = true := by
    simp only [nofacB, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, f0, f1, f2, f3, f4, f5, not_false_eq_true,
      and_self]
  simp only [locOK, hn, Bool.not_true, Bool.false_or, chk, Bool.and_eq_true, decide_eq_true_eq,
    Ec, SA, SB, yl, yh, gf, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] at key
  exact key

/-! ## The local data of a graph -/

section local_data

variable {n : ℕ} (G : SimpleGraph (Fin n → Bool)) [DecidableRel G.Adj]

-- `1` if the edge of `G` at `x` in direction `i` is present.
def ind (x : Fin n → Bool) (i : Fin n) : ℕ := if x ∈ V002.A G i then 1 else 0

theorem ind_le_one (x : Fin n → Bool) (i : Fin n) : ind G x i ≤ 1 := by
  unfold ind; split <;> omega

theorem ind_eq_one {x : Fin n → Bool} {i : Fin n} (h : ind G x i = 1) : x ∈ V002.A G i := by
  by_contra hn; simp [ind, hn] at h

theorem ind_flip_self (x : Fin n → Bool) (i : Fin n) : ind G (flip x i) i = ind G x i := by
  unfold ind
  by_cases h : x ∈ V002.A G i
  · rw [if_pos h, if_pos ((V007.mem_A_flip G i x).mpr h)]
  · rw [if_neg h, if_neg (fun h' => h ((V007.mem_A_flip G i x).mp h'))]

-- The flag of the square `(i, d)` at `a`: the edges `a –d`, `flip a i –d` and `flip a d –i`.
def fl (a : Fin n → Bool) (i d : Fin n) : ℕ :=
  ind G a d + 2 * ind G (flip a i) d + 4 * ind G (flip a d) i

theorem fl_lt (a : Fin n → Bool) (i d : Fin n) : fl G a i d < 8 := by
  have := ind_le_one G a d; have := ind_le_one G (flip a i) d; have := ind_le_one G (flip a d) i
  unfold fl; omega

theorem fl_flip (a : Fin n → Bool) {i d : Fin n} :
    fl G (flip a i) i d = sw (fl G a i d) := by
  have h1 := ind_le_one G a d; have h2 := ind_le_one G (flip a i) d
  have h3 := ind_le_one G (flip a d) i
  have e : ind G (flip (flip a i) d) i = ind G (flip a d) i := by
    rw [V005.flip_comm a i d, ind_flip_self]
  unfold fl sw
  rw [flip_flip, e]
  omega

def Φ (R : List ℤ) (a : Fin n → Bool) (i j k : Fin n) : ℤ := Xt R (ind G a i) (fl G a i j) (fl G a i k)

def Ψ (TB : ℕ) (a : Fin n → Bool) (i j k : Fin n) : ℤ :=
  (ylo TB (ind G a i) (fl G a i j) (fl G a i k) : ℤ) - OFFY

theorem Ψ_eq {R : List ℤ} {TB : ℕ}
    (hY : ∀ e < 2, ∀ f1 < 8, ∀ f2 < 8, (ylo TB e f1 f2 : ℤ)
      = Xt R e f1 f2 + Xt R e f2 f1 + Xt R e (sw f1) (sw f2) + Xt R e (sw f2) (sw f1) + OFFY)
    (a : Fin n → Bool) (i j k : Fin n) :
    Ψ G TB a i j k = 2 * Φ G R a i j k + 2 * Φ G R (flip a i) i j k := by
  have h1 := hY (ind G a i) (by have := ind_le_one G a i; omega) (fl G a i j) (fl_lt G a i j)
    (fl G a i k) (fl_lt G a i k)
  unfold Ψ Φ
  rw [ind_flip_self, fl_flip, fl_flip, h1, Xt_symm R (ind G a i) (fl G a i k) (fl G a i j),
    Xt_symm R (ind G a i) (sw (fl G a i k)) (sw (fl G a i j))]
  ring

theorem Ψd_pair {TB : ℕ}
    (hH : ∀ e < 2, ∀ f1 < 8, ∀ f2 < 8, yhi TB e f1 f2 = ylo TB e f1 f1 + ylo TB e f2 f2)
    (y : Fin n → Bool) (a b c : Fin n) :
    Ψ G TB y a b b + Ψ G TB y a c c = (yhi TB (ind G y a) (fl G y a b) (fl G y a c) : ℤ) - 2 * OFFY := by
  have h := hH (ind G y a) (by have := ind_le_one G y a; omega) (fl G y a b) (fl_lt G y a b)
    (fl G y a c) (fl_lt G y a c)
  unfold Ψ
  rw [h]; push_cast; ring

end local_data

/-! ## Corners of a block and flips -/

theorem flip_rel1 {n : ℕ} {x : Fin n → Bool} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (_hjk : j ≠ k) (a b c : Bool) :
    flip (V007.rel x i j k (a, b, c)) i = V007.rel x i j k (!a, b, c) := by
  funext l
  by_cases hl : l = i
  · subst hl
    simp [V007.rel, flip_apply, hij, hik]
  · simp [V007.rel, flip_apply, hl]

theorem flip_rel2 {n : ℕ} {x : Fin n → Bool} {i j k : Fin n} (hij : i ≠ j) (_hik : i ≠ k)
    (hjk : j ≠ k) (a b c : Bool) :
    flip (V007.rel x i j k (a, b, c)) j = V007.rel x i j k (a, !b, c) := by
  funext l
  by_cases hl : l = j
  · subst hl
    simp [V007.rel, flip_apply, hij.symm, hjk]
  · simp [V007.rel, flip_apply, hl]

theorem flip_rel3 {n : ℕ} {x : Fin n → Bool} {i j k : Fin n} (_hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (a b c : Bool) :
    flip (V007.rel x i j k (a, b, c)) k = V007.rel x i j k (a, b, !c) := by
  funext l
  by_cases hl : l = k
  · subst hl
    simp [V007.rel, flip_apply, hik.symm, hjk.symm]
  · simp [V007.rel, flip_apply, hl]

section corners

variable {n : ℕ} (G : SimpleGraph (Fin n → Bool)) [DecidableRel G.Adj]

theorem ind_rel1 {x : Fin n → Bool} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (b c : Bool) :
    ind G (V007.rel x i j k (true, b, c)) i = ind G (V007.rel x i j k (false, b, c)) i := by
  have h := flip_rel1 (x := x) hij hik hjk false b c
  simp only [Bool.not_false] at h
  rw [← h, ind_flip_self]

theorem ind_rel2 {x : Fin n → Bool} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a c : Bool) :
    ind G (V007.rel x i j k (a, true, c)) j = ind G (V007.rel x i j k (a, false, c)) j := by
  have h := flip_rel2 (x := x) hij hik hjk a false c
  simp only [Bool.not_false] at h
  rw [← h, ind_flip_self]

theorem ind_rel3 {x : Fin n → Bool} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b : Bool) :
    ind G (V007.rel x i j k (a, b, true)) k = ind G (V007.rel x i j k (a, b, false)) k := by
  have h := flip_rel3 (x := x) hij hik hjk a b false
  simp only [Bool.not_false] at h
  rw [← h, ind_flip_self]

-- The four edges of a square cannot all be present.
theorem face_ne (hG : ¬ HasSquare G) {a b : Fin n} (hab : a ≠ b) (y : Fin n → Bool) :
    ind G y a + ind G y b + ind G (flip y a) b + ind G (flip y b) a ≠ 4 := by
  intro h
  have h1 := ind_le_one G y a; have h2 := ind_le_one G y b
  have h3 := ind_le_one G (flip y a) b; have h4 := ind_le_one G (flip y b) a
  have g1 : ind G y a = 1 := by omega
  have g2 : ind G y b = 1 := by omega
  have g3 : ind G (flip y a) b = 1 := by omega
  have g4 : ind G (flip y b) a = 1 := by omega
  exact V007.not_square G hG hab (ind_eq_one G g1) (ind_eq_one G g2)
    (ind_eq_one G g3) (ind_eq_one G g4)

/-! ## The block weights -/

-- The twelve edges of the block of `x` in directions `i, j, k`, as corners and directions.
def ecnt (x : Fin n → Bool) (i j k : Fin n) : ℤ :=
  ∑ u : Bool × Bool, ((ind G (V007.rel x i j k (false, u.1, u.2)) i : ℤ)
    + (ind G (V007.rel x i j k (u.1, false, u.2)) j : ℤ)
    + (ind G (V007.rel x i j k (u.1, u.2, false)) k : ℤ))

-- The same twelve edges, each weighted by its pair of flags.
def blk (TB : ℕ) (x : Fin n → Bool) (i j k : Fin n) : ℤ :=
  ∑ u : Bool × Bool, (Ψ G TB (V007.rel x i j k (false, u.1, u.2)) i j k
    + Ψ G TB (V007.rel x i j k (u.1, false, u.2)) j i k
    + Ψ G TB (V007.rel x i j k (u.1, u.2, false)) k i j)

-- The diagonal terms: each edge with each of its two flags taken twice.
def dblk (TB : ℕ) (x : Fin n → Bool) (i j k : Fin n) : ℤ :=
  ∑ u : Bool × Bool, ((Ψ G TB (V007.rel x i j k (false, u.1, u.2)) i j j
      + Ψ G TB (V007.rel x i j k (false, u.1, u.2)) i k k)
    + (Ψ G TB (V007.rel x i j k (u.1, false, u.2)) j i i
      + Ψ G TB (V007.rel x i j k (u.1, false, u.2)) j k k)
    + (Ψ G TB (V007.rel x i j k (u.1, u.2, false)) k i i
      + Ψ G TB (V007.rel x i j k (u.1, u.2, false)) k j j))

end corners

theorem fin_step {K T0 T1 q b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 : ℕ} {E B D p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : ℤ}
    (hE : E = (b0 : ℤ) + (b1 : ℤ) + (b2 : ℤ) + (b3 : ℤ) + (b4 : ℤ) + (b5 : ℤ) + (b6 : ℤ) + (b7 : ℤ) + (b8 : ℤ) + (b9 : ℤ) + (b10 : ℤ) + (b11 : ℤ)) (hB : B = p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10 + p11) (hD : D = s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11)
    (hp0 : p0 = (y0 : ℤ) - OFFY) (hp1 : p1 = (y1 : ℤ) - OFFY) (hp2 : p2 = (y2 : ℤ) - OFFY) (hp3 : p3 = (y3 : ℤ) - OFFY) (hp4 : p4 = (y4 : ℤ) - OFFY) (hp5 : p5 = (y5 : ℤ) - OFFY) (hp6 : p6 = (y6 : ℤ) - OFFY) (hp7 : p7 = (y7 : ℤ) - OFFY) (hp8 : p8 = (y8 : ℤ) - OFFY) (hp9 : p9 = (y9 : ℤ) - OFFY) (hp10 : p10 = (y10 : ℤ) - OFFY) (hp11 : p11 = (y11 : ℤ) - OFFY)
    (hs0 : s0 = (z0 : ℤ) - 2 * OFFY) (hs1 : s1 = (z1 : ℤ) - 2 * OFFY) (hs2 : s2 = (z2 : ℤ) - 2 * OFFY) (hs3 : s3 = (z3 : ℤ) - 2 * OFFY) (hs4 : s4 = (z4 : ℤ) - 2 * OFFY) (hs5 : s5 = (z5 : ℤ) - 2 * OFFY) (hs6 : s6 = (z6 : ℤ) - 2 * OFFY) (hs7 : s7 = (z7 : ℤ) - 2 * OFFY) (hs8 : s8 = (z8 : ℤ) - 2 * OFFY) (hs9 : s9 = (z9 : ℤ) - 2 * OFFY) (hs10 : s10 = (z10 : ℤ) - 2 * OFFY) (hs11 : s11 = (z11 : ℤ) - 2 * OFFY)
    (h1 : 4 * K * (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11) + (y0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 + y9 + y10 + y11) ≤ T0 + 12 * OFFY)
    (h2 : q * (4 * K * (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11) + (y0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 + y9 + y10 + y11)) + (z0 + z1 + z2 + z3 + z4 + z5 + z6 + z7 + z8 + z9 + z10 + z11) ≤ T1 + q * (12 * OFFY) + 24 * OFFY) :
    4 * (K : ℤ) * E + B ≤ T0 ∧ (q : ℤ) * (4 * (K : ℤ) * E + B) + D ≤ T1 := by
  subst hE hB hD hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10 hp11 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hs11
  have h1' : ((4 * K * (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11) + (y0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 + y9 + y10 + y11) : ℕ) : ℤ) ≤ ((T0 + 12 * OFFY : ℕ) : ℤ) := Nat.cast_le.mpr h1
  have h2' : ((q * (4 * K * (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11) + (y0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 + y9 + y10 + y11)) + (z0 + z1 + z2 + z3 + z4 + z5 + z6 + z7 + z8 + z9 + z10 + z11) : ℕ) : ℤ)
      ≤ ((T1 + q * (12 * OFFY) + 24 * OFFY : ℕ) : ℤ) := Nat.cast_le.mpr h2
  push_cast at h1' h2'
  exact ⟨by linear_combination h1', by linear_combination h2'⟩

theorem block_ineq {n : ℕ} (G : SimpleGraph (Fin n → Bool)) [DecidableRel G.Adj]
    (hG : ¬ HasSquare G) {TB K T0 T1 q : ℕ}
    (hH : ∀ e < 2, ∀ f1 < 8, ∀ f2 < 8, yhi TB e f1 f2 = ylo TB e f1 f1 + ylo TB e f2 f2)
    (hL : allBelow TB K T0 T1 q 4096 = true)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : Fin n → Bool) :
    4 * (K : ℤ) * ecnt G x i j k + blk G TB x i j k ≤ T0 ∧
    (q : ℤ) * (4 * (K : ℤ) * ecnt G x i j k + blk G TB x i j k) + dblk G TB x i j k ≤ T1 := by
  have t0 : Ψ G TB (V007.rel x i j k (false, false, false)) i j k = (ylo TB (ind G (V007.rel x i j k (false, false, false)) i) ((ind G (V007.rel x i j k (false, false, false)) j) + 2 * (ind G (V007.rel x i j k (true, false, false)) j) + 4 * (ind G (V007.rel x i j k (false, true, false)) i)) ((ind G (V007.rel x i j k (false, false, false)) k) + 2 * (ind G (V007.rel x i j k (true, false, false)) k) + 4 * (ind G (V007.rel x i j k (false, false, true)) i)) : ℤ) - OFFY := by
    simp only [Ψ, fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have t1 : Ψ G TB (V007.rel x i j k (false, true, false)) i j k = (ylo TB (ind G (V007.rel x i j k (false, true, false)) i) ((ind G (V007.rel x i j k (false, false, false)) j) + 2 * (ind G (V007.rel x i j k (true, false, false)) j) + 4 * (ind G (V007.rel x i j k (false, false, false)) i)) ((ind G (V007.rel x i j k (false, true, false)) k) + 2 * (ind G (V007.rel x i j k (true, true, false)) k) + 4 * (ind G (V007.rel x i j k (false, true, true)) i)) : ℤ) - OFFY := by
    simp only [Ψ, fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have t2 : Ψ G TB (V007.rel x i j k (false, false, true)) i j k = (ylo TB (ind G (V007.rel x i j k (false, false, true)) i) ((ind G (V007.rel x i j k (false, false, true)) j) + 2 * (ind G (V007.rel x i j k (true, false, true)) j) + 4 * (ind G (V007.rel x i j k (false, true, true)) i)) ((ind G (V007.rel x i j k (false, false, false)) k) + 2 * (ind G (V007.rel x i j k (true, false, false)) k) + 4 * (ind G (V007.rel x i j k (false, false, false)) i)) : ℤ) - OFFY := by
    simp only [Ψ, fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have t3 : Ψ G TB (V007.rel x i j k (false, true, true)) i j k = (ylo TB (ind G (V007.rel x i j k (false, true, true)) i) ((ind G (V007.rel x i j k (false, false, true)) j) + 2 * (ind G (V007.rel x i j k (true, false, true)) j) + 4 * (ind G (V007.rel x i j k (false, false, true)) i)) ((ind G (V007.rel x i j k (false, true, false)) k) + 2 * (ind G (V007.rel x i j k (true, true, false)) k) + 4 * (ind G (V007.rel x i j k (false, true, false)) i)) : ℤ) - OFFY := by
    simp only [Ψ, fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have t4 : Ψ G TB (V007.rel x i j k (false, false, false)) j i k = (ylo TB (ind G (V007.rel x i j k (false, false, false)) j) ((ind G (V007.rel x i j k (false, false, false)) i) + 2 * (ind G (V007.rel x i j k (false, true, false)) i) + 4 * (ind G (V007.rel x i j k (true, false, false)) j)) ((ind G (V007.rel x i j k (false, false, false)) k) + 2 * (ind G (V007.rel x i j k (false, true, false)) k) + 4 * (ind G (V007.rel x i j k (false, false, true)) j)) : ℤ) - OFFY := by
    simp only [Ψ, fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have t5 : Ψ G TB (V007.rel x i j k (true, false, false)) j i k = (ylo TB (ind G (V007.rel x i j k (true, false, false)) j) ((ind G (V007.rel x i j k (false, false, false)) i) + 2 * (ind G (V007.rel x i j k (false, true, false)) i) + 4 * (ind G (V007.rel x i j k (false, false, false)) j)) ((ind G (V007.rel x i j k (true, false, false)) k) + 2 * (ind G (V007.rel x i j k (true, true, false)) k) + 4 * (ind G (V007.rel x i j k (true, false, true)) j)) : ℤ) - OFFY := by
    simp only [Ψ, fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have t6 : Ψ G TB (V007.rel x i j k (false, false, true)) j i k = (ylo TB (ind G (V007.rel x i j k (false, false, true)) j) ((ind G (V007.rel x i j k (false, false, true)) i) + 2 * (ind G (V007.rel x i j k (false, true, true)) i) + 4 * (ind G (V007.rel x i j k (true, false, true)) j)) ((ind G (V007.rel x i j k (false, false, false)) k) + 2 * (ind G (V007.rel x i j k (false, true, false)) k) + 4 * (ind G (V007.rel x i j k (false, false, false)) j)) : ℤ) - OFFY := by
    simp only [Ψ, fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have t7 : Ψ G TB (V007.rel x i j k (true, false, true)) j i k = (ylo TB (ind G (V007.rel x i j k (true, false, true)) j) ((ind G (V007.rel x i j k (false, false, true)) i) + 2 * (ind G (V007.rel x i j k (false, true, true)) i) + 4 * (ind G (V007.rel x i j k (false, false, true)) j)) ((ind G (V007.rel x i j k (true, false, false)) k) + 2 * (ind G (V007.rel x i j k (true, true, false)) k) + 4 * (ind G (V007.rel x i j k (true, false, false)) j)) : ℤ) - OFFY := by
    simp only [Ψ, fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have t8 : Ψ G TB (V007.rel x i j k (false, false, false)) k i j = (ylo TB (ind G (V007.rel x i j k (false, false, false)) k) ((ind G (V007.rel x i j k (false, false, false)) i) + 2 * (ind G (V007.rel x i j k (false, false, true)) i) + 4 * (ind G (V007.rel x i j k (true, false, false)) k)) ((ind G (V007.rel x i j k (false, false, false)) j) + 2 * (ind G (V007.rel x i j k (false, false, true)) j) + 4 * (ind G (V007.rel x i j k (false, true, false)) k)) : ℤ) - OFFY := by
    simp only [Ψ, fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have t9 : Ψ G TB (V007.rel x i j k (true, false, false)) k i j = (ylo TB (ind G (V007.rel x i j k (true, false, false)) k) ((ind G (V007.rel x i j k (false, false, false)) i) + 2 * (ind G (V007.rel x i j k (false, false, true)) i) + 4 * (ind G (V007.rel x i j k (false, false, false)) k)) ((ind G (V007.rel x i j k (true, false, false)) j) + 2 * (ind G (V007.rel x i j k (true, false, true)) j) + 4 * (ind G (V007.rel x i j k (true, true, false)) k)) : ℤ) - OFFY := by
    simp only [Ψ, fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have t10 : Ψ G TB (V007.rel x i j k (false, true, false)) k i j = (ylo TB (ind G (V007.rel x i j k (false, true, false)) k) ((ind G (V007.rel x i j k (false, true, false)) i) + 2 * (ind G (V007.rel x i j k (false, true, true)) i) + 4 * (ind G (V007.rel x i j k (true, true, false)) k)) ((ind G (V007.rel x i j k (false, false, false)) j) + 2 * (ind G (V007.rel x i j k (false, false, true)) j) + 4 * (ind G (V007.rel x i j k (false, false, false)) k)) : ℤ) - OFFY := by
    simp only [Ψ, fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have t11 : Ψ G TB (V007.rel x i j k (true, true, false)) k i j = (ylo TB (ind G (V007.rel x i j k (true, true, false)) k) ((ind G (V007.rel x i j k (false, true, false)) i) + 2 * (ind G (V007.rel x i j k (false, true, true)) i) + 4 * (ind G (V007.rel x i j k (false, true, false)) k)) ((ind G (V007.rel x i j k (true, false, false)) j) + 2 * (ind G (V007.rel x i j k (true, false, true)) j) + 4 * (ind G (V007.rel x i j k (true, false, false)) k)) : ℤ) - OFFY := by
    simp only [Ψ, fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have d0 : Ψ G TB (V007.rel x i j k (false, false, false)) i j j + Ψ G TB (V007.rel x i j k (false, false, false)) i k k = (yhi TB (ind G (V007.rel x i j k (false, false, false)) i) ((ind G (V007.rel x i j k (false, false, false)) j) + 2 * (ind G (V007.rel x i j k (true, false, false)) j) + 4 * (ind G (V007.rel x i j k (false, true, false)) i)) ((ind G (V007.rel x i j k (false, false, false)) k) + 2 * (ind G (V007.rel x i j k (true, false, false)) k) + 4 * (ind G (V007.rel x i j k (false, false, true)) i)) : ℤ) - 2 * OFFY := by
    rw [Ψd_pair G hH]; simp only [fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have d1 : Ψ G TB (V007.rel x i j k (false, true, false)) i j j + Ψ G TB (V007.rel x i j k (false, true, false)) i k k = (yhi TB (ind G (V007.rel x i j k (false, true, false)) i) ((ind G (V007.rel x i j k (false, false, false)) j) + 2 * (ind G (V007.rel x i j k (true, false, false)) j) + 4 * (ind G (V007.rel x i j k (false, false, false)) i)) ((ind G (V007.rel x i j k (false, true, false)) k) + 2 * (ind G (V007.rel x i j k (true, true, false)) k) + 4 * (ind G (V007.rel x i j k (false, true, true)) i)) : ℤ) - 2 * OFFY := by
    rw [Ψd_pair G hH]; simp only [fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have d2 : Ψ G TB (V007.rel x i j k (false, false, true)) i j j + Ψ G TB (V007.rel x i j k (false, false, true)) i k k = (yhi TB (ind G (V007.rel x i j k (false, false, true)) i) ((ind G (V007.rel x i j k (false, false, true)) j) + 2 * (ind G (V007.rel x i j k (true, false, true)) j) + 4 * (ind G (V007.rel x i j k (false, true, true)) i)) ((ind G (V007.rel x i j k (false, false, false)) k) + 2 * (ind G (V007.rel x i j k (true, false, false)) k) + 4 * (ind G (V007.rel x i j k (false, false, false)) i)) : ℤ) - 2 * OFFY := by
    rw [Ψd_pair G hH]; simp only [fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have d3 : Ψ G TB (V007.rel x i j k (false, true, true)) i j j + Ψ G TB (V007.rel x i j k (false, true, true)) i k k = (yhi TB (ind G (V007.rel x i j k (false, true, true)) i) ((ind G (V007.rel x i j k (false, false, true)) j) + 2 * (ind G (V007.rel x i j k (true, false, true)) j) + 4 * (ind G (V007.rel x i j k (false, false, true)) i)) ((ind G (V007.rel x i j k (false, true, false)) k) + 2 * (ind G (V007.rel x i j k (true, true, false)) k) + 4 * (ind G (V007.rel x i j k (false, true, false)) i)) : ℤ) - 2 * OFFY := by
    rw [Ψd_pair G hH]; simp only [fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have d4 : Ψ G TB (V007.rel x i j k (false, false, false)) j i i + Ψ G TB (V007.rel x i j k (false, false, false)) j k k = (yhi TB (ind G (V007.rel x i j k (false, false, false)) j) ((ind G (V007.rel x i j k (false, false, false)) i) + 2 * (ind G (V007.rel x i j k (false, true, false)) i) + 4 * (ind G (V007.rel x i j k (true, false, false)) j)) ((ind G (V007.rel x i j k (false, false, false)) k) + 2 * (ind G (V007.rel x i j k (false, true, false)) k) + 4 * (ind G (V007.rel x i j k (false, false, true)) j)) : ℤ) - 2 * OFFY := by
    rw [Ψd_pair G hH]; simp only [fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have d5 : Ψ G TB (V007.rel x i j k (true, false, false)) j i i + Ψ G TB (V007.rel x i j k (true, false, false)) j k k = (yhi TB (ind G (V007.rel x i j k (true, false, false)) j) ((ind G (V007.rel x i j k (false, false, false)) i) + 2 * (ind G (V007.rel x i j k (false, true, false)) i) + 4 * (ind G (V007.rel x i j k (false, false, false)) j)) ((ind G (V007.rel x i j k (true, false, false)) k) + 2 * (ind G (V007.rel x i j k (true, true, false)) k) + 4 * (ind G (V007.rel x i j k (true, false, true)) j)) : ℤ) - 2 * OFFY := by
    rw [Ψd_pair G hH]; simp only [fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have d6 : Ψ G TB (V007.rel x i j k (false, false, true)) j i i + Ψ G TB (V007.rel x i j k (false, false, true)) j k k = (yhi TB (ind G (V007.rel x i j k (false, false, true)) j) ((ind G (V007.rel x i j k (false, false, true)) i) + 2 * (ind G (V007.rel x i j k (false, true, true)) i) + 4 * (ind G (V007.rel x i j k (true, false, true)) j)) ((ind G (V007.rel x i j k (false, false, false)) k) + 2 * (ind G (V007.rel x i j k (false, true, false)) k) + 4 * (ind G (V007.rel x i j k (false, false, false)) j)) : ℤ) - 2 * OFFY := by
    rw [Ψd_pair G hH]; simp only [fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have d7 : Ψ G TB (V007.rel x i j k (true, false, true)) j i i + Ψ G TB (V007.rel x i j k (true, false, true)) j k k = (yhi TB (ind G (V007.rel x i j k (true, false, true)) j) ((ind G (V007.rel x i j k (false, false, true)) i) + 2 * (ind G (V007.rel x i j k (false, true, true)) i) + 4 * (ind G (V007.rel x i j k (false, false, true)) j)) ((ind G (V007.rel x i j k (true, false, false)) k) + 2 * (ind G (V007.rel x i j k (true, true, false)) k) + 4 * (ind G (V007.rel x i j k (true, false, false)) j)) : ℤ) - 2 * OFFY := by
    rw [Ψd_pair G hH]; simp only [fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have d8 : Ψ G TB (V007.rel x i j k (false, false, false)) k i i + Ψ G TB (V007.rel x i j k (false, false, false)) k j j = (yhi TB (ind G (V007.rel x i j k (false, false, false)) k) ((ind G (V007.rel x i j k (false, false, false)) i) + 2 * (ind G (V007.rel x i j k (false, false, true)) i) + 4 * (ind G (V007.rel x i j k (true, false, false)) k)) ((ind G (V007.rel x i j k (false, false, false)) j) + 2 * (ind G (V007.rel x i j k (false, false, true)) j) + 4 * (ind G (V007.rel x i j k (false, true, false)) k)) : ℤ) - 2 * OFFY := by
    rw [Ψd_pair G hH]; simp only [fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have d9 : Ψ G TB (V007.rel x i j k (true, false, false)) k i i + Ψ G TB (V007.rel x i j k (true, false, false)) k j j = (yhi TB (ind G (V007.rel x i j k (true, false, false)) k) ((ind G (V007.rel x i j k (false, false, false)) i) + 2 * (ind G (V007.rel x i j k (false, false, true)) i) + 4 * (ind G (V007.rel x i j k (false, false, false)) k)) ((ind G (V007.rel x i j k (true, false, false)) j) + 2 * (ind G (V007.rel x i j k (true, false, true)) j) + 4 * (ind G (V007.rel x i j k (true, true, false)) k)) : ℤ) - 2 * OFFY := by
    rw [Ψd_pair G hH]; simp only [fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have d10 : Ψ G TB (V007.rel x i j k (false, true, false)) k i i + Ψ G TB (V007.rel x i j k (false, true, false)) k j j = (yhi TB (ind G (V007.rel x i j k (false, true, false)) k) ((ind G (V007.rel x i j k (false, true, false)) i) + 2 * (ind G (V007.rel x i j k (false, true, true)) i) + 4 * (ind G (V007.rel x i j k (true, true, false)) k)) ((ind G (V007.rel x i j k (false, false, false)) j) + 2 * (ind G (V007.rel x i j k (false, false, true)) j) + 4 * (ind G (V007.rel x i j k (false, false, false)) k)) : ℤ) - 2 * OFFY := by
    rw [Ψd_pair G hH]; simp only [fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have d11 : Ψ G TB (V007.rel x i j k (true, true, false)) k i i + Ψ G TB (V007.rel x i j k (true, true, false)) k j j = (yhi TB (ind G (V007.rel x i j k (true, true, false)) k) ((ind G (V007.rel x i j k (false, true, false)) i) + 2 * (ind G (V007.rel x i j k (false, true, true)) i) + 4 * (ind G (V007.rel x i j k (false, true, false)) k)) ((ind G (V007.rel x i j k (true, false, false)) j) + 2 * (ind G (V007.rel x i j k (true, false, true)) j) + 4 * (ind G (V007.rel x i j k (true, false, false)) k)) : ℤ) - 2 * OFFY := by
    rw [Ψd_pair G hH]; simp only [fl, flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true]
  have f0 : (ind G (V007.rel x i j k (false, false, false)) i) + (ind G (V007.rel x i j k (false, false, false)) j) + (ind G (V007.rel x i j k (true, false, false)) j) + (ind G (V007.rel x i j k (false, true, false)) i) ≠ 4 := by
    have h := face_ne G hG hij (V007.rel x i j k (false, false, false))
    simpa only [flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true] using h
  have f1 : (ind G (V007.rel x i j k (false, false, true)) i) + (ind G (V007.rel x i j k (false, false, true)) j) + (ind G (V007.rel x i j k (true, false, true)) j) + (ind G (V007.rel x i j k (false, true, true)) i) ≠ 4 := by
    have h := face_ne G hG hij (V007.rel x i j k (false, false, true))
    simpa only [flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true] using h
  have f2 : (ind G (V007.rel x i j k (false, false, false)) i) + (ind G (V007.rel x i j k (false, false, false)) k) + (ind G (V007.rel x i j k (true, false, false)) k) + (ind G (V007.rel x i j k (false, false, true)) i) ≠ 4 := by
    have h := face_ne G hG hik (V007.rel x i j k (false, false, false))
    simpa only [flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true] using h
  have f3 : (ind G (V007.rel x i j k (false, true, false)) i) + (ind G (V007.rel x i j k (false, true, false)) k) + (ind G (V007.rel x i j k (true, true, false)) k) + (ind G (V007.rel x i j k (false, true, true)) i) ≠ 4 := by
    have h := face_ne G hG hik (V007.rel x i j k (false, true, false))
    simpa only [flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true] using h
  have f4 : (ind G (V007.rel x i j k (false, false, false)) j) + (ind G (V007.rel x i j k (false, false, false)) k) + (ind G (V007.rel x i j k (false, true, false)) k) + (ind G (V007.rel x i j k (false, false, true)) j) ≠ 4 := by
    have h := face_ne G hG hjk (V007.rel x i j k (false, false, false))
    simpa only [flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true] using h
  have f5 : (ind G (V007.rel x i j k (true, false, false)) j) + (ind G (V007.rel x i j k (true, false, false)) k) + (ind G (V007.rel x i j k (true, true, false)) k) + (ind G (V007.rel x i j k (true, false, true)) j) ≠ 4 := by
    have h := face_ne G hG hjk (V007.rel x i j k (true, false, false))
    simpa only [flip_rel1 hij hik hjk, flip_rel2 hij hik hjk, flip_rel3 hij hik hjk, ind_rel1 G hij hik hjk, ind_rel2 G hij hik hjk, ind_rel3 G hij hik hjk, Bool.not_false, Bool.not_true] using h
  obtain ⟨h1, h2⟩ := loc12 hL (ind G (V007.rel x i j k (false, false, false)) i) (ind G (V007.rel x i j k (false, true, false)) i) (ind G (V007.rel x i j k (false, false, true)) i) (ind G (V007.rel x i j k (false, true, true)) i) (ind G (V007.rel x i j k (false, false, false)) j) (ind G (V007.rel x i j k (true, false, false)) j) (ind G (V007.rel x i j k (false, false, true)) j) (ind G (V007.rel x i j k (true, false, true)) j) (ind G (V007.rel x i j k (false, false, false)) k) (ind G (V007.rel x i j k (true, false, false)) k) (ind G (V007.rel x i j k (false, true, false)) k) (ind G (V007.rel x i j k (true, true, false)) k) (ind_le_one G _ _) (ind_le_one G _ _) (ind_le_one G _ _) (ind_le_one G _ _) (ind_le_one G _ _) (ind_le_one G _ _) (ind_le_one G _ _) (ind_le_one G _ _) (ind_le_one G _ _) (ind_le_one G _ _) (ind_le_one G _ _) (ind_le_one G _ _) f0 f1 f2 f3 f4 f5
  exact fin_step (by simp only [ecnt, Fintype.sum_prod_type, Fintype.sum_bool]; ring)
    (by simp only [blk, Fintype.sum_prod_type, Fintype.sum_bool]; ring)
    (by simp only [dblk, Fintype.sum_prod_type, Fintype.sum_bool]; ring)
    t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 h1 h2

/-! ## Sums over ordered triples of distinct directions -/

def trip {n : ℕ} (F : Fin n → Fin n → Fin n → ℤ) : ℤ :=
  ∑ t : Fin n × Fin n × Fin n,
    if t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 then F t.1 t.2.1 t.2.2 else 0

theorem trip_le {n : ℕ} {F H : Fin n → Fin n → Fin n → ℤ}
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → F i j k ≤ H i j k) : trip F ≤ trip H := by
  unfold trip
  refine Finset.sum_le_sum fun t _ => ?_
  split_ifs with hc
  · exact h _ _ _ hc.1 hc.2.1 hc.2.2
  · exact le_rfl

theorem trip_congr {n : ℕ} {F H : Fin n → Fin n → Fin n → ℤ}
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → F i j k = H i j k) : trip F = trip H :=
  le_antisymm (trip_le fun i j k a b c => (h i j k a b c).le)
    (trip_le fun i j k a b c => (h i j k a b c).ge)

theorem trip_add {n : ℕ} (F H : Fin n → Fin n → Fin n → ℤ) :
    trip (fun i j k => F i j k + H i j k) = trip F + trip H := by
  unfold trip
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem trip_mul {n : ℕ} (c : ℤ) (F : Fin n → Fin n → Fin n → ℤ) :
    trip (fun i j k => c * F i j k) = c * trip F := by
  unfold trip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem trip_perm1 {n : ℕ} (F : Fin n → Fin n → Fin n → ℤ) :
    trip (fun i j k => F j i k) = trip F := by
  unfold trip
  refine Fintype.sum_equiv
    ⟨fun t => (t.2.1, t.1, t.2.2), fun t => (t.2.1, t.1, t.2.2), fun t => rfl, fun t => rfl⟩
    _ _ fun t => ?_
  simp only [Equiv.coe_fn_mk]
  by_cases h : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  · rw [if_pos h, if_pos ⟨h.1.symm, h.2.2, h.2.1⟩]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.2, h'.2.1⟩)]

theorem trip_perm2 {n : ℕ} (F : Fin n → Fin n → Fin n → ℤ) :
    trip (fun i j k => F k i j) = trip F := by
  unfold trip
  refine Fintype.sum_equiv
    ⟨fun t => (t.2.2, t.1, t.2.1), fun t => (t.2.1, t.2.2, t.1), fun t => rfl, fun t => rfl⟩
    _ _ fun t => ?_
  simp only [Equiv.coe_fn_mk]
  by_cases h : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  · rw [if_pos h, if_pos ⟨h.2.1.symm, h.2.2.symm, h.1⟩]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.2, h'.1.symm, h'.2.1.symm⟩)]

theorem trip_nested {n : ℕ} (F : Fin n → Fin n → Fin n → ℤ) :
    trip F = ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, F i j k := by
  unfold trip
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : ∀ j : Fin n, (Finset.univ.erase i).erase j
      = Finset.univ.filter (fun k => i ≠ k ∧ j ≠ k) := by
    intro j; ext k
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨Ne.symm h2, Ne.symm h1⟩
  have ht : (Finset.univ.erase i : Finset (Fin n)) = Finset.univ.filter (fun j => i ≠ j) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
    exact ne_comm
  simp only [hs]
  rw [ht, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_filter]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

theorem trip_const {n : ℕ} (c : ℤ) :
    trip (fun (_ _ _ : Fin n) => c) = ((n * (n - 1) * (n - 2) : ℕ) : ℤ) * c := by
  rw [trip_nested]
  have := V007.sum_triples_const (Finset.univ : Finset (Fin n)) c
  simpa using this

theorem trip_first {n : ℕ} (f : Fin n → ℤ) :
    trip (fun i _ _ => f i) = (((n - 1) * (n - 2) : ℕ) : ℤ) * ∑ i, f i := by
  rw [trip_nested, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ j ∈ Finset.univ.erase i, #((Finset.univ.erase i).erase j) = n - 2 := by
    intro j hj
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp; omega
  calc ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, f i
      = ∑ j ∈ Finset.univ.erase i, ((n - 2 : ℕ) : ℤ) * f i := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.sum_const, h1 j hj, nsmul_eq_mul]
    _ = (((n - 1) * (n - 2) : ℕ) : ℤ) * f i := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), nsmul_eq_mul]
        simp; ring

theorem trip_swap23 {n : ℕ} (F : Fin n → Fin n → Fin n → ℤ) :
    trip (fun i j k => F i k j) = trip F := by
  unfold trip
  refine Fintype.sum_equiv
    ⟨fun t => (t.1, t.2.2, t.2.1), fun t => (t.1, t.2.2, t.2.1), fun t => rfl, fun t => rfl⟩
    _ _ fun t => ?_
  simp only [Equiv.coe_fn_mk]
  by_cases h : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  · rw [if_pos h, if_pos ⟨h.2.1, h.1, h.2.2.symm⟩]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.1, h'.1, h'.2.2.symm⟩)]

-- Sum over ordered pairs of distinct directions.
def pr {n : ℕ} (F : Fin n → Fin n → ℤ) : ℤ := ∑ i, ∑ j, if j ≠ i then F i j else 0

theorem trip_two {n : ℕ} (F : Fin n → Fin n → ℤ) :
    trip (fun i j (_ : Fin n) => F i j) = ((n - 2 : ℕ) : ℤ) * pr F := by
  rw [trip_nested, pr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.filter_ne', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_const, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
    nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.sub_sub]

theorem trip_six {n : ℕ} (F : Fin n → Fin n → ℤ) :
    trip (fun i j k => F i j + F i k + F j i + F j k + F k i + F k j)
      = 6 * (((n - 2 : ℕ) : ℤ) * pr F) := by
  have e1 : trip (fun i j k => F i k) = trip (fun i j (_ : Fin n) => F i j) :=
    trip_swap23 (fun i j _ => F i j)
  have e2 : trip (fun i j k => F j i) = trip (fun i j (_ : Fin n) => F i j) :=
    trip_perm1 (fun i j _ => F i j)
  have e3 : trip (fun i j k => F j k) = trip (fun i j (_ : Fin n) => F i j) :=
    (trip_perm2 (fun _ j k => F j k)).symm
  have e4 : trip (fun i j k => F k i) = trip (fun i j (_ : Fin n) => F i j) :=
    trip_perm2 (fun i j _ => F i j)
  have e5 : trip (fun i j k => F k j) = trip (fun i j (_ : Fin n) => F i j) := by
    rw [← e3]; exact trip_swap23 (fun i j k => F j k)
  rw [trip_add, trip_add, trip_add, trip_add, trip_add, e1, e2, e3, e4, e5, trip_two]
  ring

theorem pr_sum {n : ℕ} {α : Type*} [Fintype α] (F : α → Fin n → Fin n → ℤ) :
    pr (fun i j => ∑ x, F x i j) = ∑ x, pr (F x) := by
  unfold pr
  have h : ∀ i j : Fin n, (if j ≠ i then ∑ x, F x i j else 0) = ∑ x, (if j ≠ i then F x i j else 0) := by
    intro i j; split_ifs <;> simp
  simp only [h]
  calc ∑ i, ∑ j, ∑ x, (if j ≠ i then F x i j else 0)
      = ∑ i, ∑ x, ∑ j, (if j ≠ i then F x i j else 0) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem trip_sum {n : ℕ} {α : Type*} [Fintype α] (F : α → Fin n → Fin n → Fin n → ℤ) :
    trip (fun i j k => ∑ x, F x i j k) = ∑ x, trip (F x) := by
  unfold trip
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

theorem trip_split {n : ℕ} (F : Fin n → Fin n → Fin n → ℤ) :
    trip F + ∑ i, ∑ j, (if j ≠ i then F i j j else 0)
      = ∑ i, ∑ j, ∑ k, (if j ≠ i ∧ k ≠ i then F i j k else 0) := by
  unfold trip
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst hji; simp
  · have h : ∀ k, (if j ≠ i ∧ k ≠ i then F i j k else 0)
        = (if i ≠ j ∧ i ≠ k ∧ j ≠ k then F i j k else 0) + (if k = j then F i j k else 0) := by
      intro k
      by_cases hk : k = j
      · subst hk; simp [hji]
      · by_cases hki : k = i
        · subst hki; simp [hji, hk]
        · simp [hji, hk, hki, Ne.symm hji, Ne.symm hk, Ne.symm hki]
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [hji]

theorem psd_sum {ι : Type*} [Fintype ι] (R : List ℤ) (e : ℕ) (f : ι → ℕ) (p : ι → Prop)
    [DecidablePred p] :
    0 ≤ ∑ j, ∑ k, (if p j ∧ p k then Xt R e (f j) (f k) else 0) := by
  have key : ∀ j k, (if p j ∧ p k then Xt R e (f j) (f k) else 0)
      = (if p j ∧ p k then Rc R e 0 (f j) * Rc R e 0 (f k) else 0)
        + (if p j ∧ p k then Rc R e 1 (f j) * Rc R e 1 (f k) else 0)
        + (if p j ∧ p k then Rc R e 2 (f j) * Rc R e 2 (f k) else 0)
        + (if p j ∧ p k then Rc R e 3 (f j) * Rc R e 3 (f k) else 0)
        + (if p j ∧ p k then Rc R e 4 (f j) * Rc R e 4 (f k) else 0) := by
    intro j k; unfold Xt; split_ifs <;> simp
  have sq : ∀ r, ∑ j, ∑ k, (if p j ∧ p k then Rc R e r (f j) * Rc R e r (f k) else 0)
      = (∑ j, if p j then Rc R e r (f j) else 0) ^ 2 := by
    intro r
    rw [_root_.sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hj : p j <;> by_cases hk : p k <;> simp [hj, hk]
  simp only [key, Finset.sum_add_distrib, sq]
  positivity

section global

variable {n : ℕ} (G : SimpleGraph (Fin n → Bool)) [DecidableRel G.Adj]

def Ie (i : Fin n) : ℤ := ∑ x : Fin n → Bool, (ind G x i : ℤ)
def U (TB : ℕ) (i j k : Fin n) : ℤ := ∑ x : Fin n → Bool, Ψ G TB x i j k
def Vv (R : List ℤ) (i j k : Fin n) : ℤ := ∑ x : Fin n → Bool, Φ G R x i j k

theorem sum_x_flip (i : Fin n) (F : (Fin n → Bool) → ℤ) :
    ∑ x, F (flip x i) = ∑ x, F x :=
  Fintype.sum_equiv ⟨fun x => flip x i, fun x => flip x i, fun x => flip_flip x i,
    fun x => flip_flip x i⟩ _ _ fun x => rfl

theorem U_eq {R : List ℤ} {TB : ℕ}
    (hY : ∀ e < 2, ∀ f1 < 8, ∀ f2 < 8, (ylo TB e f1 f2 : ℤ)
      = Xt R e f1 f2 + Xt R e f2 f1 + Xt R e (sw f1) (sw f2) + Xt R e (sw f2) (sw f1) + OFFY)
    (i j k : Fin n) : U G TB i j k = 4 * Vv G R i j k := by
  unfold U Vv
  have h := sum_x_flip i (fun x => Φ G R x i j k)
  simp only [Ψ_eq G hY, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h]; ring

theorem block_expand (TB K : ℕ) (i j k : Fin n) :
    ∑ x : Fin n → Bool, (4 * (K : ℤ) * ecnt G x i j k + blk G TB x i j k)
      = 16 * K * (Ie G i + Ie G j + Ie G k) + 4 * (U G TB i j k + U G TB j i k + U G TB k i j) := by
  have e1 : ∀ u : Bool × Bool, ∑ x : Fin n → Bool,
      (ind G (V007.rel x i j k (false, u.1, u.2)) i : ℤ) = Ie G i :=
    fun u => V007.sum_x_rel i j k (false, u.1, u.2) (fun y => (ind G y i : ℤ))
  have e2 : ∀ u : Bool × Bool, ∑ x : Fin n → Bool,
      (ind G (V007.rel x i j k (u.1, false, u.2)) j : ℤ) = Ie G j :=
    fun u => V007.sum_x_rel i j k (u.1, false, u.2) (fun y => (ind G y j : ℤ))
  have e3 : ∀ u : Bool × Bool, ∑ x : Fin n → Bool,
      (ind G (V007.rel x i j k (u.1, u.2, false)) k : ℤ) = Ie G k :=
    fun u => V007.sum_x_rel i j k (u.1, u.2, false) (fun y => (ind G y k : ℤ))
  have f1 : ∀ u : Bool × Bool, ∑ x : Fin n → Bool,
      Ψ G TB (V007.rel x i j k (false, u.1, u.2)) i j k = U G TB i j k :=
    fun u => V007.sum_x_rel i j k (false, u.1, u.2) (fun y => Ψ G TB y i j k)
  have f2 : ∀ u : Bool × Bool, ∑ x : Fin n → Bool,
      Ψ G TB (V007.rel x i j k (u.1, false, u.2)) j i k = U G TB j i k :=
    fun u => V007.sum_x_rel i j k (u.1, false, u.2) (fun y => Ψ G TB y j i k)
  have f3 : ∀ u : Bool × Bool, ∑ x : Fin n → Bool,
      Ψ G TB (V007.rel x i j k (u.1, u.2, false)) k i j = U G TB k i j :=
    fun u => V007.sum_x_rel i j k (u.1, u.2, false) (fun y => Ψ G TB y k i j)
  have hx : ∀ x : Fin n → Bool, 4 * (K : ℤ) * ecnt G x i j k + blk G TB x i j k
      = ∑ u : Bool × Bool, (4 * (K : ℤ) * ((ind G (V007.rel x i j k (false, u.1, u.2)) i : ℤ)
          + (ind G (V007.rel x i j k (u.1, false, u.2)) j : ℤ)
          + (ind G (V007.rel x i j k (u.1, u.2, false)) k : ℤ))
        + (Ψ G TB (V007.rel x i j k (false, u.1, u.2)) i j k
          + Ψ G TB (V007.rel x i j k (u.1, false, u.2)) j i k
          + Ψ G TB (V007.rel x i j k (u.1, u.2, false)) k i j)) := by
    intro x
    unfold ecnt blk
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [hx]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, e1, e2, e3, f1, f2, f3]
  simp
  ring

theorem dblock_expand (TB : ℕ) (i j k : Fin n) :
    ∑ x : Fin n → Bool, dblk G TB x i j k
      = 4 * (U G TB i j j + U G TB i k k + U G TB j i i + U G TB j k k + U G TB k i i
        + U G TB k j j) := by
  have g : ∀ (s : Bool × Bool × Bool) (a b : Fin n), ∑ x : Fin n → Bool,
      Ψ G TB (V007.rel x i j k s) a b b = U G TB a b b :=
    fun s a b => V007.sum_x_rel i j k s (fun y => Ψ G TB y a b b)
  unfold dblk
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, g]
  simp
  ring

theorem psd_x {R : List ℤ} (x : Fin n → Bool) :
    0 ≤ trip (Φ G R x) + pr (fun i j => Φ G R x i j j) := by
  have hs := trip_split (Φ G R x)
  have hpsd : 0 ≤ ∑ i, ∑ j, ∑ k, (if j ≠ i ∧ k ≠ i then Φ G R x i j k else 0) :=
    Finset.sum_nonneg fun i _ => psd_sum R (ind G x i) (fl G x i) (fun j => j ≠ i)
  unfold pr
  linarith

theorem psd_global (R : List ℤ) :
    0 ≤ trip (Vv G R) + pr (fun i j => Vv G R i j j) := by
  have h1 : trip (Vv G R) = ∑ x : Fin n → Bool, trip (Φ G R x) := trip_sum (fun x => Φ G R x)
  have h2 : pr (fun i j => Vv G R i j j) = ∑ x : Fin n → Bool, pr (fun i j => Φ G R x i j j) :=
    pr_sum (fun x i j => Φ G R x i j j)
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun x _ => psd_x G x

theorem sum_Ie (hle : G ≤ hypercube n) : ∑ i, Ie G i = 2 * #G.edgeFinset := by
  unfold Ie
  rw [Finset.sum_comm]
  have h : ∀ x : Fin n → Bool, ∑ i, (ind G x i : ℤ) = (G.degree x : ℤ) := by
    intro x
    rw [← V007.card_D G hle x]
    unfold V007.D ind
    rw [Finset.card_filter]
    push_cast
    rfl
  simp only [h]
  have := G.sum_degrees_eq_twice_card_edges
  exact_mod_cast this

-- Both local inequalities, summed over all blocks.
theorem trip_main {R : List ℤ} {TB K T0 T1 q : ℕ} (hG : ¬ HasSquare G)
    (hY : ∀ e < 2, ∀ f1 < 8, ∀ f2 < 8, (ylo TB e f1 f2 : ℤ)
      = Xt R e f1 f2 + Xt R e f2 f1 + Xt R e (sw f1) (sw f2) + Xt R e (sw f2) (sw f1) + OFFY)
    (hblk : ∀ (x : Fin n → Bool) (i j k : Fin n), i ≠ j → i ≠ k → j ≠ k →
      4 * (K : ℤ) * ecnt G x i j k + blk G TB x i j k ≤ T0 ∧
      (q : ℤ) * (4 * (K : ℤ) * ecnt G x i j k + blk G TB x i j k) + dblk G TB x i j k ≤ T1) :
    48 * (K : ℤ) * (((n - 1) * (n - 2) : ℕ) : ℤ) * ∑ i, Ie G i + 48 * trip (Vv G R)
      ≤ ((n * (n - 1) * (n - 2) : ℕ) : ℤ) * (2 ^ n * T0) ∧
    (q : ℤ) * (48 * (K : ℤ) * (((n - 1) * (n - 2) : ℕ) : ℤ) * ∑ i, Ie G i + 48 * trip (Vv G R))
        + 96 * (((n - 2 : ℕ) : ℤ) * pr (fun i j => Vv G R i j j))
      ≤ ((n * (n - 1) * (n - 2) : ℕ) : ℤ) * (2 ^ n * T1) := by
  -- block totals
  have hA : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
      16 * (K : ℤ) * (Ie G i + Ie G j + Ie G k) + 4 * (U G TB i j k + U G TB j i k + U G TB k i j)
        ≤ 2 ^ n * T0 := by
    intro i j k hij hik hjk
    rw [← block_expand]
    calc ∑ x : Fin n → Bool, (4 * (K : ℤ) * ecnt G x i j k + blk G TB x i j k)
        ≤ ∑ _x : Fin n → Bool, (T0 : ℤ) := Finset.sum_le_sum fun x _ => (hblk x i j k hij hik hjk).1
      _ = 2 ^ n * T0 := by rw [Finset.sum_const, Finset.card_univ]; simp
  have hB : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
      (q : ℤ) * (16 * (K : ℤ) * (Ie G i + Ie G j + Ie G k)
        + 4 * (U G TB i j k + U G TB j i k + U G TB k i j))
        + 4 * (U G TB i j j + U G TB i k k + U G TB j i i + U G TB j k k + U G TB k i i
          + U G TB k j j) ≤ 2 ^ n * T1 := by
    intro i j k hij hik hjk
    rw [← block_expand, ← dblock_expand, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc ∑ x : Fin n → Bool, ((q : ℤ) * (4 * (K : ℤ) * ecnt G x i j k + blk G TB x i j k)
          + dblk G TB x i j k)
        ≤ ∑ _x : Fin n → Bool, (T1 : ℤ) := Finset.sum_le_sum fun x _ => (hblk x i j k hij hik hjk).2
      _ = 2 ^ n * T1 := by rw [Finset.sum_const, Finset.card_univ]; simp
  -- sum over ordered triples
  have tA := trip_le (F := fun i j k => 16 * (K : ℤ) * (Ie G i + Ie G j + Ie G k)
      + 4 * (U G TB i j k + U G TB j i k + U G TB k i j)) (H := fun _ _ _ => (2 ^ n * T0 : ℤ)) hA
  have tB := trip_le (F := fun i j k => (q : ℤ) * (16 * (K : ℤ) * (Ie G i + Ie G j + Ie G k)
      + 4 * (U G TB i j k + U G TB j i k + U G TB k i j))
      + 4 * (U G TB i j j + U G TB i k k + U G TB j i i + U G TB j k k + U G TB k i i
          + U G TB k j j)) (H := fun _ _ _ => (2 ^ n * T1 : ℤ)) hB
  rw [trip_const] at tA tB
  have hI : trip (fun i j k => Ie G i + Ie G j + Ie G k)
      = 3 * ((((n - 1) * (n - 2) : ℕ) : ℤ) * ∑ i, Ie G i) := by
    rw [trip_add, trip_add, trip_perm1 (fun i _ _ => Ie G i),
      trip_perm2 (fun i _ _ => Ie G i), trip_first]
    ring
  have hU4 : trip (U G TB) = 4 * trip (Vv G R) := by
    rw [← trip_mul]; exact trip_congr fun i j k _ _ _ => U_eq G hY i j k
  have hU : trip (fun i j k => U G TB i j k + U G TB j i k + U G TB k i j) = 12 * trip (Vv G R) := by
    rw [trip_add, trip_add, trip_perm1 (U G TB), trip_perm2 (U G TB), hU4]
    ring
  have hD : trip (fun i j k => U G TB i j j + U G TB i k k + U G TB j i i + U G TB j k k
      + U G TB k i i + U G TB k j j) = 24 * (((n - 2 : ℕ) : ℤ) * pr (fun i j => Vv G R i j j)) := by
    rw [trip_six (fun a b => U G TB a b b)]
    have : pr (fun a b => U G TB a b b) = 4 * pr (fun i j => Vv G R i j j) := by
      unfold pr
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · exact U_eq G hY i j j
      · simp
    rw [this]; ring
  have eA : trip (fun i j k => 16 * (K : ℤ) * (Ie G i + Ie G j + Ie G k)
      + 4 * (U G TB i j k + U G TB j i k + U G TB k i j))
      = 16 * (K : ℤ) * (3 * ((((n - 1) * (n - 2) : ℕ) : ℤ) * ∑ i, Ie G i))
        + 4 * (12 * trip (Vv G R)) := by
    rw [trip_add, trip_mul, trip_mul, hI, hU]
  have eB : trip (fun i j k => (q : ℤ) * (16 * (K : ℤ) * (Ie G i + Ie G j + Ie G k)
      + 4 * (U G TB i j k + U G TB j i k + U G TB k i j))
      + 4 * (U G TB i j j + U G TB i k k + U G TB j i i + U G TB j k k + U G TB k i i
          + U G TB k j j))
      = (q : ℤ) * (16 * (K : ℤ) * (3 * ((((n - 1) * (n - 2) : ℕ) : ℤ) * ∑ i, Ie G i))
        + 4 * (12 * trip (Vv G R)))
        + 4 * (24 * (((n - 2 : ℕ) : ℤ) * pr (fun i j => Vv G R i j j))) := by
    rw [trip_add, trip_mul, trip_mul, eA, hD]
  rw [eA] at tA
  rw [eB] at tB
  constructor
  · linarith
  · linarith

end global

/-! ## The bound from a certificate -/

theorem main_gen {R : List ℤ} {TB K T0 T1 n1 : ℕ}
    (hK : 0 < K) (hn1 : 3 ≤ n1)
    (hY : ∀ e < 2, ∀ f1 < 8, ∀ f2 < 8, (ylo TB e f1 f2 : ℤ)
      = Xt R e f1 f2 + Xt R e f2 f1 + Xt R e (sw f1) (sw f2) + Xt R e (sw f2) (sw f1) + OFFY)
    (hH : ∀ e < 2, ∀ f1 < 8, ∀ f2 < 8, yhi TB e f1 f2 = ylo TB e f1 f1 + ylo TB e f2 f2)
    (hL : allBelow TB K T0 T1 (2 * (n1 - 2)) 4096 = true)
    {n : ℕ} (hn : n1 ≤ n) :
    SqueezeBench.HypercubeC4.f n
      ≤ 2 ^ (n - 1) * n * (2 * (n - n1) * T0 + T1) / (96 * K * (n - 2)) := by
  refine f_le_of_forall_not_hasSquare (by rw [nMin_eq]; omega) fun G _ hle hG => ?_
  have hblk := fun (x : Fin n → Bool) (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) =>
    block_ineq G hG hH hL hij hik hjk x
  obtain ⟨tA, tB⟩ := trip_main G hG hY hblk
  have hP := psd_global G R
  have hI := sum_Ie G hle
  rw [hI] at tA tB
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (by norm_num) hK) (by omega))]
  set m := #G.edgeFinset with hm
  set tV := trip (Vv G R) with htV
  set pV := pr (fun i j => Vv G R i j j) with hpV
  have c1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have c2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have c3 : ((n1 - 2 : ℕ) : ℤ) = (n1 : ℤ) - 2 := by omega
  have c4 : ((n - n1 : ℕ) : ℤ) = (n : ℤ) - n1 := by omega
  have p2 : (2 : ℤ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  push_cast at tA tB
  rw [c1, c2] at tA tB
  rw [c3] at tB
  rw [p2] at tA tB
  -- weights: `2 (n - n1)` on the first check, `1` on the second
  have hw : (0 : ℤ) ≤ 2 * ((n : ℤ) - n1) := by omega
  have hA2 := mul_le_mul_of_nonneg_left tA hw
  have hn2 : (0 : ℤ) ≤ 48 * (2 * ((n : ℤ) - 2)) := by omega
  have hP2 := mul_nonneg hn2 hP
  have key : ((m : ℤ) * (96 * K * ((n : ℤ) - 2))) * (2 * ((n : ℤ) - 1) * ((n : ℤ) - 2))
      ≤ (2 ^ (n - 1) * (n : ℤ) * (2 * ((n : ℤ) - n1) * T0 + T1))
        * (2 * ((n : ℤ) - 1) * ((n : ℤ) - 2)) := by
    linear_combination hA2 + tB + hP2
  have hpos : (0 : ℤ) < 2 * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
    have h1 : (0 : ℤ) < (n : ℤ) - 1 := by omega
    have h2 : (0 : ℤ) < (n : ℤ) - 2 := by omega
    exact mul_pos (mul_pos (by norm_num) h1) h2
  have key2 := le_of_mul_le_mul_right key hpos
  have goalZ : ((m * (96 * K * (n - 2)) : ℕ) : ℤ)
      ≤ ((2 ^ (n - 1) * n * (2 * (n - n1) * T0 + T1) : ℕ) : ℤ) := by
    push_cast
    rw [c2, c4]
    exact key2
  exact_mod_cast goalZ

/-! ## The certificates used -/

def RA : List ℤ := [-1299, 2036, 2036, 2265, 202, 1103, 1103, -1018, 0, -2068, 2068, 0, 0, -1925, 1925, 0, 1938, 820, 820, -1647, 2240, 479, 479, -1375, 0, -854, 854, 0, 0, 917, -917, 0, 78, -110, -110, 66, -58, 143, 143, -95, 0, 2040, -2040, 0, 0, 2619, -2619, 0, -577, -18, -18, 987, 2480, -470, -469, 0, 0, -900, 900, 0, 0, 701, -701, 0, 0, 0, 0, 0, 0, 0, 0, 1138, 0, 0, 0, 0, 0, 0, 0, 0]

def TBA : ℕ := 19674050372497842559725402334161884139286158976150364953173667471851373335381406935422106858120973699474112849422155774102447648972974757245838842327107039895008173892304038552354673420920932436371963055875796921862879768537770375549147774755440523123986699817737009468170345866259432179425430340109813099266965381452707650472077820646887167507439728054304801270671695035213888717385832401759157127255522118852883675308330436317958029298925478740240882945004829267703951568404874228559415836785947448540932051389778596254815549784133065417400825318503388031616594390854355236120100092804601744242853641123062038121677411127248511264900483827830254501844213223290378489824882601219282770820512836382656175940815178709182651930249332209283763613527763910552548083621114326940358795364508717419544476691792651586400090217500951360310058963940691126254663206998457798035439695323568433851860846870968871074047450607210990306776344507898875665658100019554398094050998802098411877848188774081185999039052529720505308663309523652452453476844687129632440208879164535558758478631346629284067010582469388780163508767692608894587118007452253018789423351425180174779108950216003323173468574799471077034063412837498749405745987171757715848627532924139406888811533257837221537427836637354971484439150808492552661671253029742743514397386451229704685074476134565701447695613981218426897543133496575580401822319502458105397737627070812189169479393045046466930805219870556273019086373731387108813256706952089025275443518522690090789559523715831519417761324017360045526229052354761263905155618260428622549594982554940422917200752667813501784007998588010369383359969586523131004114981407610522567412427263923589511268000388168526108221933437084101938766971714972367088863152934841019973046631284251454534672472484336872753773972534665057049791755285376821596663189737320252835412420942411029757825724377635968232172639084335290152187896921075252571412063223318816348369695445293664512116084268023069715335861078047650784758651516455100004787366158795187694872523810147971953726450317059994717485515418704149177898135816580774277186285571081693365708627917957626621651347223593829662326240667368541831238369497472068362871701984190113972835965127504951551489848539385018564371976843369764486807410510369006063314498916020584848421565842880898757929094189110348552923913208501319225495602554939880523314635968980013049644910667115358766115995911878606343079988279430067821460039245011396

theorem tabA_Y : ∀ e < 2, ∀ f1 < 8, ∀ f2 < 8, (ylo TBA e f1 f2 : ℤ)
    = Xt RA e f1 f2 + Xt RA e f2 f1 + Xt RA e (sw f1) (sw f2) + Xt RA e (sw f2) (sw f1) + OFFY := by
  decide +kernel

theorem tabA_H : ∀ e < 2, ∀ f1 < 8, ∀ f2 < 8, yhi TBA e f1 f2 = ylo TBA e f1 f1 + ylo TBA e f2 f2 := by
  decide +kernel

theorem locA : allBelow TBA Kc T0 T1 (2 * (N1 - 2)) 4096 = true := by decide +kernel

theorem main {n : ℕ} (hn : N1 ≤ n) : SqueezeBench.HypercubeC4.f n ≤ bound n :=
  main_gen (R := RA) (by decide) (by decide) tabA_Y tabA_H locA hn

def RB : List ℤ := [0, -2711, 2711, 0, 0, -2050, 2050, 0, -2021, 1623, 1623, 2498, -812, 909, 909, -474, 1169, 1460, 1460, -1184, 1661, 680, 680, -1464, 0, 811, -811, 0, 0, -1073, 1073, 0, -91, 131, 131, -172, -85, -101, -101, 138, -4, 2253, -2254, 3, 4, 2244, -2247, 0, -1960, -335, -334, 1681, 1966, -627, -618, 0, -1, -887, 887, 1, 1, 890, -891, 0, 0, 0, 0, 0, 0, 0, 0, 1254, 0, 0, 0, 0, 0, 0, 0, 0]

def TBB : ℕ := 20237783776481971829320108200657180940624755656834984389679680103366951575141146323962146919976564576921085637945135296007957832960239211392443948584675019748122251831835508841963953899656989180736051292801024167449382811850198341765870068941960826871952264302967975178287732986727544829277123929390103811141548139044000003405617182800291723451038558188621109867527317558741846705373863879499949471755426416928825101591183786055452704757482636431654298557075624378288210563063986809819755893407540338010986967479375727061424496327217053965273222786554230484706078235248833792643627425646664991384221194346379987028173269245622294221849678784847742898602296565522445007973227310236231898586900224300656719648790716943485221721421146657940103917139136290609261065648045195658843586914428912713806199101957423132246458043487985138791732761326073864264870842768082415311308294179428498999868704157134203431857250148614866459507685780464438148010632327534658257225857439732476154568275373516089671446808109218675778878890293958035824503215133181422320004814192735192818821659127378086328117249962721658882682985054229657569087439301197694567033859987817648749482326144987429321083869184833416095126566711171086122019505231495827648592945879244773961825899375535294543537842448028199516726422057267394440432317135210485665270752597583286444265575376067798791984103954643328916635848645440599025156928749223442531890481701364210749045522987368923331460244597403545435174294134931952053935502122644170595212265033362875353051626427886823450140258024382090976474436629026000184654896692578446552448440169631093866299818391242431563273027213872136393146594883077682746299175596326220265225230985535841789901499718366810716104275650947981318712776349951357659846950154788851907160125842288464805962372044567203246489564636343453444522642619006160095905891361567808455143066672868635263650886535752749565000985163272601918463381388038865236936671293270131072094114877076466727017660336645062408481382219413399529755598778878184792012167570129879476283759570791136306598033842820622330311853847830134017298125225330562489080409742718334855054447003624470571022444931923664843394586719986599637114444444422098495993868902540693205384922959370281736788590230097451799781580521879511155116030520082194761210190853188539216472111830064430829451349700157801640260872614552003771046639429204981032853542427461400415236067170465160944341893521847584084153457343393055144013857620309324

theorem tabB_Y : ∀ e < 2, ∀ f1 < 8, ∀ f2 < 8, (ylo TBB e f1 f2 : ℤ)
    = Xt RB e f1 f2 + Xt RB e f2 f1 + Xt RB e (sw f1) (sw f2) + Xt RB e (sw f2) (sw f1) + OFFY := by
  decide +kernel

theorem tabB_H : ∀ e < 2, ∀ f1 < 8, ∀ f2 < 8, yhi TBB e f1 f2 = ylo TBB e f1 f1 + ylo TBB e f2 f2 := by
  decide +kernel

theorem locB : allBelow TBB KcB T0B T1B (2 * (N1B - 2)) 4096 = true := by decide +kernel

theorem mainB {n : ℕ} (hn : N1B ≤ n) : SqueezeBench.HypercubeC4.f n ≤ boundB n :=
  main_gen (R := RB) (by decide) (by decide) tabB_Y tabB_H locB hn

theorem v_valid : SqueezeBench.UpperBoundHolds SqueezeBench.HypercubeC4.f v := by
  intro n
  unfold v
  split_ifs with h h'
  · exact V007.valid n
  · exact main (by omega)
  · exact le_min (main (by omega)) (mainB (by omega))


theorem valid : SqueezeBench.UpperBoundHolds SqueezeBench.HypercubeC4.f record :=
  SqueezeBench.minWith_valid SqueezeBench.HypercubeC4.Upper.V007.valid v_valid

theorem improves : SqueezeBench.ImprovesUpper SqueezeBench.HypercubeC4.Upper.V007.record record :=
  SqueezeBench.minWith_improves

theorem strict :
    SqueezeBench.StrictlyImprovesUpper SqueezeBench.HypercubeC4.nMin SqueezeBench.HypercubeC4.Upper.V007.record record :=
  SqueezeBench.minWith_strict (nMin := SqueezeBench.HypercubeC4.nMin) (n₀ := 15) (by decide) (by decide)

end SqueezeBench.HypercubeC4.Upper.V008
