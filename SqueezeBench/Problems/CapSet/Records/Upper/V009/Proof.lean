import SqueezeBench.Problems.CapSet.Records.Upper.V009.Def
import SqueezeBench.Problems.CapSet.Records.Upper.V008.Proof

/- Natsuki Yamaguchi (Copull) · https://copull.ai · https://github.com/copull-ai/proofs -/

namespace SqueezeBench.CapSet.Upper.V009

open Finset V007

namespace Plane

/-! ### Local inequalities on three rows of section sizes

The tests use total and extremal entries, so cyclic permutations of a row
make no difference. For each fixed sum, `rows` lists all admissible rows,
optionally placing a smallest entry at index zero. The first two shifts
are free, and the third shift makes their sum zero. This preserves all
nine transversals, which are the triples with indices summing to zero.
-/

structure Row where
  x : ℕ
  y : ℕ
  z : ℕ

abbrev Test := ℕ → ℕ → ℕ → Bool

def small : Test := fun x y z =>
  (x+y+z < 9) || ((x+y+z == 9) && (min (min x y) z == 1 || min (min x y) z == 3))

def large : Test := fun x y z =>
  (x+y+z < 19) || (x+y+z == 19 && (min (min x y) z ≤ 2 || max (max x y) z < 9)) ||
  (x+y+z == 20 && ((min (min x y) z == 2) ||
    (min (min x y) z == 6 && max (max x y) z == 8)))

def rows (p : Test) (h t : ℕ) (anchor : Bool) : List Row :=
  (List.range (h+1)).flatMap fun x =>
    (List.range (h+1)).filterMap fun y =>
      let z := t-x-y
      if x+y ≤ t && z ≤ h && (!anchor || (x ≤ y && x ≤ z)) && p x y z
      then some ⟨x,y,z⟩ else none

def lines (p : Test) (a b c : Row) : Bool :=
  p a.x b.x c.x && p a.y b.z c.x && p a.z b.y c.x &&
  p a.x b.z c.y && p a.y b.y c.y && p a.z b.x c.y &&
  p a.x b.y c.z && p a.y b.x c.z && p a.z b.z c.z

def Row.square (a : Row) := a.x^2 + a.y^2 + a.z^2
def Row.cube (a : Row) := a.x^3 + a.y^3 + a.z^3
def mix (a b c : Row) :=
  (a.x*b.x + a.y*b.z + a.z*b.y) * c.x +
  (a.x*b.z + a.y*b.y + a.z*b.x) * c.y +
  (a.x*b.y + a.y*b.x + a.z*b.z) * c.z

/-- The first three fields multiply row cube sums, the next three
penalize row square sums, and the last multiplies the transversal sum. -/
structure Weight where
  ac : ℕ
  bc : ℕ
  cc : ℕ
  ax : ℕ
  bx : ℕ
  cx : ℕ
  k : ℕ

def Weight.charge (w : Weight) (m : ℕ) (a b c : Row) :=
  (9*m-1) * (w.ac*a.cube + w.bc*b.cube + w.cc*c.cube + w.k*mix a b c)

def Weight.rebate (w : Weight) (m : ℕ) (a b c : Row) :=
  (9*m-1) * (w.ax*a.square + w.bx*b.square + w.cx*c.square)

def exp2 (m t : ℕ) := (3*m-1)*t^2 + 6*m*t
def exp3 (m t : ℕ) := (m-1)*t^3 + 6*m*t^2 + 2*m*t
def Weight.credit (w : Weight) (m x y z : ℕ) :=
  w.ax*exp2 m x + w.bx*exp2 m y + w.cx*exp2 m z

def Weight.debit (w : Weight) (m x y z : ℕ) :=
  w.ac*exp3 m x + w.bc*exp3 m y + w.cc*exp3 m z + w.k*((3*m-1)*x*y*z)

/-- Verify a supplied integer separator. Its weighted local expression,
multiplied by the number of directions, must strictly exceed the predicted
sum for each admissible table. Moving negative terms across the inequality
keeps all arithmetic in the naturals. -/
def verify (p : Test) (h m x y z : ℕ) (w : Weight) : Bool :=
  (rows p h x true).all fun a =>
  (rows p h y true).all fun b =>
  (rows p h z false).all fun c =>
    !lines p a b c || decide (w.debit m x y z + w.rebate m a b c <
                           w.credit m x y z + w.charge m a b c)

open V008

abbrev F := ZMod 3
abbrev Pt (n : ℕ) := Fin n → F
abbrev Caps (n : ℕ) := Finset (Pt n)

variable {n : ℕ} {A B C : Caps n}

def dirs (n : ℕ) := (univ : Finset (Pt n)).filter fun r => r ≠ 0

def row (a : F → ℕ) (u : F) : Row := ⟨a u, a (u + 1), a (u + 2)⟩

theorem row_mem {p : Test} {h t : ℕ} {e : Bool} (a : F → ℕ) (u : F)
    (ht : ∑ i, a i = t) (hh : ∀ i, a i ≤ h)
    (hp : p (a u) (a (u + 1)) (a (u + 2))) (he : e → ∀ i, a u ≤ a i) :
    row a u ∈ rows p h t e := by
  have hs : a u + a (u + 1) + a (u + 2) = t := by
    rw [← ht, ← Equiv.sum_comp (Equiv.addLeft u) a, sum_zmod3]
    simp
  refine List.mem_flatMap.mpr ⟨a u,List.mem_range.mpr (Nat.lt_succ_of_le (hh _)),?_⟩
  refine List.mem_filterMap.mpr ⟨a (u+1),List.mem_range.mpr (Nat.lt_succ_of_le (hh _)),?_⟩
  have hz : t-a u-a (u+1) = a (u+2) := by omega
  have hf : (!e || (a u ≤ a (u+1) && a u ≤ a (u+2))) := by
    cases e
    · rfl
    · simp [he rfl]
  simp only [hz,decide_eq_true (show a u + a (u+1) ≤ t by omega),
    decide_eq_true (hh (u+2)),hf,hp]
  rfl

def mixed (a b c : F → ℕ) := ∑ x, ∑ y, a x * b y * c (-(x+y))

theorem row_square (a : F → ℕ) (u : F) :
    (row a u).square = ∑ t, (a t)^2 := by
  rw [← Equiv.sum_comp (Equiv.addLeft u) (fun t => (a t)^2), sum_zmod3]
  simp [Row.square,row]

theorem row_cube (a : F → ℕ) (u : F) :
    (row a u).cube = ∑ t, (a t)^3 := by
  rw [← Equiv.sum_comp (Equiv.addLeft u) (fun t => (a t)^3), sum_zmod3]
  simp [Row.cube,row]

theorem row_mix (a b c : F → ℕ) (u v : F) :
    mix (row a u) (row b v) (row c (-(u+v))) = mixed a b c := by
  unfold mixed
  rw [← Equiv.sum_comp (Equiv.addLeft u) (fun x => ∑ y, a x * b y * c (-(x+y)))]
  have he (x : F) : (∑ y, a x * b y * c (-(x+y))) =
      ∑ y, a x * b (v+y) * c (-(x+(v+y))) :=
    (Equiv.sum_comp (Equiv.addLeft v) (fun y => a x * b y * c (-(x+y)))).symm
  have hs (x y : F) : -(u + x + (v+y)) = -(u+v) + -(x+y) := by abel
  simp only [he,sum_zmod3, Equiv.coe_addLeft,hs,show -(0+0:F)=0 by decide,
    show -(0+1:F)=2 by decide,show -(0+2:F)=1 by decide,show -(1+0:F)=2 by decide,
    show -(1+1:F)=1 by decide,show -(1+2:F)=0 by decide,show -(2+0:F)=1 by decide,
    show -(2+1:F)=0 by decide,show -(2+2:F)=2 by decide]
  simp only [add_zero,mix,row,add_mul]
  ac_rfl

theorem row_lines {p : Test} (a b c : F → ℕ) (u v : F)
    (hl : ∀ i j k, i+j+k=0 → p (a i) (b j) (c k)) :
    lines p (row a u) (row b v) (row c (-(u+v))) := by
  unfold lines row
  simp only [Bool.and_eq_true]
  have h (x y z : F) (e : x+y+z=0) :
      p (a (u+x)) (b (v+y)) (c (-(u+v)+z)) := by
    apply hl
    calc
      _ = x+y+z := by abel
      _ = 0 := e
  have t := h 0 0 0 (by decide)
  simp only [add_zero] at t
  refine ⟨⟨⟨⟨⟨⟨⟨⟨t,?_⟩,?_⟩,?_⟩,h 1 1 1 (by decide)⟩,?_⟩,?_⟩,?_⟩,h 2 2 2 (by decide)⟩
  · simpa only [add_zero] using h 1 2 0 (by decide)
  · simpa only [add_zero] using h 2 1 0 (by decide)
  · simpa only [add_zero] using h 0 2 1 (by decide)
  · simpa only [add_zero] using h 2 0 1 (by decide)
  · simpa only [add_zero] using h 0 1 2 (by decide)
  · simpa only [add_zero] using h 1 0 2 (by decide)

theorem dirs_card (n : ℕ) : #(dirs n) = 3^n-1 := by
  simp [dirs,filter_ne',Pt,F,card_erase_of_mem]

theorem dirs_ne {r : Pt n} (hr : r ∈ dirs n) : r ≠ 0 := (mem_filter.mp hr).2

theorem card_eq (v : Pt (n+2)) (hv : v ≠ 0) :
    ∑ r ∈ dirs (n+2), (if r ⬝ᵥ v = 0 then 1 else 0 : ℕ) = 3*3^n - 1 := by
  have h := card_dot_eq hv 0
  rw [← card_filter]
  rw [dirs,filter_filter]
  rw [show (univ.filter fun r : Pt (n+2) => r ≠ 0 ∧ r ⬝ᵥ v = 0) =
      (univ.filter fun r : Pt (n+2) => r ⬝ᵥ v = 0).erase 0 by ext r; simp,
      card_erase_of_mem (by simp)]
  have he : 3^(n+2) = 3*(3*3^n) := by ring
  rw [he] at h
  exact congrArg (· - 1) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h)

theorem mixed_count (A B C : Caps n) (r : Pt n) :
    mixed (sec A r) (sec B r) (sec C r) =
    ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, (if r ⬝ᵥ (x+y+z) = 0 then 1 else 0 : ℕ) := by
  have hf (D : Caps n) (f : F → ℕ) :
      ∑ i, sec D r i * f i = ∑ x ∈ D, f (r ⬝ᵥ x) := by
    simp only [sec,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm]
    simp
  have h (x : F) : ∑ y, sec A r x * sec B r y * sec C r (-(x+y)) =
      sec A r x * ∑ y ∈ B, sec C r (-(x+r ⬝ᵥ y)) := by
    simp only [mul_assoc, ← mul_sum]
    rw [hf B (fun t => sec C r (-(x+t)))]
  have hg (x y z : F) : (z = -(x+y)) ↔ x+y+z=0 := by
    revert x y z
    decide
  refine Eq.trans (sum_congr rfl (fun x _ => h x)) ?_
  refine Eq.trans (hf A (fun x => ∑ y ∈ B, sec C r (-(x+r ⬝ᵥ y)))) ?_
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [sec,card_filter,dotProduct_add,hg]

/-- Each ordered choice contributes once for each nonzero direction
orthogonal to its sum. Compatibility rules out a zero vector. -/
theorem mixed_sum {A B C : Caps (n+2)}
    (hm : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, x+y+z ≠ 0) :
    ∑ r ∈ dirs (n+2), mixed (sec A r) (sec B r) (sec C r) =
      (3*3^n-1)*#A*#B*#C := by
  simp only [mixed_count]
  rw [sum_comm]
  have h (x : Pt (n+2)) (hx : x ∈ A) :
      ∑ r ∈ dirs (n+2), ∑ y ∈ B, ∑ z ∈ C,
        (if r ⬝ᵥ (x+y+z) = 0 then 1 else 0 : ℕ) = #B * (#C * (3*3^n-1)) := by
    rw [sum_comm]
    rw [← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro y hy
    rw [sum_comm,← smul_eq_mul,← sum_const]
    exact sum_congr rfl (fun z hz => card_eq _ (hm x hx y hy z hz))
  rw [sum_congr rfl h,sum_const,smul_eq_mul]
  ring

theorem cost2 (A : Caps (n+2)) : ∑ r ∈ dirs (n+2), c2 A r = exp2 (3^n) #A := by
  have hm := moment2 A
  have hl : #A^2 ≤ 3 * 3^n * #A^2 := Nat.le_mul_of_pos_left _ (by positivity)
  apply Nat.add_right_cancel (m := #A^2)
  unfold dirs exp2
  rw [hm, Nat.sub_mul,one_mul,add_right_comm (_ - _),Nat.sub_add_cancel hl]

theorem cost3 {A : Caps (n+2)} (hA : ThreeAPFree (A : Set (Pt (n+2)))) :
    ∑ r ∈ dirs (n+2), c3 A r = exp3 (3^n) #A := by
  have hm := moment3 hA
  have hl : #A^3 ≤ 3^n * #A^3 := Nat.le_mul_of_pos_left _ (by positivity)
  apply Nat.add_right_cancel (m := #A^3)
  unfold dirs exp3
  rw [hm, Nat.sub_mul,one_mul,add_right_comm (_ + _),add_right_comm (_ - _),Nat.sub_add_cancel hl]

def Accepts (p : Test) (a : F → ℕ) := ∀ u, p (a u) (a (u+1)) (a (u+2)) = true

theorem local_bound {p : Test} {h m x y z : ℕ} {w : Weight}
    (hv : verify p h m x y z w) {a b c : F → ℕ}
    (ha : ∑ i, a i = x) (hb : ∑ i, b i = y) (hc : ∑ i, c i = z)
    (pa : Accepts p a) (pb : Accepts p b) (pc : Accepts p c)
    (ua : ∀ i, a i ≤ h) (ub : ∀ i, b i ≤ h) (uc : ∀ i, c i ≤ h)
    (hl : ∀ i j k, i+j+k=0 → p (a i) (b j) (c k)) :
    w.debit m x y z + (9*m-1) *
      (w.ax * ∑ t, (a t)^2 + w.bx * ∑ t, (b t)^2 + w.cx * ∑ t, (c t)^2) <
    w.credit m x y z + (9*m-1) * (w.ac * ∑ t, (a t)^3 + w.bc * ∑ t, (b t)^3 +
      w.cc * ∑ t, (c t)^3 + w.k * mixed a b c) := by
  obtain ⟨u,_,hu⟩ := Finset.exists_min_image univ a univ_nonempty
  obtain ⟨v,_,hv'⟩ := Finset.exists_min_image univ b univ_nonempty
  have ha' := row_mem (e := true) a u ha ua (pa u) (fun _ i => hu i (mem_univ i))
  have hb' := row_mem (e := true) b v hb ub (pb v) (fun _ i => hv' i (mem_univ i))
  have hc' := row_mem (e := false) c (-(u+v)) hc uc (pc _) (by simp)
  have he := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hv _ ha') _ hb') _ hc'
  simpa only [row_lines a b c u v hl, Bool.not_true, Bool.false_or,
    decide_eq_true_eq,Weight.charge,Weight.rebate,row_cube,row_square,row_mix] using he

structure Safe (A B C : Caps n) : Prop where
  left : ThreeAPFree (A : Set (Pt n))
  mid : ThreeAPFree (B : Set (Pt n))
  right : ThreeAPFree (C : Set (Pt n))
  sep : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, x+y+z ≠ 0

def Bound (n : ℕ) (p : Test) : Prop :=
  ∀ A B C : Caps n, Safe A B C → p #A #B #C

theorem impossible {p : Test} {h : ℕ} {w : Weight}
    {A B C : Caps (n+2)} (hs : Safe A B C)
    (hv : verify p h (3^n) #A #B #C w)
    (hl : ∀ (r : Pt (n+2)), r ≠ 0 →
      Accepts p (sec A r) ∧ Accepts p (sec B r) ∧ Accepts p (sec C r) ∧
      (∀ i, sec A r i ≤ h) ∧ (∀ i, sec B r i ≤ h) ∧ (∀ i, sec C r i ≤ h) ∧
      ∀ i j k, i+j+k=0 → p (sec A r i) (sec B r j) (sec C r k)) :
    False := by
  have hd : #(dirs (n+2)) = 9*3^n-1 := by rw [dirs_card, pow_add, mul_comm]; rfl
  have he : (dirs (n+2)).Nonempty := by
    rw [← card_pos,hd]
    have : 0 < 3^n := by positivity
    omega
  have hi (r : Pt (n+2)) (hr : r ∈ dirs (n+2)) :
      w.debit (3^n) #A #B #C + (9*3^n-1) * (w.ax*c2 A r + w.bx*c2 B r + w.cx*c2 C r) <
      w.credit (3^n) #A #B #C + (9*3^n-1) *
        (w.ac*c3 A r + w.bc*c3 B r + w.cc*c3 C r + w.k*mixed (sec A r) (sec B r) (sec C r)) := by
    obtain ⟨pa,pb,pc,ua,ub,uc,h⟩ := hl r (dirs_ne hr)
    exact local_bound hv (sum_sec A r) (sum_sec B r) (sum_sec C r) pa pb pc ua ub uc h
  have hx := Finset.sum_lt_sum_of_nonempty he hi
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum,hd,
    cost2, cost3 hs.left, cost3 hs.mid, cost3 hs.right,mixed_sum hs.sep] at hx
  exact (not_lt_of_ge (le_of_eq (add_comm _ _))) hx

/-! ### Sections and transverse sections -/

theorem eq_ap (x y z : Pt n) : x+y+z=0 ↔ x+z=y+y := by
  have he : y+y= -y := by
    apply neg_injective
    rw [neg_neg]
    funext i
    exact neg_add_self' (y i)
  rw [he,eq_neg_iff_add_eq_zero, add_right_comm]

def cut (A : Caps (n+1)) (r : Pt (n+1)) (i : Fin (n+1)) (t : F) : Caps n :=
  (A.filter fun x => r ⬝ᵥ x = t).image fun x j => x (i.succAbove j)

theorem cut_card (A : Caps (n+1)) {r : Pt (n+1)} {i : Fin (n+1)} (hi : r i ≠ 0) (t : F) :
    #(cut A r i t) = sec A r t := by
  apply card_image_of_injOn
  intro x hx y hy hxy
  rw [mem_coe,mem_filter] at hx hy
  exact drop_inj hi (hx.2.trans hy.2.symm) (fun j => congrFun hxy j)

theorem cut_cap {A : Caps (n+1)} (hA : ThreeAPFree (A : Set (Pt (n+1))))
    {r : Pt (n+1)} {i : Fin (n+1)} (hi : r i ≠ 0) (t : F) :
    ThreeAPFree (cut A r i t : Set (Pt n)) := by
  intro x hx y hy z hz h
  simp only [mem_coe,cut,mem_image,mem_filter] at hx hy hz
  obtain ⟨a,⟨ha,ea⟩,rfl⟩ := hx
  obtain ⟨b,⟨hb,eb⟩,rfl⟩ := hy
  obtain ⟨c,⟨hc,ec⟩,rfl⟩ := hz
  have he : a+c = b+b := by
    apply drop_inj hi
    · rw [dotProduct_add,dotProduct_add,ea,eb,ec]
    · exact fun j => congrFun h j
  rw [hA ha hb hc he]

theorem cut_safe {A B C : Caps (n+1)}
    (hA : ThreeAPFree (A : Set (Pt (n+1)))) (hB : ThreeAPFree (B : Set (Pt (n+1))))
    (hC : ThreeAPFree (C : Set (Pt (n+1))))
    {r : Pt (n+1)} {i : Fin (n+1)} (hi : r i ≠ 0) {a b c : F} (habc : a+b+c=0)
    (hs : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, r ⬝ᵥ x = a → r ⬝ᵥ y = b → x+y+z ≠ 0) :
    Safe (cut A r i a) (cut B r i b) (cut C r i c) := by
  refine ⟨cut_cap hA hi _,cut_cap hB hi _,cut_cap hC hi _,?_⟩
  intro x hx y hy z hz he
  simp only [cut,mem_image,mem_filter] at hx hy hz
  obtain ⟨x,⟨hx,ex⟩,rfl⟩ := hx
  obtain ⟨y,⟨hy,ey⟩,rfl⟩ := hy
  obtain ⟨z,⟨hz,ez⟩,rfl⟩ := hz
  apply hs x hx y hy z hz ex ey
  apply drop_inj hi
  · rw [dotProduct_add,dotProduct_add,ex,ey,ez,habc,dotProduct_zero]
  · exact fun j => congrFun he j

theorem transverse {p : Test} (hb : Bound n p) {A B C : Caps (n+1)} (hs : Safe A B C)
    {r : Pt (n+1)} (hr : r ≠ 0) (a b c : F) (e : a+b+c = 0) :
    p (sec A r a) (sec B r b) (sec C r c) := by
  obtain ⟨i,hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra h; push Not at h; exact hr (funext h)
  have he := cut_safe hs.left hs.mid hs.right hi e
    (fun x hx y hy z hz _ _ => hs.sep x hx y hy z hz)
  simpa only [cut_card _ hi] using hb _ _ _ he

theorem parallel {p : Test} (hb : Bound n p) {A : Caps (n+1)}
    (hA : ThreeAPFree (A : Set (Pt (n+1)))) {r : Pt (n+1)} (hr : r ≠ 0) :
    Accepts p (sec A r) := by
  obtain ⟨i,hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra h; push Not at h; exact hr (funext h)
  intro u
  have hh : ∀ u : F, u+(u+1)+(u+2)=0 ∧ u ≠ u+1 := by decide
  have he := cut_safe hA hA hA hi (hh u).1 (by
    intro x hx y hy z hz ex ey h
    apply (hh u).2
    rw [hA hx hy hz ((eq_ap x y z).mp h)] at ex
    exact ex.symm.trans ey)
  simpa only [cut_card _ hi] using hb _ _ _ he

theorem exclude {p : Test} {h : ℕ} {w : Weight}
    (hp : Bound (n+1) p) (hu : SqueezeBench.CapSet.f (n+1) ≤ h)
    {A B C : Caps (n+2)} (hs : Safe A B C)
    (hv : verify p h (3^n) #A #B #C w) : False := by
  apply impossible hs hv
  intro r hr
  exact ⟨parallel hp hs.left hr,parallel hp hs.mid hr,parallel hp hs.right hr,
    fun i => (sec_le (by omega) hs.left hr i).trans hu,
    fun i => (sec_le (by omega) hs.mid hr i).trans hu,
    fun i => (sec_le (by omega) hs.right hr i).trans hu,transverse hp hs hr⟩

/-! ### Stacking three compatible sections -/

def layer (A B C : Caps n) (i : F) : Caps n :=
  if i = 0 then A else if i = 1 then B else C

def insertX (i : F) (x : Pt n) : Pt (n+1) := Fin.cons i x

def stack (A B C : Caps n) : Caps (n+1) :=
  univ.biUnion fun i => (layer A B C i).image (insertX i)

theorem mem_stack {x : Pt (n+1)} :
    x ∈ stack A B C ↔ ∃ i, ∃ y ∈ layer A B C i, insertX i y = x := by
  simp [stack]

theorem stack_sec (A B C : Caps n) (t : F) :
    sec (stack A B C) (Pi.single 0 1) t = #(layer A B C t) := by
  have he (i : F) (x : Pt n) : (Pi.single 0 1 : Pt (n+1)) ⬝ᵥ insertX i x = i := by
    simp [single_dotProduct,insertX]
  have hg : (stack A B C).filter (fun x => (Pi.single 0 1 : Pt (n+1)) ⬝ᵥ x = t) =
      (layer A B C t).image (insertX t) := by
    ext x
    rw [mem_filter,mem_stack,mem_image]
    constructor
    · rintro ⟨⟨i,y,hy,rfl⟩,hi⟩
      rw [he] at hi
      subst i
      exact ⟨y,hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨t,y,hy,rfl⟩,he _ _⟩
  unfold sec
  rw [hg]
  apply card_image_of_injective
  intro x y heq
  funext j
  simpa only [insertX,Fin.cons_succ] using congrFun heq j.succ

theorem Safe.layerCap (hs : Safe A B C) (t : F) :
    ThreeAPFree (layer A B C t : Set (Pt n)) := by
  unfold layer
  split_ifs
  · exact hs.left
  · exact hs.mid
  · exact hs.right

theorem Safe.stackCap (hs : Safe A B C) :
    ThreeAPFree (stack A B C : Set (Pt (n+1))) := by
  intro x hx y hy z hz h
  rw [mem_coe,mem_stack] at hx hy hz
  obtain ⟨i,x,hx,rfl⟩ := hx
  obtain ⟨j,y,hy,rfl⟩ := hy
  obtain ⟨k,z,hz,rfl⟩ := hz
  have hg := (eq_ap _ _ _).mpr h
  have e : i+j+k=0 := by simpa [insertX] using congrFun hg 0
  have g : x+y+z=0 := by
    funext l
    simpa [insertX] using congrFun hg l.succ
  have cases3 : ∀ i j k : F, i+j+k=0 →
      (i=j ∧ j=k) ∨ (i=0 ∧ j=1 ∧ k=2) ∨ (i=0 ∧ j=2 ∧ k=1) ∨
      (i=1 ∧ j=0 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=0) ∨
      (i=2 ∧ j=0 ∧ k=1) ∨ (i=2 ∧ j=1 ∧ k=0) := by
    intro i j k h
    have hc : k = -(i+j) := eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans h)
    subst k
    clear h
    revert i j
    decide
  rcases cases3 i j k e with h|h|h|h|h|h|h
  · obtain ⟨rfl,rfl⟩ := h
    rw [hs.layerCap _ hx hy hz ((eq_ap _ _ _).mp g)]
  all_goals
    obtain ⟨rfl,rfl,rfl⟩ := h
    exfalso
  · exact hs.sep x hx y hy z hz g
  · exact hs.sep x hx z hz y hy ((add_right_comm _ _ _).trans g)
  · exact hs.sep y hy x hx z hz (by rwa [add_comm y x])
  · exact hs.sep z hz x hx y hy (by rwa [add_assoc,add_comm])
  · exact hs.sep y hy z hz x hx (by rwa [add_comm,← add_assoc])
  · exact hs.sep z hz y hy x hx (by rwa [add_comm,add_comm z y,← add_assoc])

theorem Safe.size (hs : Safe A B C) (hn : 1 ≤ n+1 := by omega) :
    #A + #B + #C ≤ SqueezeBench.CapSet.f (n+1) := by
  have he := sum_sec (stack A B C) (Pi.single 0 1)
  rw [sum_zmod3,stack_sec,stack_sec,stack_sec] at he
  have hb := SqueezeBench.CapSet.le_f_of_threeAPFree hn hs.stackCap
  rw [← he] at hb
  exact hb

theorem Safe.desc (hs : Safe A B C) :
    ∃ X Y Z : Caps n, Safe X Y Z ∧ #X = max (max #A #B) #C ∧ #Y ≤ #X ∧
      #Z ≤ #Y ∧ #Z = min (min #A #B) #C ∧ #X+#Y+#Z = #A+#B+#C ∧
      #X^2+#Y^2+#Z^2 = #A^2+#B^2+#C^2 ∧ #X^3+#Y^3+#Z^3 = #A^3+#B^3+#C^3 := by
  have s1 {A B C : Caps n} (s : Safe A B C) : Safe B A C := by
    refine ⟨s.mid,s.left,s.right,?_⟩
    intro x hx y hy z hz he
    exact s.sep y hy x hx z hz (by rwa [add_comm y x])
  have s2 {A B C : Caps n} (s : Safe A B C) : Safe A C B := by
    refine ⟨s.left,s.right,s.mid,?_⟩
    intro x hx y hy z hz he
    exact s.sep x hx z hz y hy ((add_right_comm _ _ _).trans he)
  rcases le_total #A #B with h|h
  · rcases le_total #B #C with t|t
    · exact ⟨C,B,A,s1 (s2 (s1 hs)), by omega⟩
    · rcases le_total #A #C with u|u
      · exact ⟨B,C,A,s2 (s1 hs),by omega⟩
      · exact ⟨B,A,C,s1 hs,by omega⟩
  · rcases le_total #A #C with t|t
    · exact ⟨C,A,B,s1 (s2 hs),by omega⟩
    · rcases le_total #B #C with u|u
      · exact ⟨A,C,B,s2 hs,by omega⟩
      · exact ⟨A,B,C,hs,by omega⟩

theorem sections {A : Caps (n+1)} (hA : ThreeAPFree (A : Set (Pt (n+1))))
    {r : Pt (n+1)} (hr : r ≠ 0) :
    ∃ X Y Z : Caps n, Safe X Y Z ∧ #X = max (max (sec A r 0) (sec A r 1)) (sec A r 2) ∧
      #Y ≤ #X ∧ #Z ≤ #Y ∧ #Z = min (min (sec A r 0) (sec A r 1)) (sec A r 2) ∧
      #X+#Y+#Z = #A ∧ #X^2+#Y^2+#Z^2 = c2 A r ∧ #X^3+#Y^3+#Z^3 = c3 A r := by
  obtain ⟨i,hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra h; push Not at h; exact hr (funext h)
  have he := cut_safe hA hA hA hi (show (0:F)+1+2=0 by decide) (by
    intro x hx y hy z hz ex ey h
    rw [hA hx hy hz ((eq_ap x y z).mp h)] at ex
    exact zero_ne_one (ex.symm.trans ey))
  have hh := he.desc
  simp only [cut_card _ hi, ← sum_zmod3 (sec A r), sum_sec] at hh
  simpa only [c2,c3,sum_zmod3] using hh

/-! ### The eight integer certificates -/

theorem check_937 : verify small 4 3 9 7 3 ⟨0,1,0,0,6,0,1⟩ := by decide +kernel
theorem check_983 : verify small 4 3 9 8 3 ⟨0,1,0,0,6,0,1⟩ := by decide +kernel
theorem check_946 : verify small 4 3 9 6 4 ⟨0,5,1,0,24,0,5⟩ := by decide +kernel
theorem check_955 : verify small 4 3 9 5 5 ⟨0,2,2,0,9,9,2⟩ := by decide +kernel
theorem check_20_20 : verify large 9 9 20 20 6 ⟨0,0,0,0,0,0,1⟩ := by decide +kernel
theorem check_20_19 : verify large 9 9 20 19 7 ⟨0,0,1,0,0,0,3⟩ := by decide +kernel
theorem check_20_18 : verify large 9 9 20 18 8 ⟨1,1,2,0,0,0,15⟩ := by decide +kernel
theorem check_19_19 : verify large 9 9 19 19 8 ⟨9,9,1,151,151,0,6⟩ := by decide +kernel

/-! ### Exact restrictions at nine and twenty points -/

theorem f2 : SqueezeBench.CapSet.f 2 ≤ 4 := V006.valid _
theorem f3 : SqueezeBench.CapSet.f 3 ≤ 9 := V006.valid _
theorem f4 : SqueezeBench.CapSet.f 4 ≤ 20 := V008.hyperBound_valid _

theorem nine_direct {A : Caps 3} (ha : #A=9) {r : Pt 3}
    (hu : ∀ t, sec A r t ≤ 4) :
    8 * c2 A r ≤ c3 A r + 135 ∧
    (8 * c2 A r = c3 A r + 135 → small (sec A r 0) (sec A r 1) (sec A r 2)) := by
  have hf : ∀ x y z : Fin 5, (x:ℕ)+y+z = 9 →
      let u := 8 * ((x:ℕ)^2+(y:ℕ)^2+(z:ℕ)^2)
      let v := (x:ℕ)^3+(y:ℕ)^3+(z:ℕ)^3+135
      u ≤ v ∧ (u=v → small x y z) := by decide +kernel
  have h := sum_sec A r
  rw [sum_zmod3,ha] at h
  simp only [c2,c3,sum_zmod3]
  exact hf ⟨_,Nat.lt_succ_of_le (hu 0)⟩ ⟨_,Nat.lt_succ_of_le (hu 1)⟩
    ⟨_,Nat.lt_succ_of_le (hu 2)⟩ h

theorem nine {A : Caps 3} (hA : ThreeAPFree (A : Set (Pt 3))) (ha : #A=9)
    {r : Pt 3} (hr : r ≠ 0) : small (sec A r 0) (sec A r 1) (sec A r 2) := by
  have h (s : Pt 3) (hs : s ∈ dirs 3) :=
    nine_direct ha (r := s) (fun t => (sec_le (by decide) hA (dirs_ne hs) t).trans f2)
  have he := h r (mem_filter.mpr ⟨mem_univ _,hr⟩)
  apply he.2
  by_contra hn
  have hh := sum_lt_sum (fun s hs => (h s hs).1)
    ⟨r, mem_filter.mpr ⟨mem_univ _,hr⟩, lt_of_le_of_ne he.1 hn⟩
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,dirs_card,cost2 (n := 1),
    cost3 (n := 1) hA,ha] at hh
  exact absurd hh (by decide)

theorem small_bound : Bound 2 small := by
  intro A B C hs
  have h := (hs.size).trans f3
  rcases h.lt_or_eq with h|h
  · simp [small,h]
  · have he := sum_sec (stack A B C) (Pi.single 0 1)
    rw [sum_zmod3,stack_sec,stack_sec,stack_sec] at he
    have hu : (Pi.single 0 1 : Pt 3) ≠ 0 := by
      intro ht
      have hh := congrFun ht 0
      simp at hh
    have hh := nine hs.stackCap (he.symm.trans h) hu
    rw [stack_sec,stack_sec,stack_sec] at hh
    exact hh

/-- The centroid of a set of size 20, as 20 equals −1 in this field. -/
def cen (A : Caps n) : Pt n := -(∑ x ∈ A, x)

theorem cen_dot (A : Caps n) (r : Pt n) :
    r ⬝ᵥ cen A = - ((sec A r 1 : F) + (sec A r 2 : F)*2) := by
  have h : ∑ t : F, (sec A r t : F) * t = ∑ x ∈ A, r ⬝ᵥ x := by
    simp only [sec,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm]
    simp
  rw [sum_zmod3,mul_zero,zero_add,mul_one] at h
  rw [cen,dotProduct_neg,dotProduct_sum,← h]

theorem cen_many (A : Caps 4) :
    #A * 26 ≤ ∑ r ∈ dirs 4, sec A r (r ⬝ᵥ cen A) := by
  simp only [sec,card_filter]
  rw [sum_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  rw [← card_filter,dirs,filter_filter]
  apply Nat.le_of_succ_le_succ
  rw [Nat.succ_eq_add_one,Nat.succ_eq_add_one,card_pair (m := 2)]
  exact Nat.le_add_right _ _

def picked (x y z : ℕ) :=
  let d := -((y:F)+(z:F)*2)
  if d=0 then x else if d=1 then y else z

/-- The row through the centroid is determined by the three counts.
After excluding (9,8,3), it supplies the additional linear term in this
inequality. Equality forces one of the two allowed types. -/
theorem twenty_direct {A : Caps 4} (ha : #A=20) {r : Pt 4}
    (hu : ∀ t, sec A r t ≤ 9)
    (hx : min (min (sec A r 0) (sec A r 1)) (sec A r 2) ≠ 3) :
    104 * sec A r (r ⬝ᵥ cen A) + 595 * c2 A r ≤ 50600 + 33 * c3 A r ∧
    (104 * sec A r (r ⬝ᵥ cen A) + 595 * c2 A r = 50600 + 33 * c3 A r →
      large (sec A r 0) (sec A r 1) (sec A r 2)) := by
  have hf : ∀ x y z : Fin 10, (x:ℕ)+y+z = 20 → min (min (x:ℕ) y) z ≠ 3 →
      let u := 104 * picked x y z + 595 * ((x:ℕ)^2+(y:ℕ)^2+(z:ℕ)^2)
      let v := 50600 + 33 * ((x:ℕ)^3+(y:ℕ)^3+(z:ℕ)^3)
      u ≤ v ∧ (u=v → large x y z) := by decide +kernel
  have h := sum_sec A r
  rw [sum_zmod3,ha] at h
  have he : sec A r (r ⬝ᵥ cen A) = picked (sec A r 0) (sec A r 1) (sec A r 2) := by
    unfold picked
    rw [← cen_dot]
    rcases zmod3_cases (r ⬝ᵥ cen A) with ht|ht|ht <;> simp [ht,show (2:F) ≠ 0 by decide,show (2:F) ≠ 1 by decide]
  simp only [he,c2,c3,sum_zmod3]
  exact hf ⟨_,Nat.lt_succ_of_le (hu 0)⟩ ⟨_,Nat.lt_succ_of_le (hu 1)⟩
    ⟨_,Nat.lt_succ_of_le (hu 2)⟩ h hx

theorem twenty {A : Caps 4} (hA : ThreeAPFree (A : Set (Pt 4))) (ha : #A=20)
    {r : Pt 4} (hr : r ≠ 0) : large (sec A r 0) (sec A r 1) (sec A r 2) := by
  have hx (s : Pt 4) (hs : s ∈ dirs 4) :
      min (min (sec A s 0) (sec A s 1)) (sec A s 2) ≠ 3 := by
    intro he
    obtain ⟨X,Y,Z,hxyz,_,hy,hz,hmin,ht,_,_⟩ := sections hA (dirs_ne hs)
    have hu := V006.cap_three_nine hxyz.left
    rw [he] at hmin
    have hg : #X=9 ∧ #Y=8 := by omega
    exact exclude (n := 1) small_bound f2 hxyz
      (w := ⟨0,1,0,0,6,0,1⟩) (by rw [hg.1,hg.2,hmin]; exact check_983)
  have h (s : Pt 4) (hs : s ∈ dirs 4) :=
    twenty_direct ha (r := s) (fun t => (sec_le (by decide) hA (dirs_ne hs) t).trans f3) (hx s hs)
  have he := h r (mem_filter.mpr ⟨mem_univ _,hr⟩)
  apply he.2
  by_contra hn
  have hh := sum_lt_sum (fun s hs => (h s hs).1)
    ⟨r, mem_filter.mpr ⟨mem_univ _,hr⟩, lt_of_le_of_ne he.1 hn⟩
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,dirs_card,cost2 (n := 2),
    cost3 (n := 2) hA,ha] at hh
  have hm := cen_many A
  rw [ha] at hm
  norm_num [exp2,exp3] at hh
  omega

theorem large_bound : Bound 3 large := by
  intro A B C hs
  have h := (hs.size).trans f4
  rcases h.lt_or_eq with h|h
  · by_cases hf : #A+#B+#C < 19
    · simp [large,hf]
    · have h19 : #A+#B+#C = 19 := by omega
      obtain ⟨X,Y,Z,hxyz,hmax,hy,hz,hmin,hsum,_,_⟩ := hs.desc
      have hx := V006.cap_three_nine hxyz.left
      have ht : #Z ≤ 2 ∨ #X < 9 := by
        rw [h19] at hsum
        clear hmax hmin
        by_contra ht
        push Not at ht
        have hg : #X = 9 := by omega
        have hu : (#Y=7 ∧ #Z=3) ∨ (#Y=6 ∧ #Z=4) ∨ (#Y=5 ∧ #Z=5) := by omega
        rcases hu with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
        · exact exclude (n := 1) small_bound f2 hxyz
            (w := ⟨0,1,0,0,6,0,1⟩) (by rw [hg,h1,h2]; exact check_937)
        · exact exclude (n := 1) small_bound f2 hxyz
            (w := ⟨0,5,1,0,24,0,5⟩) (by rw [hg,h1,h2]; exact check_946)
        · exact exclude (n := 1) small_bound f2 hxyz
            (w := ⟨0,2,2,0,9,9,2⟩) (by rw [hg,h1,h2]; exact check_955)
      rw [hmax,hmin] at ht
      simpa [large,h19] using ht
  · have he := sum_sec (stack A B C) (Pi.single 0 1)
    rw [sum_zmod3,stack_sec,stack_sec,stack_sec] at he
    have hu : (Pi.single 0 1 : Pt 4) ≠ 0 := by
      intro ht
      have hh := congrFun ht 0
      simp at hh
    have hh := twenty hs.stackCap (he.symm.trans h) hu
    rw [stack_sec,stack_sec,stack_sec] at hh
    exact hh

/-- The final moment inequality once all three section sizes exceed 8. -/
theorem ordered46 {a b c : ℕ} (ht : a+b+c=46) (ha : a ≤ 20)
    (hb : b ≤ a) (hc : c ≤ b) (h : 8 < c) :
    257 * (a^2+b^2+c^2) ≤ 6 * (a^3+b^3+c^3)+116380 := by
  have hf : ∀ x y : Fin 21, let z := 46-x.val-y.val
    y.val ≤ x.val → z ≤ y.val → 8 < z →
    257 * (x.val^2+y.val^2+z^2) ≤ 6 * (x.val^3+y.val^3+z^3)+116380 := by decide +kernel
  rw [show c=46-a-b by omega]
  exact hf ⟨a,by omega⟩ ⟨b,by omega⟩ hb (show 46-a-b ≤ b by omega) (by change 8 < 46-a-b; omega)

theorem sparse {X Y Z : Caps 4} (hs : Safe X Y Z) (ht : #X+#Y+#Z=46)
    (hy : #Y ≤ #X) (hz : #Z ≤ #Y) : 8 < #Z := by
  have hu := V008.cap_four hs.left
  by_contra hn
  have he : (#X=20 ∧ #Y=20 ∧ #Z=6) ∨ (#X=20 ∧ #Y=19 ∧ #Z=7) ∨
      (#X=20 ∧ #Y=18 ∧ #Z=8) ∨ (#X=19 ∧ #Y=19 ∧ #Z=8) := by omega
  rcases he with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
  · exact exclude (n := 2) large_bound f3 hs (w := ⟨0,0,0,0,0,0,1⟩)
      (by rw [ha,hb,hc]; exact check_20_20)
  · exact exclude (n := 2) large_bound f3 hs (w := ⟨0,0,1,0,0,0,3⟩)
      (by rw [ha,hb,hc]; exact check_20_19)
  · exact exclude (n := 2) large_bound f3 hs (w := ⟨1,1,2,0,0,0,15⟩)
      (by rw [ha,hb,hc]; exact check_20_18)
  · exact exclude (n := 2) large_bound f3 hs (w := ⟨9,9,1,151,151,0,6⟩)
      (by rw [ha,hb,hc]; exact check_19_19)

theorem five_dir {A : Caps 5} (hA : ThreeAPFree (A : Set (Pt 5))) (ha : #A=46)
    {r : Pt 5} (hr : r ≠ 0) : 257*c2 A r ≤ 6*c3 A r+116380 := by
  obtain ⟨X,Y,Z,hs,_,hy,hz,_,ht,h2,h3⟩ := sections hA hr
  rw [ha] at ht
  rw [← h2,← h3]
  exact ordered46 ht (V008.cap_four hs.left) hy hz (sparse hs ht hy hz)

/-- Sixteen through twenty points in the largest section cannot average
the moments of a cap of size 46. -/
theorem cap_five : SqueezeBench.CapSet.f 5 ≤ 45 := by
  apply Nat.le_of_lt_succ
  refine SqueezeBench.CapSet.f_lt_of_forall_not (by decide) ?_
  intro A hA hfree
  rw [mem_powersetCard_univ] at hA
  have hi := sum_le_sum (s := dirs 5) (fun _ hr => five_dir hfree hA (dirs_ne hr))
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,dirs_card,cost2 (n := 3),
    cost3 (n := 3) hfree,hA] at hi
  exact absurd hi (by decide)

end Plane

theorem chain_valid : ∀ k, SqueezeBench.CapSet.f (k+5) ≤ nextChain k := by
  intro k
  induction k with
  | zero => exact Plane.cap_five
  | succ k ih => exact V008.step_valid (m := k+5) (by omega) ih

theorem early_valid : SqueezeBench.UpperBoundHolds SqueezeBench.CapSet.f early := by
  intro n
  rcases lt_or_ge n 5 with h|h
  · simpa only [early,if_neg (not_le_of_gt h)] using V008.valid n
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+5 := ⟨n-5,by omega⟩
    simpa only [early,if_pos (show 5 ≤ k+5 by omega), Nat.add_sub_cancel] using chain_valid k

/-! ### The convolution estimate in general dimension -/

abbrev Point (n : ℕ) := Fin n → ZMod 3
abbrev Form (n : ℕ) := Point n → ZMod 3

variable {n d : ℕ}

/-! ### Degree drop under convolution -/

/-- A reduced monomial product of total degree below 2n sums to zero.
There is a coordinate with exponent zero or one. -/
theorem sum_mono {a b : Fin n → Fin 3} (h : deg a + deg b < 2*n) :
    ∑ x : Point n, mono a x * mono b x = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, (a i : ℕ) + (b i : ℕ) < 2 := by
    by_contra hn
    push Not at hn
    have hl := sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ => hn j)
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, sum_add_distrib] at hl
    unfold deg at h
    omega
  let F := fun (i : Fin n) (x : ZMod 3) => x ^ (a i : ℕ) * x ^ (b i : ℕ)
  have he : ∑ x : Point n, mono a x * mono b x = ∏ j, ∑ x : ZMod 3, F j x := by
    rw [prod_univ_sum (fun _ => univ) F, Fintype.piFinset_univ]
    simp only [mono,F,prod_mul_distrib]
  rw [he]
  apply prod_eq_zero (mem_univ i)
  have hh : ∀ a b : Fin 3, (a : ℕ) + b < 2 →
      ∑ t : ZMod 3, t ^ (a : ℕ) * t ^ (b : ℕ) = 0 := by decide
  exact hh _ _ hi

theorem low_moment {P : Form n} (hp : P ∈ polySpace n d) {b : Fin n → Fin 3}
    (hb : d + deg b < 2*n) : ∑ x : Point n, P x * mono b x = 0 := by
  unfold polySpace at hp
  induction hp using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨a,rfl⟩ := hP
    have ha := (mem_filter.mp a.2).2
    exact sum_mono (a := a.1) (b := b) (by omega)
  | zero => simp
  | add P Q _ _ hP hQ => simp only [Pi.add_apply,add_mul,sum_add_distrib,hP,hQ,add_zero]
  | smul c P _ hP => simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,hP,mul_zero]

def conv (P Q : Form n) : Form n := fun z => ∑ x : Point n, P x * Q (-(x+z))

theorem conv_mono (P : Form n) (a : Fin n → Fin 3) : conv P (mono a) =
    ∑ k : Fin n → Fin 3, (coef a k * ∑ x : Point n, P x * mono k x) • mono (esub a k) := by
  funext z
  simp only [conv, mono_neg_add, mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun x _ => by ring

theorem conv_mem {P Q : Form n} (hp : P ∈ polySpace n d) (hq : Q ∈ polySpace n d) :
    conv P Q ∈ polySpace n (2*d-2*n) := by
  unfold polySpace at hq
  induction hq using Submodule.span_induction with
  | mem Q hQ =>
    obtain ⟨a,rfl⟩ := hQ
    have ha := (mem_filter.mp a.2).2
    rw [Function.comp_apply,conv_mono]
    apply Submodule.sum_mem
    intro k _
    by_cases hk : ∀ i, (k i : ℕ) ≤ a.1 i
    · by_cases hlow : d + deg k < 2*n
      · rw [low_moment hp hlow, mul_zero, zero_smul]
        exact Submodule.zero_mem _
      · have ht := deg_add_esub hk
        have hmem : esub a.1 k ∈ expo n (2*d-2*n) :=
          mem_filter.mpr ⟨mem_univ _, by omega⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          (Set.mem_range.mpr ⟨⟨esub a.1 k,hmem⟩,rfl⟩))
    · rw [coef_eq_zero hk, zero_mul, zero_smul]
      exact Submodule.zero_mem _
  | zero =>
    rw [show conv P 0 = 0 by ext z; simp [conv]]
    exact Submodule.zero_mem _
  | add Q R _ _ hQ hR =>
    rw [show conv P (Q + R) = conv P Q + conv P R by
      ext z; simp only [conv, Pi.add_apply, mul_add, sum_add_distrib]]
    exact Submodule.add_mem _ hQ hR
  | smul c Q _ hQ =>
    rw [show conv P (c • Q) = c • conv P Q by
      ext z; simp only [conv, Pi.smul_apply, smul_eq_mul, mul_left_comm (P _), mul_sum]]
    exact Submodule.smul_mem _ _ hQ

/-! ### A determining set of evaluations -/

/-- A subspace of functions is determined on A by at most its dimension
many evaluations in A. -/
theorem determine (A : Finset (Point n)) (E : Submodule (ZMod 3) (Form n)) :
    ∃ B ⊆ A, #B ≤ Module.finrank (ZMod 3) E ∧
      ∀ P ∈ E, (∀ x ∈ B, P x = 0) → ∀ x ∈ A, P x = 0 := by
  generalize he : Module.finrank (ZMod 3) E = r
  induction r using Nat.strong_induction_on generalizing E with
  | h r ih =>
    by_cases hz : ∀ P ∈ E, ∀ x ∈ A, P x = 0
    · exact ⟨∅, empty_subset _, Nat.zero_le _, fun P hp _ => hz P hp⟩
    push Not at hz
    obtain ⟨P,hP,x,hx,hpx⟩ := hz
    let H := E ⊓ vanish {x}
    have ht : H < E := by
      refine lt_of_le_of_ne inf_le_left (fun h => ?_)
      have hp : P ∈ H := h.symm ▸ hP
      exact hpx (mem_vanish.mp (Submodule.mem_inf.mp hp).2 x (mem_singleton_self _))
    have hr : Module.finrank (ZMod 3) H < r := he ▸ Submodule.finrank_lt_finrank_of_lt ht
    obtain ⟨B,hB,hb,hdet⟩ := ih _ hr H rfl
    refine ⟨insert x B, insert_subset_iff.mpr ⟨hx,hB⟩, ?_, ?_⟩
    · exact (card_insert_le x B).trans (by omega)
    · intro Q hQ h0
      have hh : Q ∈ H := by
        refine Submodule.mem_inf.mpr ⟨hQ,mem_vanish.mpr ?_⟩
        intro y hy
        rw [mem_singleton] at hy
        exact hy ▸ h0 x (mem_insert_self _ _)
      exact hdet Q hh (fun y hy => h0 y (mem_insert_of_mem hy))

/-- If evaluations on S detect every nonzero vector, some subset B has
exactly the dimension and allows arbitrary interpolation. -/
structure Info (W : Submodule (ZMod 3) (Form n)) (B : Finset (Point n)) : Prop where
  size : #B = Module.finrank (ZMod 3) W
  det : ∀ P ∈ W, (∀ x ∈ B, P x = 0) → P = 0
  unit : ∀ x, ∃ P ∈ W, ∀ y ∈ B, P y = if y = x then 1 else 0

variable {W : Submodule (ZMod 3) (Form n)} {A B C : Finset (Point n)}

theorem info_of_det (W : Submodule (ZMod 3) (Form n)) (A : Finset (Point n))
    (hdet : ∀ P ∈ W, (∀ x ∈ A, P x = 0) → P = 0) : ∃ B ⊆ A, Info W B := by
  obtain ⟨B,hB,hsize,hd⟩ := determine A W
  have hb : ∀ P ∈ W, (∀ x ∈ B, P x = 0) → P = 0 :=
    fun P hp hv => hdet P hp (hd P hp hv)
  let r : W →ₗ[ZMod 3] (B → ZMod 3) :=
    (LinearMap.funLeft (ZMod 3) (ZMod 3) (Subtype.val : B → Point n)).comp W.subtype
  have hinj : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Q hQ
    exact Subtype.ext (hb Q.val Q.property fun x hx => congrFun hQ ⟨x,hx⟩)
  have he : Module.finrank (ZMod 3) W = Module.finrank (ZMod 3) (B → ZMod 3) := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj)
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hinj
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at he
  refine ⟨B,hB,he.symm,hb,?_⟩
  intro x
  obtain ⟨P,hP⟩ := hs (fun y => if y.val = x then 1 else 0)
  exact ⟨P.val,P.property,fun y hy => congrFun hP ⟨y,hy⟩⟩

/-- Some interpolating basis vector on B is nonzero at any active point x. -/
theorem Info.active (h : Info W B) {x : Point n}
    {P : Form n} (hp : P ∈ W) (hx : P x ≠ 0) :
    ∃ y ∈ B, ∃ Q ∈ W, Q x ≠ 0 ∧ ∀ z ∈ B, Q z = if z = y then 1 else 0 := by
  choose q hq hδ using h.unit
  by_contra hn
  have hz : ∀ y ∈ B, q y x = 0 := fun y hy =>
    Classical.byContradiction fun hne => hn ⟨y,hy,q y,hq y,hne,hδ y⟩
  let R := ∑ y ∈ B, P y • q y
  have hr : R ∈ W := W.sum_mem fun y _ => W.smul_mem _ (hq y)
  have he : P = R := by
    apply sub_eq_zero.mp
    apply h.det _ (W.sub_mem hp hr)
    intro z hzb
    simp only [R, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [fun y => hδ y z hzb, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, if_pos hzb, sub_self]
  apply hx
  rw [he]
  simp only [R, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_eq_zero fun y hy => by rw [hz y hy,mul_zero]

/-- Orthogonality in complementary degrees. -/
theorem orthogonal {e : ℕ} {P Q : Form n} (hp : P ∈ polySpace n d)
    (hq : Q ∈ polySpace n e) (h : d+e < 2*n) : ∑ x, P x * Q x = 0 := by
  unfold polySpace at hq
  induction hq using Submodule.span_induction with
  | mem Q hQ =>
    obtain ⟨a,rfl⟩ := hQ
    have ha := (mem_filter.mp a.2).2
    exact low_moment hp (b := a.1) (by omega)
  | zero => simp
  | add Q R _ _ hQ hR => simp only [Pi.add_apply, mul_add, sum_add_distrib, hQ, hR, add_zero]
  | smul c Q _ hQ =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (P _),← mul_sum,hQ,mul_zero]

def code (A : Finset (Point n)) (d : ℕ) := polySpace n d ⊓ vanish (univ \ A)

theorem code_zero {P : Form n} (hp : P ∈ code A d) {x : Point n} (hx : x ∉ A) : P x = 0 :=
  mem_vanish.mp (Submodule.mem_inf.mp hp).2 x (mem_sdiff.mpr ⟨mem_univ _,hx⟩)

theorem value {P Q : Form n} (hA : ThreeAPFree (A : Set (Point n))) (hp : P ∈ code A d)
    (hq : Q ∈ code A d) {z : Point n} (hz : z ∈ A) : conv P Q z = P z * Q z := by
  unfold conv
  rw [sum_eq_single z]
  · have he : -(z+z) = z := by funext i; exact neg_add_self' (z i)
    rw [he]
  · intro x _ hne
    by_cases hx : x ∈ A
    · have hnot : -(x+z) ∉ A := by
        intro h
        exact hne (hA hx hz h (by funext i; exact line_eq (x i) (z i)))
      rw [code_zero hq hnot,mul_zero]
    · rw [code_zero hp hx,zero_mul]
  · exact fun h => False.elim (h (mem_univ _))

theorem second (hA : ThreeAPFree (A : Set (Point n))) (hB : B ⊆ A)
    (hb : Info (code A d) B) (hd : d + (2*d-2*n) < 2*n) :
    ∃ C ⊆ A \ B, Info (code A d) C := by
  apply info_of_det
  intro P hp hvan
  apply hb.det P hp
  intro x hx
  obtain ⟨Q,hq,hQ⟩ := hb.unit x
  have ht := orthogonal (Submodule.mem_inf.mp hp).1
    (conv_mem (Submodule.mem_inf.mp hq).1 (Submodule.mem_inf.mp hq).1) hd
  rw [sum_eq_single x] at ht
  · rw [value hA hq hq (hB hx), hQ x hx, if_pos rfl, one_mul, mul_one] at ht
    exact ht
  · intro y _ hne
    by_cases hy : y ∈ A
    · by_cases hb : y ∈ B
      · rw [value hA hq hq hy, hQ y hb, if_neg hne, zero_mul, mul_zero]
      · rw [hvan y (mem_sdiff.mpr ⟨hy,hb⟩),zero_mul]
    · rw [code_zero hp hy,zero_mul]
  · exact fun h => False.elim (h (mem_univ _))

/-! ### Separating two interpolation sets -/

def inc (u : Fin 3) : Fin 3 := if u = 1 then 2 else 1

theorem coord_mono (i : Fin n) (a : Fin n → Fin 3) :
    (fun z : Point n => z i * mono a z) = mono (Function.update a i (inc (a i))) := by
  funext z
  unfold mono
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i),
    Function.update_self, ← mul_assoc]
  have h : ∀ t : ZMod 3, ∀ b : Fin 3, t * t ^ (b : ℕ) = t ^ (inc b : ℕ) := by decide
  rw [h]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem coord_deg (i : Fin n) (a : Fin n → Fin 3) :
    deg (Function.update a i (inc (a i))) ≤ deg a + 1 := by
  unfold deg
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i), Function.update_self]
  have h : ∀ b : Fin 3, (inc b : ℕ) ≤ (b : ℕ)+1 := by decide
  have he : ∑ j ∈ univ.erase i, ((Function.update a i (inc (a i)) j) : ℕ) =
      ∑ j ∈ univ.erase i, (a j : ℕ) := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [he]
  have := h (a i)
  omega

theorem mul_coord {R : Form n} (hr : R ∈ polySpace n d) (i : Fin n) (c : ZMod 3) :
    (fun z : Point n => (z i - c) * R z) ∈ polySpace n (d+1) := by
  unfold polySpace at hr
  induction hr using Submodule.span_induction with
  | mem R hR =>
    obtain ⟨a,rfl⟩ := hR
    have ha := (mem_filter.mp a.2).2
    have h1 : a.val ∈ expo n (d+1) := mem_filter.mpr ⟨mem_univ _,by omega⟩
    have h2 : Function.update a.val i (inc (a.val i)) ∈ expo n (d+1) :=
      mem_filter.mpr ⟨mem_univ _, (coord_deg i a.val).trans (by omega)⟩
    rw [Function.comp_apply, show (fun z : Point n => (z i - c) * mono a.val z) =
      mono (Function.update a.val i (inc (a.val i))) - c • mono a.val by
        rw [← coord_mono]; funext z; exact sub_mul _ _ _]
    apply Submodule.sub_mem
    · exact Submodule.subset_span (Set.mem_range.mpr ⟨⟨_,h2⟩,rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨⟨_,h1⟩,rfl⟩))
  | zero =>
    simp only [Pi.zero_apply,mul_zero]
    exact Submodule.zero_mem _
  | add R S _ _ hR hS =>
    simp only [Pi.add_apply, mul_add]
    exact Submodule.add_mem _ hR hS
  | smul a R _ hR =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (_ - c) a]
    exact Submodule.smul_mem _ a hR

theorem separate (hA : ThreeAPFree (A : Set (Point n))) (hB : B ⊆ A) (hC : C ⊆ A)
    (hb : Info (code A d) B) (hc : Info (code A d) C) {x : Point n} (hx : x ∈ B)
    (hn : x ∉ C) : ∃ R ∈ polySpace n (2*d-2*n+1), R x ≠ 0 ∧
      ∀ z ∈ B ∪ C, z ≠ x → R z = 0 := by
  obtain ⟨P,hp,hP⟩ := hb.unit x
  have hx1 : P x = 1 := by rw [hP x hx,if_pos rfl]
  obtain ⟨y,hy,Q,hq,hxq,hQ⟩ := hc.active hp (x := x) (by rw [hx1]; exact one_ne_zero)
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra he
    push Not at he
    exact hn ((funext he).symm ▸ hy)
  refine ⟨_,mul_coord (conv_mem (Submodule.mem_inf.mp hp).1 (Submodule.mem_inf.mp hq).1) i
    (y i),?_,?_⟩
  · rw [value hA hp hq (hB hx),hx1,one_mul]
    exact mul_ne_zero (sub_ne_zero.mpr hi) hxq
  · intro z hz hne
    rcases mem_union.mp hz with hbz | hcz
    · rw [value hA hp hq (hB hbz),hP z hbz,if_neg hne,zero_mul,mul_zero]
    · by_cases hzy : z = y
      · rw [hzy,sub_self,zero_mul]
      · rw [value hA hp hq (hC hcz),hQ z hcz,if_neg hzy,mul_zero,mul_zero]

theorem rank_twice (hA : ThreeAPFree (A : Set (Point n))) (hd : d + (2*d-2*n) < 2*n) :
    2 * Module.finrank (ZMod 3) (code A d) ≤ #(expo n (2*d-2*n+1)) := by
  obtain ⟨B,hB,hb⟩ := info_of_det (code A d) A (by
    intro P hp hvan
    funext x
    by_cases hx : x ∈ A
    · exact hvan x hx
    · exact code_zero hp hx)
  obtain ⟨C,hC,hc⟩ := second hA hB hb hd
  have hca : C ⊆ A := hC.trans sdiff_subset
  have hbc : Disjoint B C := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (hC h2)).2 h1
  obtain ⟨S,hS,hs,hdet⟩ := determine (B ∪ C) (polySpace n (2*d-2*n+1))
  have sub : B ∪ C ⊆ S := by
    intro x hx
    have ex : ∃ R ∈ polySpace n (2*d-2*n+1), R x ≠ 0 ∧
        ∀ z ∈ B ∪ C, z ≠ x → R z = 0 := by
      rcases mem_union.mp hx with hxb | hxc
      · exact separate hA hB hca hb hc hxb (disjoint_left.mp hbc hxb)
      · rw [union_comm]
        exact separate hA hca hB hc hb hxc (disjoint_left.mp hbc.symm hxc)
    obtain ⟨R,hr,hxR,hR⟩ := ex
    by_contra hn
    exact hxR (hdet R hr (fun z hz => hR z (hS hz) (fun he => hn (he ▸ hz))) x hx)
  have he := (card_le_card sub).trans hs
  rwa [card_union_of_disjoint hbc,hb.size,hc.size,← two_mul,finrank_polySpace] at he

theorem conv_bound (hA : ThreeAPFree (A : Set (Point n))) (hd : d + (2*d-2*n) < 2*n) :
    #A ≤ 3^n - #(expo n d) + #(expo n (2*d-2*n+1))/2 := by
  have hl := finrank_inf_vanish (polySpace n d) (univ \ A)
  rw [finrank_polySpace,card_univ_sdiff,card_fun] at hl
  have hu := rank_twice hA hd
  unfold code at hu
  have hcard := card_le_univ A
  rw [card_fun] at hcard
  omega

theorem bound_valid : SqueezeBench.UpperBoundHolds SqueezeBench.CapSet.f bound := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [f,nMin]
  · apply Nat.le_of_lt_succ
    refine f_lt_of_forall_not hn ?_
    intro A hA hfree
    rw [mem_powersetCard_univ] at hA
    have ht := conv_bound hfree (d := (4*n-1)/3) (by omega)
    simp only [bound,count,msum_eq] at hA
    omega

theorem valid : SqueezeBench.UpperBoundHolds SqueezeBench.CapSet.f record :=
  SqueezeBench.minWith_valid V008.valid (SqueezeBench.minWith_valid early_valid bound_valid)

theorem improves : SqueezeBench.ImprovesUpper SqueezeBench.CapSet.Upper.V008.record record :=
  SqueezeBench.minWith_improves

theorem strict :
    SqueezeBench.StrictlyImprovesUpper SqueezeBench.CapSet.nMin SqueezeBench.CapSet.Upper.V008.record record :=
  ⟨5, by decide, by decide +kernel⟩

end SqueezeBench.CapSet.Upper.V009
