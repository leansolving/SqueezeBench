import SqueezeBench.Problems.Ramsey.Records.Lower.V015.Def
import SqueezeBench.Problems.Ramsey.Records.Lower.V014.Proof

/- Natsuki Yamaguchi (Copull) · https://copull.ai · https://github.com/copull-ai/proofs -/

/-!
Mathon–Shearer doubling. Take two copies of each point of the projective line.
Switch the Paley colour between unlike sheets. A monochromatic clique of size
at least three projects injectively. Sending one of its points to infinity
makes the remaining points an ordinary Paley clique of the same colour.
Two base fields use the earlier certificates. Two more are checked by minimizing
the height of an affine triple and using bit masks for the remaining clique.
Weighted five-cycles with small asymmetric blocks fill the gaps at intermediate orders.

At larger orders we also sharpen the Lovász local lemma certificate using the
lopsided dependency graph and the exact number of overlapping n-sets.
-/

namespace SqueezeBench.Ramsey.Lower.V015

open SqueezeBench SimpleGraph Finset

/-- A two-colouring with every monochromatic clique of size at most `m`.
The diagonal entries are ignored. -/
def Bounded {X : Type} (col : X → X → Bool) (m : ℕ) : Prop :=
  ∀ (T : Finset X) (c : Bool),
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → col x y = c) → T.card ≤ m

def Witness (n m : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (col : X → X → Bool),
    Fintype.card X = n ∧ (∀ x y, col x y = col y x) ∧ Bounded col m

/-- Transfer a clique across an injection defined only on its vertices. -/
theorem transfer {X Y : Type} {col : Y → Y → Bool} {m : ℕ}
    (h : Bounded col m) (T : Finset X) (g : X → Y) (c : Bool)
    (hinj : Set.InjOn g ↑T)
    (hcol : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → col (g x) (g y) = c) : T.card ≤ m := by
  classical
  rw [← card_image_of_injOn hinj]
  apply h _ c
  intro u hu v hv huv
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  exact hcol x hx y hy (fun e => huv (congrArg g e))

theorem Witness.le {n m k : ℕ} (h : Witness n m) (hk : nMin ≤ k) (hm : m < k) :
    n + 1 ≤ f k := by
  classical
  obtain ⟨X, inst, col, hcard, hsym, hsmall⟩ := h
  refine le_f hk ?_
  intro N hN
  by_contra hcon
  obtain ⟨e⟩ : Nonempty (Fin N ↪ X) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, hcard]; omega)
  let G : SimpleGraph (Fin N) := {
    Adj := fun x y => x ≠ y ∧ col (e x) (e y) = true
    symm := ⟨fun x y h => ⟨Ne.symm h.1, (hsym _ _).trans h.2⟩⟩
    loopless := ⟨fun x h => h.1 rfl⟩ }
  rcases hN G with ⟨S, hS⟩ | ⟨T, hT⟩
  · have hb := transfer hsmall S e true e.injective.injOn
      (fun _ hx _ hy hxy => (hS.isClique hx hy hxy).2)
    exact hm.not_ge (hS.card_eq ▸ hb)
  · have hb := transfer hsmall T e false e.injective.injOn
      (fun _ hx _ hy hxy => Bool.not_eq_true _ |>.mp
        (fun h => ((compl_adj G _ _).mp (hT.isClique hx hy hxy)).2 ⟨hxy, h⟩))
    exact hm.not_ge (hT.card_eq ▸ hb)

theorem cycle_small : Bounded (fun i j : Fin 5 => V001.c5 i.val j.val) 2 := by
  intro T c hT
  have hL : ∀ x ∈ T.image Fin.val, x < 5 := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    exact v.isLt
  rw [← card_image_of_injective T Fin.val_injective]
  cases c
  · apply V008.c5c_key _ hL
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    simp [V001.c5c, hxy, hT u hu v hv (fun e => hxy (congrArg Fin.val e))]
  · apply V008.c5_key _ hL
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact hT u hu v hv (fun e => hxy (congrArg Fin.val e))

/-- A graph with potentially different caps for red and blue cliques. -/
def Piece (n r b : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (col : X → X → Bool),
    Fintype.card X = n ∧ (∀ x y, col x y = col y x) ∧
    ∀ T : Finset X, ∀ c : Bool, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → col x y = c) →
      T.card ≤ if c then r else b

theorem Witness.piece {n k : ℕ} (h : Witness n k) : Piece n k k := by
  obtain ⟨X,i,g,hx,hs,hb⟩ := h
  exact ⟨X,i,g,hx,hs, fun T c ht => by simpa using hb T c ht⟩

theorem Piece.flip {n r b : ℕ} (h : Piece n r b) : Piece n b r := by
  obtain ⟨X,i,g,hx,hs,hb⟩ := h
  refine ⟨X,i, fun x y => !(g x y),hx,fun x y => congrArg Bool.not (hs x y),?_⟩
  intro T c ht
  have hh : T.card ≤ if !c then r else b := hb T (!c) (by
    intro x hxt y hyt hn
    rw [← ht _ hxt _ hyt hn, Bool.not_not])
  cases c <;> exact hh

theorem Piece.add {n m r b d : ℕ} (h : Piece n r b) (h' : Piece m r d) :
    Piece (n + m) r (b + d) := by
  obtain ⟨X,i,g,hx,hs,hb⟩ := h
  obtain ⟨Y,j,u,hy,ht,hd⟩ := h'
  let c : X ⊕ Y → X ⊕ Y → Bool
    | .inl x, .inl y => g x y
    | .inr x, .inr y => u x y
    | _, _ => false
  refine ⟨X ⊕ Y, inferInstance, c, by rw [Fintype.card_sum, hx, hy], ?_, ?_⟩
  · intro x y
    cases x <;> cases y
    · exact hs _ _
    · rfl
    · rfl
    · exact ht _ _
  intro T C H
  have hl := hb T.toLeft C (fun _ hx' _ hy' hn =>
    H _ (mem_toLeft.mp hx') _ (mem_toLeft.mp hy') (fun he => hn (Sum.inl.inj he)))
  have hr := hd T.toRight C (fun _ hx' _ hy' hn =>
    H _ (mem_toRight.mp hx') _ (mem_toRight.mp hy') (fun he => hn (Sum.inr.inj he)))
  rw [← Finset.card_toLeft_add_card_toRight]
  cases C
  · exact Nat.add_le_add hl hr
  · rcases T.toLeft.eq_empty_or_nonempty with h0 | ⟨x,hxt⟩
    · rw [h0, card_empty, zero_add]
      exact hr
    rcases T.toRight.eq_empty_or_nonempty with h0 | ⟨y,hyt⟩
    · rw [h0, card_empty, add_zero]
      exact hl
    have hh : false = true := H _ (mem_toLeft.mp hxt) _ (mem_toRight.mp hyt) (by simp)
    contradiction

theorem monochrome (r : ℕ) : Piece r r 1 := by
  refine ⟨Fin r,inferInstance,fun _ _ => true,Fintype.card_fin _,fun _ _ => rfl,?_⟩
  intro T c ht
  cases c
  · exact Finset.card_le_one.mpr (fun x hx y hy => by
      by_contra hn
      exact Bool.noConfusion (show true = false from ht x hx y hy hn))
  · simpa using card_le_univ T

/-- Recover any small balanced block already certified by the preceding record. -/
theorem previous {n k : ℕ} (hk : 1 ≤ k) (hn : n + 1 ≤ V014.record (k + 1)) :
    Piece n k k := by
  classical
  have hh : ¬ Forces n (k + 1) (k + 1) := by
    intro h
    have hb := f_le_of_forces (show nMin ≤ k + 1 by unfold nMin; omega) h
    exact Nat.not_succ_le_self n (le_trans hn (le_trans (V014.valid _) hb))
  obtain ⟨G,hG⟩ := not_forall.mp hh
  refine ⟨Fin n,inferInstance,fun x y => decide (G.Adj x y), Fintype.card_fin _,
    fun x y => by simp [G.adj_comm x y], ?_⟩
  intro T c ht
  rw [ite_self]
  by_contra hneg
  obtain ⟨S,hsub,hcard⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ T.card by omega)
  apply hG
  cases c
  · right
    refine ⟨S,?_,hcard⟩
    intro x hx y hy hn
    exact (compl_adj _ _ _).mpr ⟨hn, of_decide_eq_false (ht x (hsub hx) y (hsub hy) hn)⟩
  · left
    refine ⟨S,?_,hcard⟩
    intro x hx y hy hn
    exact of_decide_eq_true (ht x (hsub hx) y (hsub hy) hn)

/-- For each colour the two large positions are nonadjacent in that colour. -/
def large (i : Fin 5) (c : Bool) : Bool := i == 0 || (if c then i == 2 else i == 1)

theorem no_large_pair : ∀ i j : Fin 5, ∀ c : Bool, i ≠ j → V001.c5 i j = c →
    ¬ (large i c = true ∧ large j c = true) := by decide +kernel

/-- Put a symmetric core, an asymmetric block, its complement and two smaller
symmetric blocks on the five-cycle. Every monochromatic clique uses at most
two positions and at most one large position. -/
theorem pentagon {N M L k a : ℕ} (hcore : Piece N k k) (hside : Piece M a k)
    (htip : Piece L a a) (ha : a ≤ k) : Witness (N + M + M + L + L) (k + a) := by
  classical
  let size : Fin 5 → ℕ := ![N,M,M,L,L]
  let cap := fun i c => if large i c then k else a
  have hpieces : ∀ i, Piece (size i) (cap i true) (cap i false) := by
    intro i
    fin_cases i
    · exact hcore
    · exact hside
    · exact hside.flip
    · exact htip
    · exact htip
  unfold Piece at hpieces
  choose X inst col cards sym bd using hpieces
  letI : ∀ i, Fintype (X i) := inst
  let g (x y : Sigma X) :=
    if e : x.1 = y.1 then col y.1 (cast (congrArg X e) x.2) y.2 else V001.c5 x.1 y.1
  refine ⟨Sigma X, inferInstance, g, ?_, ?_, ?_⟩
  · rw [Fintype.card_sigma, Fin.sum_univ_five, cards, cards, cards, cards, cards]
    rfl
  · rintro ⟨i,x⟩ ⟨j,y⟩
    by_cases h : i = j
    · subst j
      simpa only [g, dif_pos rfl, cast_eq] using sym i x y
    · simp [g, h, Ne.symm h, V001.c5, Bool.or_comm]
  intro T c ht
  let S := T.image Sigma.fst
  let fib := fun i => (univ : Finset (X i)).filter (fun x => (⟨i,x⟩ : Sigma X) ∈ T)
  have heq : T = S.sigma fib := by
    ext x
    rw [mem_sigma]
    exact ⟨fun hx => ⟨mem_image_of_mem Sigma.fst hx,mem_filter.mpr ⟨mem_univ _,hx⟩⟩,
      fun h => (mem_filter.mp h.2).2⟩
  have hcol : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → V001.c5 i j = c := by
    intro i hi j hj hij
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    simpa only [g, dif_neg hij] using ht x hx y hy (fun he => hij (congrArg Sigma.fst he))
  have hsmall : S.card ≤ 2 := cycle_small S c hcol
  have hf (i : Fin 5) : (fib i).card ≤ cap i c := by
    have hh := bd i (fib i) c (by
      intro x hx y hy hne
      have hh := ht _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
        (fun he => hne (eq_of_heq (Sigma.mk.inj he).2))
      simpa [g] using hh)
    cases c <;> exact hh
  rw [heq, card_sigma]
  refine le_trans (Finset.sum_le_sum (fun i _ => hf i)) ?_
  rcases Nat.eq_or_lt_of_le hsmall with h2 | h1
  · obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp h2
    have hn := no_large_pair i j c hij (hcol _ (by simp [he]) _ (by simp [he]) hij)
    rw [he, sum_pair hij]
    unfold cap
    split_ifs with h1 h2 h3
    · exact False.elim (hn ⟨h1,h2⟩)
    all_goals omega
  · rcases Nat.eq_or_lt_of_le (show S.card ≤ 1 by omega) with hs | hs
    · obtain ⟨i,hi⟩ := card_eq_one.mp hs
      rw [hi, sum_singleton]
      unfold cap
      split_ifs <;> omega
    · rw [card_eq_zero.mp (show S.card = 0 by omega), Finset.sum_empty]
      exact Nat.zero_le _

theorem small17 : Piece 17 3 3 := previous (by decide) (by decide +kernel)
theorem small42 : Piece 42 4 4 := previous (by decide) (by decide +kernel)
theorem small101 : Piece 101 5 5 := previous (by decide) (by decide +kernel)


section Projective

variable {p h : ℕ} [Fact p.Prime]

/-- Determinant of the representatives `(1,x)` and `(0,-1)`, with infinity encoded by `none`. -/
def chord : Option (ZMod p) → Option (ZMod p) → ZMod p
  | none, none => 0
  | none, some _ => 1
  | some _, none => -1
  | some x, some y => y - x

theorem chord_neg (x y : Option (ZMod p)) : chord y x = -chord x y := by
  cases x <;> cases y <;> simp [chord]

theorem chord_ne {x y : Option (ZMod p)} (hxy : x ≠ y) : chord x y ≠ 0 := by
  cases x <;> cases y <;> simp [chord, sub_eq_zero] at hxy ⊢
  exact Ne.symm hxy

/-- Affine coordinate in the chart where `a` is at infinity. -/
def chart : Option (ZMod p) → Option (ZMod p) → ZMod p
  | none, x => x.getD 0
  | some a, x => (a - x.getD a)⁻¹

theorem chart_identity {a x y : Option (ZMod p)} (hx : a ≠ x) (hy : a ≠ y) :
    (chart a y - chart a x) * chord a x * chord a y = chord x y := by
  cases a <;> cases x <;> cases y <;> simp [chart, chord] at hx hy ⊢
  all_goals
    first
    | contradiction
    | (try have hu := sub_ne_zero.mpr hx
       try have hv := sub_ne_zero.mpr hy
       field_simp
       ring)

/-- Use the same colour on a sheet and the opposite colour between sheets. -/
def residue (h : ℕ) (x y : ZMod p) : Bool := decide ((y - x) ^ h = 1)

def doubled (h : ℕ) (x y : Option (ZMod p) × Bool) : Bool :=
  ((x.2 == y.2) == decide ((chord x.1 y.1) ^ h = 1))

theorem doubled_symm (he : Even h) (x y : Option (ZMod p) × Bool) :
    doubled h x y = doubled h y x := by
  have hs : (x.2 == y.2) = (y.2 == x.2) := by cases x.2 <;> cases y.2 <;> rfl
  simp only [doubled, chord_neg x.1 y.1, he.neg_pow, hs]

/-- Opposite sheets above one point see every third vertex in opposite colours. -/
theorem project_inj {T : Finset (Option (ZMod p) × Bool)} {c : Bool}
    (ht : 3 ≤ T.card) (hc : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → doubled h x y = c) :
    Set.InjOn (fun x : Option (ZMod p) × Bool => x.1) ↑T := by
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨z, hz⟩ : ((T.erase x).erase y).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hne, hy⟩), card_erase_of_mem hx]
    omega
  obtain ⟨hzy, hzx, hzt⟩ := (show z ≠ y ∧ z ≠ x ∧ z ∈ T from by simpa using hz)
  have he := (hc x hx z hzt (Ne.symm hzx)).trans (hc y hy z hzt (Ne.symm hzy)).symm
  have hbit : x.2 ≠ y.2 := fun e => hne (Prod.ext hxy e)
  simp only [doubled, hxy] at he
  revert he hbit
  generalize x.2 = i, y.2 = j, z.2 = k, decide (chord y.1 z.1 ^ h = 1) = b
  decide +revert

def sign (p : ℕ) (b : Bool) : ZMod p := if b then 1 else -1

theorem sign_ne (p : ℕ) [Fact p.Prime] (b : Bool) : sign p b ≠ 0 := by
  cases b <;> simp [sign]

theorem sign_eq (hh : h * 2 = p - 1) {x : ZMod p} (hx : x ≠ 0) :
    x ^ h = sign p (decide (x ^ h = 1)) := by
  have hs : (x ^ h)^2 = 1 := by rw [← pow_mul, hh, ZMod.pow_card_sub_one_eq_one hx]
  by_cases e : x ^ h = 1
  · simp [sign, e]
  · simpa [sign, e] using (sq_eq_one_iff.mp hs).resolve_left e

theorem edge_sign (hh : h * 2 = p - 1) {x y : Option (ZMod p) × Bool}
    (hxy : x.1 ≠ y.1) :
    chord x.1 y.1 ^ h = sign p (doubled h x y) * sign p x.2 * sign p y.2 := by
  rw [sign_eq hh (chord_ne hxy)]
  unfold doubled
  generalize decide (chord x.1 y.1 ^ h = 1) = b
  cases hx : x.2 <;> cases hy : y.2 <;> cases b <;> simp [sign]

theorem chart_colour (hh : h * 2 = p - 1) (hodd : (-1 : ZMod p) ≠ 1)
    {a x y : Option (ZMod p) × Bool} {c : Bool}
    (hax : a.1 ≠ x.1) (hay : a.1 ≠ y.1) (hxy : x.1 ≠ y.1)
    (e1 : doubled h a x = c) (e2 : doubled h a y = c) (e3 : doubled h x y = c) :
    residue h (chart a.1 x.1) (chart a.1 y.1) = c := by
  have eq := congrArg (fun z : ZMod p => z ^ h) (chart_identity hax hay)
  simp only [mul_pow, edge_sign hh hax, edge_sign hh hay, edge_sign hh hxy, e1, e2, e3] at eq
  have target : (chart a.1 y.1 - chart a.1 x.1) ^ h = sign p c := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (sign_ne p c) (sign_ne p a.2)) (sign_ne p y.2))
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (sign_ne p c) (sign_ne p a.2)) (sign_ne p x.2))
    have sq (b : Bool) : sign p b ^ 2 = 1 := by cases b <;> simp [sign]
    calc
      _ = sign p c * sign p x.2 * sign p y.2 := by rw [mul_right_comm]; exact eq
      _ = _ := by
        conv_lhs => rw [← one_mul (sign p c), ← sq a.2, ← one_mul (sign p a.2 ^ 2), ← sq c]
        ring
  cases c <;> simp [residue, target, sign, hodd]

theorem doubling {m : ℕ} (hm : 1 ≤ m) (he : Even h) (hh : h * 2 = p - 1)
    (hodd : (-1 : ZMod p) ≠ 1) (hb : Bounded (residue (p := p) h) m) :
    Witness ((p + 1) * 2) (m + 1) := by
  classical
  refine ⟨Option (ZMod p) × Bool, inferInstance, doubled h,
    by rw [Fintype.card_prod, Fintype.card_option, ZMod.card, Fintype.card_bool],
    doubled_symm he, ?_⟩
  intro T c hc
  by_cases ht : T.card < 3
  · omega
  have hi := project_inj (Nat.le_of_not_lt ht) hc
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < T.card)
  have hne {x} (hx : x ∈ T.erase a) : a.1 ≠ x.1 :=
    fun e => (ne_of_mem_erase hx).symm (hi ha (mem_of_mem_erase hx) e)
  have hs := transfer hb (T.erase a) (fun x => chart a.1 x.1) c ?_ ?_
  · rw [card_erase_of_mem ha] at hs
    omega
  · intro x hx y hy e
    by_contra hxy
    have ne : x.1 ≠ y.1 := fun e => hxy (hi (mem_of_mem_erase hx) (mem_of_mem_erase hy) e)
    have h := chart_identity (hne hx) (hne hy)
    exact chord_ne ne (by rw [← h, show chart a.1 x.1 = chart a.1 y.1 from e, sub_self,
      zero_mul, zero_mul])
  · intro x hx y hy hxy
    have hxt := mem_of_mem_erase hx
    have hyt := mem_of_mem_erase hy
    exact chart_colour hh hodd (hne hx) (hne hy) (fun e => hxy (hi hxt hyt e))
      (hc a ha x hxt (ne_of_mem_erase hx).symm) (hc a ha y hyt (ne_of_mem_erase hy).symm)
      (hc x hxt y hyt hxy)

end Projective

/-- The arithmetic used by the earlier Paley certificates agrees with the field character. -/
theorem import_paley {p h m : ℕ} [Fact p.Prime] (qr : ℕ → Bool)
    (test : ∀ a : Fin p, qr a.val = (a.val ^ h % p == 1))
    (red : ∀ T : Finset ℕ, (∀ x ∈ T, x < p) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → qr ((y % p + p - x % p) % p) = true) → T.card ≤ m)
    (blue : ∀ T : Finset ℕ, (∀ x ∈ T, x < p) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y →
        (!(x % p == y % p) && !qr ((y % p + p - x % p) % p)) = true) → T.card ≤ m) :
    Bounded (residue (p := p) h) m := by
  intro T c hT
  have hp := (Fact.out : p.Prime).one_lt
  have eq (x y : ZMod p) :
      qr ((y.val % p + p - x.val % p) % p) = residue h x y := by
    let d := y.val + p - x.val
    have hc : (d : ZMod p) = y - x := by
      unfold d
      rw [Nat.cast_sub (le_trans (ZMod.val_lt x).le (Nat.le_add_left _ _)),
        Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
    rw [Nat.mod_eq_of_lt (ZMod.val_lt x), Nat.mod_eq_of_lt (ZMod.val_lt y)]
    have he := test ⟨d % p, Nat.mod_lt _ (NeZero.pos p)⟩
    change qr (d % p) = ((d % p) ^ h % p == 1) at he
    rw [he, ← Nat.pow_mod]
    unfold residue
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← hc, ← Nat.cast_pow, ← (ZMod.val_injective p).eq_iff,
      ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp]
  have hL : ∀ x ∈ T.image ZMod.val, x < p := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    exact ZMod.val_lt v
  rw [← card_image_of_injective T (ZMod.val_injective p)]
  cases c
  · apply blue _ hL
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    rw [eq, hT u hu v hv (fun e => hxy (congrArg ZMod.val e))]
    simp [Nat.mod_eq_of_lt (ZMod.val_lt u), Nat.mod_eq_of_lt (ZMod.val_lt v), hxy]
  · apply red _ hL
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    rw [eq]
    exact hT u hu v hv (fun e => hxy (congrArg ZMod.val e))

theorem doubled101 : Witness 204 6 := by
  letI : Fact (Nat.Prime 101) := ⟨by decide +kernel⟩
  exact doubling (p := 101) (h := 50) (m := 5) (by decide) ⟨25, rfl⟩ (by decide)
    (by decide) (import_paley V008.qr (by decide +kernel) V008.pal_key V008.palc_key)

theorem doubled281 : Witness 564 8 := by
  letI : Fact (Nat.Prime 281) := ⟨by decide +kernel⟩
  exact doubling (p := 281) (h := 140) (m := 7) (by decide) ⟨70, rfl⟩ (by decide)
    (by decide) (import_paley V011.qr (fun _ => rfl) V011.pal_key V011.palc_key)


/-- Isolate the lowest set bit, then look up its exponent using its residue modulo 821.
The proposed index is checked before use, so correctness is independent of the table. -/
def suggested (M : ℕ) :=
  let bit := M - (M &&& (M-1))
  (0x19a66cd36714c350306740c536ff356f90c485678750365253a9dc01bc358febea790cb0e218bf67e381db160386494e3253c4ca7a7ec06f26f68b35dfa3fee2bee759eab10cd8bc3eb521c6d301d6682ab8e6d41dcf5c5d8403c4219437951958cea6541b213459a7c279fe47c0942bcd8f6f800a3204361557ed714015cb8cd0bf24f9db139eedfacad10d0566316ec416bada3f221301bab9304b075de1685b7ab2428e8e8b562b1e2603d88bc61c46152a042c010d33199080e0ed9561b658718d1f6a9dae544526cebc139ea1687fa81240a0c4a001b922c8c0dee50cb3bd2ed642da6fc16001daa350f814003645e559e47f09c5ca964060d575a4b90003442ebf483941ba9dcbdc52309f289b82afacdd4b49820d6a415e45636025bccec46cf5b23dadddf90229225284c4eb1bdacae87d30ac62c6d87600078a946882c6e22eab58090ccc8ee273a47bb5a928b0ca1e4c8986633de1423265c6493714f96193d4ae1604684b048e110a24d26719caa4271b0e5143b8959581f871c765c091c8fb8d4497dd88aa03f6bd3f54a4c14d2d6d25daf61813d217ac1316e0a20286a86cc496c30a62431490a04a7070469251eb24a4c13077bd36511782d269bd70abb86964400b6cac701f205d0b001d076c00a39394403b8191a001163694717cf055ce3794977f57b276585ccdea5c21408b783a1e57964695c9b966c001993494b0bc0bbfaf8210749469c6ecfd9e30d2fa37c54638c44b9f6f1a29f9b8674ac18aad06c756aab4cf460c410d994a95b116026919416380080d545c15b33e4ec4adeb40555b56a8f92fae0af781b6904e78aa5f229c34a6bf4c9073b21a1c1f56b451aede91f92330c1ab1ded2caecb64157650e0005d78c9ba560c68c000b4826e4bc8be88ab9d3606a391201336ce8f1de8a1273a9ab1f2c5b5c00a4c2b8b57f32e261ea91324c798a13990923e13c85683234a1998a9c69132501e718083e84861c3e4fa4b4b25c85d2004a09a16cbb0a2323ca61151d28f064d5779a3091a0002adf1429cfc71380e919455463bce22597a95cdd080b6875637226b6614a02af71ce9b3f30c8d86212af07e2736246baa4f3101936c0255000054d5a936dd151694b8ae6d4e6979c2af906865f4141e8488197b2eb0510d1709a82c00204bba1dd2a8a00b35dd499aab10000a97e8969031a122453ba08a02a1120740711c3d92a5b47e08b2a222951cc1576c20007c1ce4dd18514e15e4dc2d5629a949bda9ac2c61bbe721a8f26482400159b71682b4e5705057cde7062ea43099000ba745ff771a90017da3e114e89f444060f25a81e2146d75001cd45ce036d6152299182713c423561673910479ae9260b97f9a85f21027805966205d1cc37d60a62700896640ee82e1a783c0487dcb57e6f596e76980372a6eb98029b40100000 >>> (10 * (bit % 821))) % 1024

def position (M : ℕ) : ℕ := if M.testBit (suggested M) then suggested M else M.log2

theorem position_bit {M : ℕ} (h : M ≠ 0) : M.testBit (position M) := by
  unfold position
  split_ifs with hbit
  · exact hbit
  · exact Nat.testBit_log2 h

def full (n : ℕ) : ℕ := (1 <<< n) - 1

/-- Only branch on the pivot itself and the candidates which are not neighbours of the pivot. -/
def branches (A : ℕ → ℕ) (M : ℕ) : ℕ := M ^^^ (M &&& A (position M))

/-- A clique bound on a candidate mask M, for cliques meeting B.
Including i restricts to its neighbours. Excluding i removes its bit from both masks. -/
def visit (A : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, k, M, B =>
    if B == 0 then true else if k == 0 then false else
    let i := (position B)
    let C := M &&& A i
    let bit := 1 <<< i
    visit A f (k - 1) C (branches A C) && visit A f k (M ^^^ bit) (B ^^^ bit)

def check (A : ℕ → ℕ) (f k M : ℕ) : Bool := visit A f k M (branches A M)

def fit (A : ℕ → ℕ) (M : ℕ) : Prop :=
  ∀ x, M.testBit x → (A x).testBit x = false ∧
    ∀ y, M.testBit y → (A x).testBit y = (A y).testBit x

def complete (A : ℕ → ℕ) (T : Finset ℕ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (A x).testBit y

def covered (M : ℕ) (T : Finset ℕ) : Prop := ∀ x ∈ T, M.testBit x

def bounded (A : ℕ → ℕ) (k M B : ℕ) : Prop :=
  ∀ T, complete A T → covered M T → (∃ i ∈ T, B.testBit i) → T.card ≤ k

theorem mem_full {n i : ℕ} : (full n).testBit i = true ↔ i < n := by
  simp [full, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

theorem mem_branches {A : ℕ → ℕ} {M x : ℕ} :
    (branches A M).testBit x = true ↔ M.testBit x = true ∧ (A (position M)).testBit x = false := by
  simp only [branches, Nat.testBit_xor, Nat.testBit_and]
  cases M.testBit x <;> simp

theorem mem_remove {M i x : ℕ} (hi : M.testBit i) :
    (M ^^^ (1 <<< i)).testBit x = true ↔ M.testBit x = true ∧ x ≠ i := by
  rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : x = i
  · subst x
    simp [hi]
  · simp [h, Ne.symm h]

theorem fit_sub {A : ℕ → ℕ} {M C : ℕ} (h : fit A M)
    (hs : ∀ i, C.testBit i → M.testBit i) : fit A C :=
  fun i hi => ⟨(h i (hs i hi)).1, fun j hj => (h i (hs i hi)).2 j (hs j hj)⟩

/-- If a clique misses the branches it can be enlarged by the pivot. -/
theorem pivot {A : ℕ → ℕ} {k M : ℕ} (hf : fit A M)
    (hb : bounded A k M (branches A M)) {T : Finset ℕ} (ht : complete A T) (hm : covered M T) :
    T.card ≤ k := by
  rcases T.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · simp [h]
  by_cases h : ∃ i ∈ T, (branches A M).testBit i
  · exact hb T ht hm h
  have hn : M ≠ 0 := by
    intro he
    have := hm a ha
    simp [he] at this
  have hp := position_bit hn
  have hp' : (branches A M).testBit (position M) := mem_branches.mpr ⟨hp, (hf _ hp).1⟩
  have hall (x : ℕ) (hx : x ∈ T) : (A (position M)).testBit x := by
    by_contra hneg
    exact h ⟨x, hx, mem_branches.mpr ⟨hm x hx, Bool.not_eq_true _ ▸ hneg⟩⟩
  have hsub : T ⊆ insert (position M) T := subset_insert _ _
  refine le_trans (Finset.card_le_card hsub) (hb _ ?_ ?_ ⟨_, mem_insert_self _ _, hp'⟩)
  · intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    · exact (hxy rfl).elim
    · exact hall y hy
    · rw [(hf x (hm x hx)).2 _ hp]
      exact hall x hx
    · exact ht x hx y hy hxy
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hp
    · exact hm x hx

theorem visit_sound {A : ℕ → ℕ} {f k M B : ℕ} (h : visit A f k M B = true) (hf : fit A M)
    (hs : ∀ i, B.testBit i → M.testBit i) : bounded A k M B := by
  induction f generalizing k M B with
  | zero => simp [visit] at h
  | succ f ih =>
    rw [visit] at h
    split_ifs at h with hb hk
    · have he : B = 0 := by simpa using hb
      intro T _ _ hit
      simp [he] at hit
    rw [Bool.and_eq_true] at h
    have hi := position_bit (show B ≠ 0 by simpa using hb)
    have hmi := hs _ hi
    intro T ht hm hit
    by_cases hmem : (position B) ∈ T
    · have hc : fit A (M &&& A (position B)) := fit_sub hf (by
        intro i hi'
        rw [Nat.testBit_and, Bool.and_eq_true] at hi'
        exact hi'.1)
      have hbnd := ih h.1 hc (fun _ hx => (mem_branches.mp hx).1)
      have htc : complete A (T.erase (position B)) := fun x hx y hy =>
        ht x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
      have hmc : covered (M &&& A (position B)) (T.erase (position B)) := by
        intro x hx
        have hx' := mem_erase.mp hx
        rw [Nat.testBit_and, Bool.and_eq_true]
        exact ⟨hm x hx'.2, ht _ hmem x hx'.2 hx'.1.symm⟩
      have hh := pivot hc hbnd htc hmc
      rw [Finset.card_erase_of_mem hmem] at hh
      have hk' : k ≠ 0 := by simpa using hk
      omega
    · apply ih h.2 (fit_sub hf (fun _ hm' => ((mem_remove hmi).mp hm').1)) _ T ht
      · intro x hx
        exact (mem_remove hmi).mpr ⟨hm x hx, fun he => hmem (he ▸ hx)⟩
      · obtain ⟨x,hx,hb'⟩ := hit
        exact ⟨x,hx,(mem_remove hi).mpr ⟨hb', fun he => hmem (he ▸ hx)⟩⟩
      · intro i hx
        obtain ⟨hbi,hne⟩ := (mem_remove hi).mp hx
        exact (mem_remove hmi).mpr ⟨hs i hbi,hne⟩

theorem check_sound {A : ℕ → ℕ} {f k M : ℕ} (h : check A f k M = true)
    (hf : fit A M) {T : Finset ℕ} (ht : complete A T) (hm : covered M T) : T.card ≤ k :=
  pivot hf (visit_sound h hf (fun _ hx => (mem_branches.mp hx).1)) ht hm


def below (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && below p n

theorem of_below {p : ℕ → Bool} {n i : ℕ} (h : below p n) (hi : i < n) : p i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [below, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact h.1
    · exact ih h.2 hl


/-- A circulant row is a shift of two adjacent copies of its zeroth row. -/
def circle (n b i : ℕ) : ℕ :=
  let v := b &&& full n
  (v ||| (v <<< n)) >>> (n - i)


/-- Heights allow the kernel to compare triple shapes using one byte per field element.
Their choice affects the cost only. -/
def height (w x : ℕ) : ℕ := (w >>> (8 * x)) % 256

def invAt (p x : ℕ) := x ^ (p - 2) % p

def diffOne (p x : ℕ) := (p - 1 + x) % p

/-- Filter a mask by traversing its set bits. If the fuel runs out keep all remaining bits. -/
def sieve (P : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, M => M
  | f + 1, M =>
    if M == 0 then 0 else
    let i := (position M)
    let bit := 1 <<< i
    let tail := sieve P f (M ^^^ bit)
    if P i then tail ||| bit else tail

theorem mem_sieve {P : ℕ → Bool} {M x : ℕ} (f : ℕ) (hm : M.testBit x) (hx : P x) :
    (sieve P f M).testBit x := by
  induction f generalizing M with
  | zero => exact hm
  | succ f ih =>
    rw [sieve]
    dsimp only
    split_ifs with h0 hp
    · have he : M = 0 := by simpa using h0
      simp [he] at hm
    · rw [Nat.testBit_or, Bool.or_eq_true]
      by_cases he : x = (position M)
      · right
        simp [Nat.shiftLeft_eq, he]
      · left
        exact ih ((mem_remove (position_bit (by simpa using h0))).mpr ⟨hm,he⟩)
    · apply ih
      apply (mem_remove (position_bit (by simpa using h0))).mpr
      exact ⟨hm,fun he => hp (he ▸ hx)⟩

def common (p b : ℕ) := circle p b 0 &&& circle p b 1

def acceptable (p w t x : ℕ) :=
  Nat.ble (height w t) (height w x) &&
  Nat.ble (height w t) (height w (x * invAt p t % p)) &&
  Nat.ble (height w t) (height w (diffOne p x * invAt p (diffOne p t) % p))

def candidates (p b w t : ℕ) : ℕ :=
  full p &&& sieve (acceptable p w t) 100 ((full p &&& common p b) &&& circle p b t)

/-- The normalized clique contains 0, 1 and t. The two swaps of the three anchors
cannot lower its minimum height. Check only shapes passing both comparisons. -/
def root (p b w m t : ℕ) : Bool :=
  if (common p b).testBit t && Nat.ble (height w t) (height w (invAt p t)) &&
      Nat.ble (height w t) (height w ((p - t + 1) % p)) then
    check (circle p b) 80 (m - 3) (candidates p b w t)
  else true

theorem complete_erase {A : ℕ → ℕ} {T : Finset ℕ} (ht : complete A T) (i : ℕ) :
    complete A (T.erase i) :=
  fun x hx y hy => ht x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)

theorem covered_erase {A : ℕ → ℕ} {T : Finset ℕ} {M i : ℕ} (ht : complete A T)
    (hm : covered M T) (hi : i ∈ T) : covered (M &&& A i) (T.erase i) := by
  intro j hj
  rw [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨hm j (mem_of_mem_erase hj), ht _ hi _ (mem_of_mem_erase hj) (mem_erase.mp hj).1.symm⟩

theorem fit_and {A : ℕ → ℕ} {M : ℕ} (hf : fit A M) (X : ℕ) : fit A (M &&& X) :=
  fit_sub hf (by
    intro i hi
    rw [Nat.testBit_and, Bool.and_eq_true] at hi
    exact hi.1)

theorem fin_circle_bit {n b : ℕ} (i j : Fin n) :
    (circle n b i.val).testBit j.val = b.testBit (j - i).val := by
  unfold circle
  dsimp only
  rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_and, Fin.val_sub]
  by_cases h : n - i.val + j.val < n
  · have hh : ¬ n - i.val + j.val ≥ n := by omega
    simp [hh, mem_full.mpr h, Nat.mod_eq_of_lt h]
  · have hh : n - i.val + j.val ≥ n := by omega
    have h' : (full n).testBit (n - i.val + j.val) = false :=
      Bool.eq_false_iff.mpr (fun hm => h (mem_full.mp hm))
    have hj : n - i.val + j.val - n < n := by omega
    have hm : (n - i.val + j.val) % n = n - i.val + j.val - n := by
      exact (congrArg (· % n) (show n - i.val + j.val = n + (n - i.val + j.val - n)
        by omega)).trans ((Nat.add_mod_left _ _).trans (Nat.mod_eq_of_lt hj))
    simp [hh, h', hm, mem_full.mpr hj]

def clean (n b : ℕ) [NeZero n] : Prop :=
  b.testBit 0 = false ∧ ∀ x : Fin n, b.testBit x.val = b.testBit (-x).val

theorem fin_circle_fit {n b : ℕ} [NeZero n] (hc : clean n b) : fit (circle n b) (full n) := by
  intro i hi
  let x : Fin n := ⟨i, mem_full.mp hi⟩
  constructor
  · change (circle n b x.val).testBit x.val = false
    rw [fin_circle_bit, sub_self, Fin.val_zero, hc.1]
  · intro j hj
    let y : Fin n := ⟨j, mem_full.mp hj⟩
    change (circle n b x.val).testBit y.val = (circle n b y.val).testBit x.val
    rw [fin_circle_bit, fin_circle_bit, hc.2 (y - x), neg_sub]

/-- Remove both orientations of one cyclic difference. -/
def dropPair (n b d : ℕ) : ℕ := b ^^^ (b &&& ((1 <<< d) ||| (1 <<< (n - d))))

theorem drop_bit {n b d i : ℕ} :
    (dropPair n b d).testBit i = true ↔ b.testBit i = true ∧ i ≠ d ∧ i ≠ n - d := by
  simp only [dropPair, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  cases b.testBit i <;> simp [ne_comm]

theorem clean_drop {n b d : ℕ} [NeZero n] (hc : clean n b) (hd : d < n) :
    clean n (dropPair n b d) := by
  constructor
  · exact Bool.eq_false_iff.mpr (fun h => by simpa [hc.1] using (drop_bit.mp h).1)
  · intro x
    by_cases h : x = 0
    · simp [h]
    rw [Bool.eq_iff_iff, drop_bit, drop_bit, hc.2 x, Fin.val_neg, if_neg h]
    have he : n - x.val ≠ d ↔ x.val ≠ n - d := by omega
    have he' : n - x.val ≠ n - d ↔ x.val ≠ d := by omega
    rw [he, he', and_comm (a := x.val ≠ n - d)]

/-- Process the listed differences in order. A set realizing the next difference
translates to a set containing 0 and d. Other sets survive the removal of both signs. -/
def peel (n a : ℕ) : List ℕ → ℕ → Bool
  | [], b => b == 0
  | d :: ds, b =>
    let A := circle n b
    decide (d < n) && check A (n + 1) (a - 2) ((full n &&& A 0) &&& A d) &&
      peel n a ds (dropPair n b d)

theorem peel_bound {n a b : ℕ} [NeZero n] {ds : List ℕ}
    (h : peel n a ds b) (ha : 2 ≤ a) (hc : clean n b) {T : Finset (Fin n)}
    (ht : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → b.testBit (y - x).val) : T.card ≤ a := by
  induction ds generalizing b with
  | nil =>
    have hb : b = 0 := by simpa [peel] using h
    suffices T.card ≤ 1 by omega
    refine Finset.card_le_one.mpr (fun x hx y hy => ?_)
    by_contra hn
    have hh := ht x hx y hy hn
    simp [hb] at hh
  | cons d ds ih =>
    simp only [peel, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hit : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ (y - x).val = d
    · obtain ⟨x,hx,y,hy,hxy,rfl⟩ := hit
      let F := fun z : Fin n => (z - x).val
      let U := T.image F
      have hF : Function.Injective F := fun _ _ he =>
        sub_left_injective (Fin.val_injective he)
      have hcard : U.card = T.card := Finset.card_image_of_injective T hF
      have hu : complete (circle n b) U := by
        intro i hi j hj hne
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
        dsimp only [F]
        rw [fin_circle_bit, sub_sub_sub_cancel_right]
        exact ht _ hu _ hv (fun he => hne (congrArg F he))
      have hm : covered (full n) U := by
        intro i hi
        obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hi
        exact mem_full.mpr (z - x).isLt
      have hz : 0 ∈ U := Finset.mem_image.mpr ⟨x,hx,by simp [F]⟩
      have hd : (y - x).val ∈ U.erase 0 := by
        refine mem_erase.mpr ⟨?_,Finset.mem_image.mpr ⟨y,hy,rfl⟩⟩
        intro he
        exact hxy ((sub_eq_zero.mp (Fin.ext (he.trans (Fin.val_zero n).symm))).symm)
      have hh := check_sound h.1.2 (fit_and (fit_and (fin_circle_fit hc) _) _)
        (complete_erase (complete_erase hu 0) _)
        (covered_erase (complete_erase hu 0) (covered_erase hu hm hz) hd)
      have h1 := card_erase_add_one hz
      have h2 := card_erase_add_one hd
      omega
    · apply ih h.2 (clean_drop hc h.1.1)
      intro x hx y hy hxy
      refine drop_bit.mpr ⟨ht x hx y hy hxy,
        fun he => hit ⟨x,hx,y,hy,hxy,he⟩, fun he => ?_⟩
      apply hit
      refine ⟨y,hy,x,hx,hxy.symm,?_⟩
      have hne : y - x ≠ 0 := fun h0 => hxy.symm (sub_eq_zero.mp h0)
      rw [← neg_sub y x, Fin.val_neg, if_neg hne, he]
      exact Nat.sub_sub_self h.1.1.le

/-- Certify an asymmetric block from its two complementary difference masks. -/
theorem side {n r b u v : ℕ} [NeZero n] {ds es : List ℕ}
    (hr : 2 ≤ r) (hb : 2 ≤ b) (hu : clean n u) (hv : clean n v)
    (hc : ∀ i : Fin n, i ≠ 0 → u.testBit i.val = false → v.testBit i.val)
    (hp : peel n r ds u) (hq : peel n b es v) : Piece n r b := by
  refine ⟨Fin n,inferInstance,fun x y => u.testBit (y - x).val,Fintype.card_fin _,?_,?_⟩
  · intro x y
    dsimp only
    rw [hu.2 (y - x), neg_sub]
  intro T c hT
  cases c
  · apply peel_bound hq hb hv
    intro x hx y hy hn
    exact hc _ (sub_ne_zero.mpr hn.symm) (hT x hx y hy hn)
  · exact peel_bound hp hr hu hT

theorem piece45 : Piece 45 2 10 :=
  side (u := 0x15020408102a) (v := 0xafdfbf7efd4)
    (ds := [1, 3, 5, 12, 19])
    (es := [10, 8, 6, 17, 21, 15, 4, 13, 22, 14, 2, 7, 11, 16, 9, 18, 20])
    (by decide) (by decide) (by unfold clean; decide +kernel) (by unfold clean; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem piece79 : Piece 79 3 10 :=
  side (u := 0x532a09880180119054ca) (v := 0x2cd5f677fe7fee6fab34)
    (ds := [1, 24, 12, 39, 23, 28, 6, 14, 3, 7, 20, 10])
    (es := [5, 38, 21, 25, 8, 36, 34, 32, 30, 16, 19, 27, 17, 18, 29, 15, 26, 4, 37, 9, 31, 2, 13, 35, 33, 22, 11])
    (by decide) (by decide) (by unfold clean; decide +kernel) (by unfold clean; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem piece72 : Piece 72 4 6 :=
  side (u := 0xeb1ccca0540a6671ae) (v := 0x14e3335fabf5998e50)
    (ds := [18, 36, 27, 2, 3, 14, 7, 1, 22, 5, 12, 8, 25, 13, 34, 17, 21])
    (es := [31, 32, 30, 26, 11, 16, 35, 6, 15, 23, 4, 28, 20, 9, 33, 10, 19, 29, 24])
    (by decide) (by decide) (by unfold clean; decide +kernel) (by unfold clean; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem extend12 (h : Piece 1140 10 10) : Witness 1162 11 :=
  pentagon h (monochrome 10).flip (monochrome 1) (by decide)

theorem extend13 (h : Piece 1140 10 10) : Witness 1240 12 := by
  have hc : Piece 5 2 2 := previous (by decide) (by decide +kernel)
  exact pentagon h piece45 hc (by decide)

theorem extend14 (h : Piece 1140 10 10) : Witness 1332 13 :=
  pentagon h piece79 small17 (by decide)

theorem extend15 (h : Piece 1140 10 10) : Witness 1452 14 :=
  pentagon h (piece72.add small42) small42 (by decide)

theorem extend16 (h : Piece 1140 10 10) : Witness 1746 15 :=
  pentagon h (small101.add small101) small101 (by decide)

section Triple

variable {p h b w m : ℕ} [Fact p.Prime]

theorem val_one : (1 : ZMod p).val = 1 :=
  (ZMod.val_one_eq_one_mod p).trans (Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt)

theorem val_diff (x y : ZMod p) : (y - x).val = (p - x.val + y.val) % p := by
  have hc : (↑(p - x.val + y.val) : ZMod p) = y - x := by
    rw [Nat.cast_add, Nat.cast_sub (ZMod.val_lt x).le, ZMod.natCast_self,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    abel
  exact (congrArg ZMod.val hc.symm).trans (ZMod.val_natCast _ _)

theorem val_power (x : ZMod p) (e : ℕ) : x.val ^ e % p = (x ^ e).val := by
  rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]

theorem inv_val {x : ZMod p} (hx : x ≠ 0) : invAt p x.val = (x⁻¹).val := by
  have hp := (Fact.out : p.Prime).two_le
  have hi : x ^ (p - 2) = x⁻¹ := by
    apply mul_right_cancel₀ hx
    rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hx,
      inv_mul_cancel₀ hx]
  rw [invAt, val_power, hi]

theorem diff_val (x : ZMod p) : diffOne p x.val = (x - 1).val := by
  rw [diffOne, val_diff, val_one]

theorem circle_bit (i j : ZMod p) :
    (circle p b i.val).testBit j.val = b.testBit (j - i).val := by
  unfold circle
  dsimp only
  rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_and, val_diff]
  by_cases h : p - i.val + j.val < p
  · have hh : ¬ p - i.val + j.val ≥ p := by omega
    simp [hh, mem_full.mpr h, Nat.mod_eq_of_lt h]
  · have hh : p - i.val + j.val ≥ p := by omega
    have h' : (full p).testBit (p - i.val + j.val) = false :=
      Bool.eq_false_iff.mpr (fun hm => h (mem_full.mp hm))
    have hj : p - i.val + j.val - p < p := by have := ZMod.val_lt j; omega
    have hm : (p - i.val + j.val) % p = p - i.val + j.val - p := by
      exact (congrArg (· % p) (show p - i.val + j.val = p + (p - i.val + j.val - p)
        by omega)).trans ((Nat.add_mod_left _ _).trans (Nat.mod_eq_of_lt hj))
    simp [hh, h', hm, mem_full.mpr hj]

theorem bit_character (hc : below (fun x => b.testBit x == (x ^ h % p == 1)) p)
    (x : ZMod p) : b.testBit x.val = decide (x ^ h = 1) := by
  have hv := of_below hc (ZMod.val_lt x)
  rw [beq_iff_eq, val_power] at hv
  rw [hv, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun he => ZMod.val_injective p (he.trans val_one.symm), fun he => he ▸ val_one⟩

theorem paley_fit (hp : 0 < h) (he : Even h)
    (hc : below (fun x => b.testBit x == (x ^ h % p == 1)) p) :
    fit (circle p b) (full p) := by
  intro i hi
  let x := (↑i : ZMod p)
  have hx : x.val = i := ZMod.val_natCast_of_lt (mem_full.mp hi)
  constructor
  · rw [← hx, circle_bit, sub_self, bit_character hc, zero_pow hp.ne']
    simp
  · intro j hj
    let y := (↑j : ZMod p)
    have hy : y.val = j := ZMod.val_natCast_of_lt (mem_full.mp hj)
    rw [← hx, ← hy, circle_bit, circle_bit, bit_character hc, bit_character hc,
      ← neg_sub x y, he.neg_pow]

def minimumAt (w : ℕ) (T : Finset (ZMod p)) (t : ZMod p) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z →
    height w t.val ≤ height w ((z - x) / (y - x)).val

/-- Among all ordered triples minimize the height of (c-a)/(b-a), then apply
the affine map z ↦ (z-a)/(b-a). Both colours become the residue colour. -/
theorem normalize (w : ℕ) (hh : h * 2 = p - 1) {T : Finset (ZMod p)} (ht : 2 < T.card)
    {c : Bool} (hc : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → residue h x y = c) :
    ∃ U : Finset (ZMod p), ∃ t : ZMod p, U.card = T.card ∧
      0 ∈ U ∧ 1 ∈ U ∧ t ∈ U ∧ 0 ≠ t ∧ 1 ≠ t ∧ minimumAt w U t ∧
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (y - x) ^ h = 1 := by
  let triples := (T ×ˢ (T ×ˢ T)).filter
    (fun z => z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2)
  have good (x y z : ZMod p) : (x,y,z) ∈ triples ↔
      (x ∈ T ∧ y ∈ T ∧ z ∈ T) ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    simp only [triples, mem_filter, mem_product]
  have hne : triples.Nonempty := by
    obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp ht
    exact ⟨(x,y,z), (good _ _ _).mpr ⟨⟨hx,hy,hz⟩,hxy,hxz,hyz⟩⟩
  obtain ⟨⟨a,u,v⟩,hs,hle⟩ := triples.exists_min_image
    (fun z => height w ((z.2.2 - z.1) / (z.2.1 - z.1)).val) hne
  obtain ⟨⟨ha,hu,hv⟩,hau,hav,huv⟩ := (good _ _ _).mp hs
  have hden : u - a ≠ 0 := sub_ne_zero.mpr hau.symm
  let F := fun x => (x - a) / (u - a)
  have hf : Function.Injective F := fun _ _ he => sub_left_injective ((div_left_inj' hden).mp he)
  have hfa : F a = 0 := by simp [F]
  have hfu : F u = 1 := div_self hden
  have he (x y : ZMod p) : F y - F x = (y - x) / (u - a) := by
    rw [← sub_sub_sub_cancel_right y x a, sub_div]
  refine ⟨T.image F, F v, Finset.card_image_of_injective T hf,
    mem_image.mpr ⟨a,ha,hfa⟩, mem_image.mpr ⟨u,hu,hfu⟩, mem_image_of_mem F hv,
    fun e => hav (hf (hfa.trans e)), fun e => huv (hf (hfu.trans e)), ?_, ?_⟩
  · intro x hx y hy z hz hxy hxz hyz
    obtain ⟨x,hx₀,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy₀,rfl⟩ := mem_image.mp hy
    obtain ⟨z,hz₀,rfl⟩ := mem_image.mp hz
    rw [he, he, div_div_div_cancel_right₀ hden]
    exact hle (x,y,z) ((good _ _ _).mpr ⟨⟨hx₀,hy₀,hz₀⟩,
      fun e => hxy (congrArg F e), fun e => hxz (congrArg F e), fun e => hyz (congrArg F e)⟩)
  · intro x hx y hy hxy
    obtain ⟨x,hx₀,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy₀,rfl⟩ := mem_image.mp hy
    have hn : x ≠ y := fun e => hxy (congrArg F e)
    have ht' (i j : ZMod p) (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) :
        (j - i) ^ h = sign p c := by
      rw [sign_eq hh (sub_ne_zero.mpr hne.symm)]
      exact congrArg (sign p) (hc i hi j hj hne)
    rw [he, div_pow, ht' x y hx₀ hy₀ hn, ht' a u ha hu hau, div_self (sign_ne p c)]

theorem root_min {U : Finset (ZMod p)} {t : ZMod p}
    (h0 : 0 ∈ U) (h1 : 1 ∈ U) (ht : t ∈ U) (ht0 : 0 ≠ t) (ht1 : 1 ≠ t)
    (hmin : minimumAt w U t) :
    height w t.val ≤ height w (invAt p t.val) ∧
      height w t.val ≤ height w ((p - t.val + 1) % p) := by
  constructor
  · rw [inv_val ht0.symm]
    simpa using hmin 0 h0 t ht 1 h1 ht0 zero_ne_one ht1.symm
  · have hval : (p - t.val + 1) % p = (1 - t).val := by rw [val_diff, val_one]
    rw [hval]
    simpa [div_neg] using hmin 1 h1 0 h0 t ht zero_ne_one.symm ht1 ht0

theorem pal_bound (hm : 3 ≤ m) (hh : h * 2 = p - 1) (he : Even h)
    (hc : below (fun x => b.testBit x == (x ^ h % p == 1)) p)
    (hr : ∀ t < p, root p b w m t) : Bounded (residue (p := p) h) m := by
  intro T colour hT
  by_cases hs : 2 < T.card
  · obtain ⟨U,t,hcard,h0,h1,ht,h0t,h1t,hmin,hU⟩ := normalize w hh hs hT
    have H (x : ZMod p) (hx : x ∈ U) (y : ZMod p) (hy : y ∈ U) (hne : x ≠ y) :
        (circle p b x.val).testBit y.val := by
      rw [circle_bit, bit_character hc, decide_eq_true_eq]
      exact hU x hx y hy hne
    have H01 (x : ZMod p) (hx : x ∈ U) (hx0 : 0 ≠ x) (hx1 : 1 ≠ x) :
        (common p b).testBit x.val := by
      rw [common, Nat.testBit_and, Bool.and_eq_true]
      exact ⟨by simpa only [ZMod.val_zero] using H 0 h0 x hx hx0,
        by simpa only [val_one] using H 1 h1 x hx hx1⟩
    have hroot := hr t.val (ZMod.val_lt t)
    have hcmp := root_min h0 h1 ht h0t h1t hmin
    simp only [root, H01 t ht h0t h1t, Bool.and_eq_true, Nat.ble_eq,
      hcmp.1, hcmp.2, and_self, if_true] at hroot
    let V := ((U.erase 0).erase 1).erase t
    have sub : V ⊆ U := fun _ hx =>
      mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx))
    have hcomp : complete (circle p b) (V.image ZMod.val) := by
      intro i hi j hj hne
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      exact H x (sub hx) y (sub hy) (fun e => hne (congrArg ZMod.val e))
    have hcov : covered (candidates p b w t.val) (V.image ZMod.val) := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      have hxt := (mem_erase.mp hx).1.symm
      have hx1 := (mem_erase.mp (mem_erase.mp hx).2).1.symm
      have hx0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).1.symm
      have hx' := sub hx
      rw [candidates, Nat.testBit_and, Bool.and_eq_true]
      refine ⟨mem_full.mpr (ZMod.val_lt x), mem_sieve _ ?_ ?_⟩
      · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true]
        exact ⟨⟨mem_full.mpr (ZMod.val_lt x), H01 x hx' hx0 hx1⟩, H t ht x hx' hxt⟩
      · simp only [acceptable, Bool.and_eq_true, Nat.ble_eq, diff_val, inv_val h0t.symm,
          inv_val (sub_ne_zero.mpr h1t.symm), ← ZMod.val_mul, ← div_eq_mul_inv]
        exact ⟨⟨by simpa using hmin 0 h0 1 h1 x hx' zero_ne_one hx0 hx1,
          by simpa using hmin 0 h0 t ht x hx' h0t hx0 hxt⟩,
          hmin 1 h1 t ht x hx' h1t hx1 hxt⟩
    have hp : 0 < h := by have := (Fact.out : p.Prime).one_lt; omega
    have hfit : fit (circle p b) (candidates p b w t.val) := by
      apply fit_sub (paley_fit hp he hc)
      intro i hi
      rw [candidates, Nat.testBit_and, Bool.and_eq_true] at hi
      exact hi.1
    have hb := check_sound hroot hfit hcomp hcov
    rw [Finset.card_image_of_injective _ (ZMod.val_injective p)] at hb
    have hh1 : 1 ∈ U.erase 0 := mem_erase.mpr ⟨one_ne_zero,h1⟩
    have hht : t ∈ (U.erase 0).erase 1 := mem_erase.mpr
      ⟨h1t.symm,mem_erase.mpr ⟨h0t.symm,ht⟩⟩
    unfold V at hb
    rw [card_erase_of_mem hht, card_erase_of_mem hh1, card_erase_of_mem h0] at hb
    omega
  · omega

end Triple


def mask373 : ℕ := 0x165b3197c3f0b6446ad416fdc34f6f7e0898263aa71855212a8639571906441fbdbcb0efda0ad5889b43f0fa63369a

def levels373 : ℕ := 0xffff35ffffffffff0dffff29ffffff22ffffffff21ffffffffff192e312bffffffffff0b141d1a2dffffffffffffff13ffff25ffffffffffffffffffffff01ffffffffffff23ffffffffffffffffffffffff0cffff293105332effff3539ffffffffff11ffffffffff39171cffff0effff0a3d25ffff3f08153b37ffffffffffffffffffffffffff11ffffffffffffffffff01ffffffff181fffffffffffffffffff3e26ffffffff03ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff02ffffffff273dffffffffffffffffff1e19ffffffff00ffffffffffffffffff10ffffffffffffffffffffffffff363a16093effff243c09ffff0fffff1d163affffffffff12ffffffffff3836ffff2d3204322affff0dffffffffffffffffffffffff22ffffffffffff02ffffffffffffffffffffff26ffff12ffffffffffffff2c1b1e150affffffffff2a302f1affffffffff20ffffffff21ffffff28ffff0effffffffff34ffffffff

theorem residues373 : below (fun x => mask373.testBit x == (x ^ 186 % 373 == 1)) 373 :=
  by decide +kernel

theorem roots373_0 : below (fun x => root 373 mask373 levels373 8 (x + 0)) 265 :=
  by decide +kernel

theorem roots373_265 : below (fun x => root 373 mask373 levels373 8 (x + 265)) 108 :=
  by decide +kernel

theorem roots373 (t : ℕ) (ht : t < 373) : root 373 mask373 levels373 8 t := by
  by_cases h0 : t < 265
  · have hx := of_below roots373_0 (show t - 0 < 265 by omega)
    simpa only [Nat.sub_add_cancel (show 0 ≤ t by omega)] using hx
  have hx := of_below roots373_265 (show t - 265 < 108 by omega)
  simpa only [Nat.sub_add_cancel (show 265 ≤ t by omega)] using hx


def mask569 : ℕ := 0x1b79ba1a3e351a317fe079cd0b247959eeafa050eb1ad288032930c5bb48db1fa2e622bb75119d17e36c4b768c325300452d635c2817d5de6a789342ce781ffa3162b1f161767b6

def levels569 : ℕ := 0x2dffff3effff082a35ffffff46ffff595dffffffffffffff16ffffffffffff0f221f06ffffffff19ffffffffffffffff4dffffffffffff36ffffffffffff55041d5a5e0c21280affffffffffffff065538ffffff1212ffffff14ffffffffffffffffff03ffffffffffffffffffff19323dffffffffffffff45ffffff25321bffff4025ffffffffffff4326313effffffffffffffffffffffffffffffff5d0dffffffff01ffffffff01ffffffff44ffffffffffffffffffffffffffffffffffffffffff15ffffffffffffffffffffff4fffffffffff4bffffffffffff51ffff5249ffff3bffffffffffffffffff4effff11ffff09ffffffff5a1d222936ffffffffffffffff4952ffffff41ffffffffffffffffffffffff5639ffff2dffff3a57ffffffffffffffffffffffff42ffffff5148ffffffffffffffff372a211e5bffffffff0affff10ffff4dffffffffffffffffff3affff4a53ffff50ffffffffffff4affffffffff4effffffffffffffffffffff16ffffffffffffffffffffffffffffffffffffffffff45ffffffff00ffffffff02ffffffff0e5effffffffffffffffffffffffffffffff3f302742ffffffffffff2441ffff1a3326ffffff46ffffffffffffff3c311affffffffffffffffffff02ffffffffffffffffff15ffffff1113ffffff395605ffffffffffffff0b29200d5f591c0554ffffffffffff35ffffffffffff4cffffffffffffffff18ffffffff071e230effffffffffff17ffffffffffffff5c58ffff47ffffff342b09ffff3dffff2cffff

theorem residues569 : below (fun x => mask569.testBit x == (x ^ 284 % 569 == 1)) 569 :=
  by decide +kernel

theorem roots569_0 : below (fun x => root 569 mask569 levels569 9 (x + 0)) 170 :=
  by decide +kernel

theorem roots569_170 : below (fun x => root 569 mask569 levels569 9 (x + 170)) 52 :=
  by decide +kernel

theorem roots569_222 : below (fun x => root 569 mask569 levels569 9 (x + 222)) 279 :=
  by decide +kernel

theorem roots569_501 : below (fun x => root 569 mask569 levels569 9 (x + 501)) 61 :=
  by decide +kernel

theorem roots569_562 : below (fun x => root 569 mask569 levels569 9 (x + 562)) 7 :=
  by decide +kernel

theorem roots569 (t : ℕ) (ht : t < 569) : root 569 mask569 levels569 9 t := by
  by_cases h0 : t < 170
  · have hx := of_below roots569_0 (show t - 0 < 170 by omega)
    simpa only [Nat.sub_add_cancel (show 0 ≤ t by omega)] using hx
  by_cases h170 : t < 222
  · have hx := of_below roots569_170 (show t - 170 < 52 by omega)
    simpa only [Nat.sub_add_cancel (show 170 ≤ t by omega)] using hx
  by_cases h222 : t < 501
  · have hx := of_below roots569_222 (show t - 222 < 279 by omega)
    simpa only [Nat.sub_add_cancel (show 222 ≤ t by omega)] using hx
  by_cases h501 : t < 562
  · have hx := of_below roots569_501 (show t - 501 < 61 by omega)
    simpa only [Nat.sub_add_cancel (show 501 ≤ t by omega)] using hx
  have hx := of_below roots569_562 (show t - 562 < 7 by omega)
  simpa only [Nat.sub_add_cancel (show 562 ≤ t by omega)] using hx

section LocalLemma

/-- An n-set with exactly one point in S is recovered from that point and its complement
outside S. Together with the disjoint n-sets these give an exact exclusion count. -/
theorem degree_bound {n N : ℕ} (hn : 1 ≤ n) {S : Finset (Fin N)} (hs : S.card = n)
    {Y : Finset (Finset (Fin N))} (hy : Y ⊆ powersetCard n univ) :
    (Y.filter (fun T => 2 ≤ (T ∩ S).card)).card ≤ degree n N := by
  let A := powersetCard n (univ : Finset (Fin N))
  let I := powersetCard n Sᶜ
  let P := S ×ˢ powersetCard (n - 1) Sᶜ
  let add := fun z : Fin N × Finset (Fin N) => insert z.1 z.2
  let J := P.image add
  let B := Y.filter (fun T => 2 ≤ (T ∩ S).card)
  have HI : ∀ T ∈ I, T ∈ A ∧ (T ∩ S).card = 0 := by
    intro T ht
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ht
    have hd : Disjoint T S := Finset.disjoint_left.mpr
      (fun _ hx => Finset.mem_compl.mp (hsub hx))
    exact ⟨Finset.mem_powersetCard.mpr ⟨subset_univ _, hcard⟩,
      by rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty]⟩
  have HP : ∀ z ∈ P, add z ∈ A ∧ add z ∩ S = {z.1} ∧ add z \ S = z.2 := by
    rintro ⟨x,T⟩ hz
    obtain ⟨hx,ht⟩ := Finset.mem_product.mp hz
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp ht
    have hdis : ∀ u ∈ T, u ∉ S := fun u hu => Finset.mem_compl.mp (hsub hu)
    have hxt : x ∉ T := fun hu => hdis _ hu hx
    dsimp only [add]
    refine ⟨Finset.mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_, ?_⟩
    · rw [card_insert_of_notMem hxt, hcard, Nat.sub_add_cancel hn]
    · ext u
      rw [mem_inter, mem_insert, mem_singleton]
      exact ⟨fun h => h.1.resolve_right (fun ht' => hdis _ ht' h.2),
        fun he => ⟨Or.inl he, he.symm ▸ hx⟩⟩
    · ext u
      rw [mem_sdiff, mem_insert]
      exact ⟨fun h => h.1.resolve_left (fun he => h.2 (he.symm ▸ hx)),
        fun hu => ⟨Or.inr hu,hdis _ hu⟩⟩
  have hinj : Set.InjOn add ↑P := by
    intro x hx y hy he
    obtain ⟨_,hx1,hx2⟩ := HP _ (Finset.mem_coe.mp hx)
    obtain ⟨_,hy1,hy2⟩ := HP _ (Finset.mem_coe.mp hy)
    rw [he] at hx1 hx2
    exact Prod.ext (Finset.singleton_inj.mp (hx1.symm.trans hy1)) (hx2.symm.trans hy2)
  have HJ : ∀ T ∈ J, T ∈ A ∧ (T ∩ S).card = 1 := by
    intro T ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact ⟨(HP z hz).1, by rw [(HP z hz).2.1, card_singleton]⟩
  have HB : ∀ T ∈ B, T ∈ A ∧ 2 ≤ (T ∩ S).card :=
    fun _ ht => ⟨hy (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩
  have hij : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro T hi hj
    exact Nat.zero_ne_one ((HI T hi).2.symm.trans (HJ T hj).2)
  have hb : Disjoint (I ∪ J) B := by
    apply Finset.disjoint_left.mpr
    intro T ht hb
    have hcard := (HB T hb).2
    rcases mem_union.mp ht with hi | hj
    · rw [(HI T hi).2] at hcard
      omega
    · rw [(HJ T hj).2] at hcard
      omega
  have hsub : (I ∪ J) ∪ B ⊆ A := by
    intro T ht
    rcases mem_union.mp ht with h | h
    · rcases mem_union.mp h with hi | hj
      · exact (HI T hi).1
      · exact (HJ T hj).1
    · exact (HB T h).1
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hb, card_union_of_disjoint hij,
    show J.card = P.card from card_image_of_injOn hinj] at hle
  simp only [A, I, P, card_product, card_powersetCard, card_univ, card_compl, hs,
    Fintype.card_fin] at hle
  apply le_trans _ (le_max_right _ _)
  simp only [V013.binom_eq]
  change B.card ≤ _
  omega

theorem local_condition {n N : ℕ} (h : feasible n N) :
    (degree n N + 1) ^ (degree n N + 1) ≤ 2 ^ n.choose 2 * (degree n N) ^ (degree n N) := by
  simp only [feasible, decide_eq_true_eq, ← Nat.choose_two_right] at h
  have hc := V012.e_bridge (show 1 ≤ degree n N from le_max_left _ _) h
  rw [pow_succ' 2, mul_assoc] at hc
  exact Nat.le_of_mul_le_mul_left hc (by decide)

variable {N : ℕ}

abbrev Event (N : ℕ) := Finset (Fin N) × Bool

abbrev bad (S : Event N) (c : V006.Col N) : Prop :=
  ∀ p ∈ V006.pairs S.1, c p = S.2

abbrev dep (S T : Event N) : Prop := T.2 ≠ S.2 ∧ 2 ≤ (T.1 ∩ S.1).card

def avoid (Y : Finset (Event N)) : Finset (V006.Col N) :=
  univ.filter (fun c => ∀ T ∈ Y, ¬bad T c)

def hit (S : Event N) (Y : Finset (Event N)) := (avoid Y).filter (bad S)

theorem mem_avoid {Y : Finset (Event N)} {c : V006.Col N} :
    c ∈ avoid Y ↔ ∀ T ∈ Y, ¬bad T c := by simp [avoid]

/-- Recolour all edges on S. This cannot create a new forbidden
event of the original colour or change any disjoint set of pairs. -/
theorem fibre (S : Event N) (Y : Finset (Event N)) :
    (hit S Y).card * 2 ^ S.1.card.choose 2 ≤
      (avoid (Y.filter (fun T => ¬dep S T))).card := by
  let A : Finset (↥(V006.pairs S.1) → Bool) := univ
  have hc : A.card = 2 ^ S.1.card.choose 2 := by
    rw [show A = univ by rfl, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, V006.card_pairs]
  rw [← hc, ← card_product]
  refine Finset.card_le_card_of_injOn
    (fun z => V010.glue S.1 z.2 (V010.restr S.1 z.1)) ?_ ?_
  · rintro ⟨c,u⟩ h
    obtain ⟨hy,hs⟩ := mem_filter.mp (mem_product.mp (Finset.mem_coe.mp h)).1
    apply mem_avoid.mpr
    intro T ht hb
    obtain ⟨ht,hd⟩ := mem_filter.mp ht
    apply mem_avoid.mp hy T ht
    intro p hp
    by_cases hps : p ∈ V006.pairs S.1
    · rw [hs p hps]
      apply Eq.symm
      by_contra hne
      rw [V006.mem_pairs] at hp hps
      have hsub : ({p.1,p.2} : Finset (Fin N)) ⊆ T.1 ∩ S.1 := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_inter.mpr ⟨hp.1,hps.1⟩
        · rw [mem_singleton.mp hx]
          exact mem_inter.mpr ⟨hp.2.1,hps.2.1⟩
      have hle := card_le_card hsub
      rw [card_pair (ne_of_lt hp.2.2)] at hle
      exact hd ⟨hne,hle⟩
    · have he := congrFun (V010.restr_glue S.1 u (V010.restr S.1 c))
        ⟨p,Finset.mem_compl.mpr hps⟩
      exact he.symm.trans (hb p hp)
  · rintro ⟨c,u⟩ hc ⟨d,v⟩ hd he
    have hc' := (mem_filter.mp (mem_product.mp (Finset.mem_coe.mp hc)).1).2
    have hd' := (mem_filter.mp (mem_product.mp (Finset.mem_coe.mp hd)).1).2
    change V010.glue S.1 u (V010.restr S.1 c) = V010.glue S.1 v (V010.restr S.1 d) at he
    have hr := congrArg (V010.restr S.1) he
    rw [V010.restr_glue, V010.restr_glue] at hr
    refine Prod.ext ?_ ?_
    · funext p
      by_cases hp : p ∈ V006.pairs S.1
      · exact (hc' p hp).trans (hd' p hp).symm
      · exact congrFun hr ⟨p, Finset.mem_compl.mpr hp⟩
    · rw [hr] at he
      exact V010.glue_inj _ _ he

theorem count_dep {n : ℕ} (hn : 1 ≤ n) {S : Event N} (hs : S.1.card = n)
    {Y : Finset (Event N)} (hy : ∀ T ∈ Y, T.1.card = n) :
    (Y.filter (dep S)).card ≤ degree n N := by
  refine le_trans ?_ (degree_bound hn hs (Finset.Subset.refl _))
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro T ht
    obtain ⟨ht,_,hi⟩ := mem_filter.mp (Finset.mem_coe.mp ht)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hy T ht⟩,hi⟩
  · intro A ha B hb he
    have ha' := (mem_filter.mp (Finset.mem_coe.mp ha)).2.1
    have hb' := (mem_filter.mp (Finset.mem_coe.mp hb)).2.1
    exact Prod.ext he ((Bool.eq_not_of_ne ha').trans (Bool.eq_not_of_ne hb').symm)

theorem split_card (S : Event N) (Y : Finset (Event N)) :
    (avoid (insert S Y)).card + (hit S Y).card = (avoid Y).card := by
  have eq : avoid (insert S Y) = (avoid Y).filter (fun c => ¬bad S c) := by
    ext c
    simp only [mem_avoid, mem_filter, mem_insert, forall_eq_or_imp, and_comm]
  rw [eq, hit, add_comm, card_filter_add_card_filter_not]

/-- Lopsided local lemma with a fixed colour required on each forbidden set.
A neighbour has the opposite colour and shares at least one edge. -/
theorem conditional {n : ℕ} (hn : 1 ≤ n) (h : feasible n N) (Y : Finset (Event N))
    (hy : ∀ T ∈ Y, T.1.card = n) (S : Event N) (hs : S.1.card = n) :
    (hit S Y).card * (degree n N + 1) ≤ (avoid Y).card := by
  let d := degree n N
  revert hy S
  refine Finset.strongInductionOn Y ?_
  intro Y ih hy S hs
  let W := Y.filter (dep S)
  let X := Y.filter (fun T => ¬dep S T)
  have prod : ∀ U ⊆ W, (avoid X).card * d ^ U.card ≤
      (avoid (X ∪ U)).card * (d+1) ^ U.card := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simp
    | insert T U htu ihu =>
      intro hi
      have hu := Finset.Subset.trans (Finset.subset_insert T U) hi
      have ht := mem_filter.mp (hi (mem_insert_self T U))
      have hsub : X ∪ U ⊆ Y :=
        Finset.union_subset (filter_subset _ _) (Finset.Subset.trans hu (filter_subset _ _))
      have hss : X ∪ U ⊂ Y := by
        apply (Finset.ssubset_iff_of_subset hsub).mpr
        refine ⟨T,ht.1,fun hm => ?_⟩
        exact (mem_filter.mp ((mem_union.mp hm).resolve_right htu)).2 ht.2
      have step := ih _ hss (fun A ha => hy A (hsub ha)) T (hy _ ht.1)
      have key : (avoid (X ∪ U)).card * d ≤ (avoid (insert T (X ∪ U))).card * (d+1) := by
        have h1 := split_card T (X ∪ U)
        have h2 := congrArg (· * d) h1
        change (hit T (X ∪ U)).card * (d+1) ≤ (avoid (X ∪ U)).card at step
        rw [add_mul] at h2
        rw [Nat.mul_succ] at step ⊢
        omega
      rw [Finset.union_insert, card_insert_of_notMem htu, pow_succ, pow_succ, ← mul_assoc]
      refine le_trans (Nat.mul_le_mul_right _ (ihu hu)) ?_
      rw [mul_right_comm _ _ d, mul_comm ((d+1)^U.card), ← mul_assoc]
      exact Nat.mul_le_mul_right _ key
  have hw : W.card ≤ d := count_dep hn hs hy
  have hfull := prod W (Finset.Subset.refl _)
  have hxy : X ∪ W = Y := by rw [Finset.union_comm]; exact filter_union_filter_not_eq _ _
  rw [hxy] at hfull
  have hbound := Nat.mul_le_mul hfull (Nat.pow_le_pow_left (Nat.le_succ d) (d - W.card))
  rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, Nat.add_sub_cancel' hw] at hbound
  have hf := fibre S Y
  rw [hs] at hf
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (Nat.succ_pos d) d)
  rw [mul_assoc, ← pow_succ' _ d]
  exact le_trans (Nat.mul_le_mul_left _ (local_condition h)) (by
    rw [← mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ hf) hbound)

theorem avoid_pos {n : ℕ} (hn : 1 ≤ n) (h : feasible n N) (Y : Finset (Event N))
    (hy : ∀ T ∈ Y, T.1.card = n) : 0 < (avoid Y).card := by
  induction Y using Finset.induction_on with
  | empty => exact card_pos.mpr ⟨fun _ => false, by simp [mem_avoid]⟩
  | insert T Y _ ih =>
    have hy' : ∀ A ∈ Y, A.1.card = n := fun A ha => hy A (mem_insert_of_mem ha)
    have hpos := ih hy'
    have h1 := conditional hn h _ hy' T (hy _ (mem_insert_self _ _))
    have h2 := split_card T Y
    have h3 := Nat.mul_le_mul_left (hit T Y).card
      (show 2 ≤ degree n N + 1 from Nat.succ_le_succ (le_max_left _ _))
    rw [Nat.mul_two] at h3
    omega

theorem lift_forces {N M n : ℕ} (hNM : N ≤ M) (hN : Forces N n n) : Forces M n n := by
  intro G
  let e := Fin.castLEEmb hNM
  rcases hN (G.comap e) with ⟨S,hS⟩ | ⟨T,hT⟩
  · left
    refine ⟨S.map e, ?_, by rw [card_map, hS.card_eq]⟩
    intro i hi j hj hne
    obtain ⟨x,hx,rfl⟩ := mem_map.mp (Finset.mem_coe.mp hi)
    obtain ⟨y,hy,rfl⟩ := mem_map.mp (Finset.mem_coe.mp hj)
    exact hS.isClique hx hy (fun he => hne (congrArg e he))
  · right
    refine ⟨T.map e, ?_, by rw [card_map, hT.card_eq]⟩
    intro i hi j hj hne
    obtain ⟨x,hx,rfl⟩ := mem_map.mp (Finset.mem_coe.mp hi)
    obtain ⟨y,hy,rfl⟩ := mem_map.mp (Finset.mem_coe.mp hj)
    have hh := hT.isClique hx hy (fun he => hne (congrArg e he))
    exact (compl_adj _ _ _).mpr ⟨hne, ((compl_adj _ _ _).mp hh).2⟩

theorem local_lower {n M : ℕ} (hn : 2 ≤ n) (h : feasible n M) : M + 1 ≤ f n := by
  apply le_f hn
  intro N hN
  by_contra hneg
  have hF := lift_forces (show N ≤ M by omega) hN
  have hpos := avoid_pos (show 1 ≤ n by omega) h
    (powersetCard n univ ×ˢ univ)
    (fun _ ht => (mem_powersetCard.mp (mem_product.mp ht).1).2)
  obtain ⟨c,hc⟩ := card_pos.mp hpos
  rw [mem_avoid] at hc
  rcases hF (V006.graphOf c) with ⟨S,hS⟩ | ⟨T,hT⟩
  · refine hc (S,true) (mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hS.card_eq⟩,mem_univ _⟩) ?_
    intro p hp
    rw [V006.mem_pairs] at hp
    have hadj := V006.graphOf_adj.mp (hS.isClique hp.1 hp.2.1 (ne_of_lt hp.2.2))
    rw [min_eq_left hp.2.2.le, max_eq_right hp.2.2.le] at hadj
    exact hadj.2
  · refine hc (T,false) (mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hT.card_eq⟩,mem_univ _⟩) ?_
    intro p hp
    rw [V006.mem_pairs] at hp
    have hadj := hT.isClique hp.1 hp.2.1 (ne_of_lt hp.2.2)
    rw [compl_adj, V006.graphOf_adj] at hadj
    rw [min_eq_left hp.2.2.le, max_eq_right hp.2.2.le] at hadj
    by_contra hn
    exact hadj.2 ⟨hadj.1, by simpa using hn⟩

theorem local_valid : SqueezeBench.LowerBoundHolds SqueezeBench.Ramsey.f localBound := by
  intro n
  unfold localBound
  dsimp only
  split_ifs with hn h
  · exact local_lower (by omega) h
  · exact Nat.zero_le _
  · exact Nat.zero_le _

end LocalLemma

theorem doubled373 : Witness 748 9 := by
  letI : Fact (Nat.Prime 373) := ⟨by decide +kernel⟩
  have hb : Bounded (residue (p := 373) 186) 8 :=
    pal_bound (by decide) (by decide) ⟨93, rfl⟩ residues373 roots373
  exact doubling (p := 373) (h := 186) (m := 8) (by decide) ⟨93, rfl⟩ (by decide)
    (by decide) hb

theorem doubled569 : Witness 1140 10 := by
  letI : Fact (Nat.Prime 569) := ⟨by decide +kernel⟩
  have hb : Bounded (residue (p := 569) 284) 9 :=
    pal_bound (by decide) (by decide) ⟨142, rfl⟩ residues569 roots569
  exact doubling (p := 569) (h := 284) (m := 9) (by decide) ⟨142, rfl⟩ (by decide)
    (by decide) hb

theorem Witness.step {N m k b : ℕ} (h : Witness N m) (hm : 1 ≤ m) (hb : b ≤ f k) :
    (if m + 1 ≤ k then N + 1 else b) ≤ f k := by
  split_ifs with h1
  · exact h.le (by unfold nMin; omega) h1
  · exact hb

theorem bound_valid : SqueezeBench.LowerBoundHolds SqueezeBench.Ramsey.f bound := by
  intro n
  unfold bound
  have hh : Witness 2820 16 :=
    pentagon doubled281.piece doubled281.piece doubled281.piece (by decide)
  refine hh.step (by decide) ?_
  refine (extend16 doubled569.piece).step (by decide) ?_
  refine (extend15 doubled569.piece).step (by decide) ?_
  refine (extend14 doubled569.piece).step (by decide) ?_
  refine (extend13 doubled569.piece).step (by decide) ?_
  refine (extend12 doubled569.piece).step (by decide) ?_
  refine doubled569.step (by decide) ?_
  refine doubled373.step (by decide) ?_
  refine doubled281.step (by decide) ?_
  refine doubled101.step (by decide) ?_
  exact Nat.zero_le _

theorem valid : SqueezeBench.LowerBoundHolds SqueezeBench.Ramsey.f record :=
  SqueezeBench.maxWith_valid SqueezeBench.Ramsey.Lower.V014.valid
    (SqueezeBench.maxWith_valid bound_valid local_valid)

theorem improves : SqueezeBench.ImprovesLower SqueezeBench.Ramsey.Lower.V014.record record :=
  SqueezeBench.maxWith_improves

theorem strict :
    SqueezeBench.StrictlyImprovesLower SqueezeBench.Ramsey.nMin SqueezeBench.Ramsey.Lower.V014.record record :=
  SqueezeBench.maxWith_strict (nMin := SqueezeBench.Ramsey.nMin) (n₀ := 7)
    (by decide) (by decide +kernel)

end SqueezeBench.Ramsey.Lower.V015
