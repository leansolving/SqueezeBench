import SqueezeBench.Problems.ExGirthFive.Records.Lower.V013.Def
import SqueezeBench.Problems.ExGirthFive.Records.Lower.V012.Proof

/-! Record V013 for ExGirthFive, lower direction, by Reid Ryo Kawane: the three obligations.
Keep the statements as written; they are copied from
`Challenges/ExGirthFive/Lower/V013.lean`.

Generalizes V010's projective-plane incidence graph `PG(2, p)` from `ZMod p` to an arbitrary finite
field `F` (so `GaloisField p e` covers all prime powers `q = p^e`), adds the missing primes
`59, 71, 97, 101, 109`, reuses `V007.primes` alongside `V008.primes`, and adds `pg_grid_le` — an
induced subgraph of `PG(2, F)` obtained by deleting `a` vertical lines, `b` horizontal lines,
`t ≤ a·b` intersection points in `A × B`, and optionally the two corresponding points at infinity
and the line at infinity. -/

namespace SqueezeBench.ExGirthFive.Lower.V013

open Finset SimpleGraph SqueezeBench SqueezeBench.ExGirthFive SqueezeBench.ExGirthFive.Lower.V008

section FiniteFieldPG

variable {F : Type} [Field F] [DecidableEq F]

abbrev Pt (F : Type) := (F × F) ⊕ Option F
abbrev Ln (F : Type) := (Option F × F) ⊕ Unit

def coord (i : Option F) (q : F × F) : F :=
  match i with
  | some a => q.2 - a * q.1
  | none => q.1

def inc : Pt F → Ln F → Bool
  | .inl q, .inl (i, b) => decide (coord i q = b)
  | .inl _, .inr _ => false
  | .inr i, .inl (j, _) => decide (i = j)
  | .inr _, .inr _ => true

omit [DecidableEq F] in
theorem coord_inj {i j : Option F} (hij : i ≠ j)
    {q q' : F × F} (h1 : coord i q = coord i q') (h2 : coord j q = coord j q') :
    q = q' := by
  rcases i with _ | a <;> rcases j with _ | a'
  · exact absurd rfl hij
  · simp only [coord] at h1 h2
    exact Prod.ext h1 (by linear_combination h2 + a' * h1)
  · simp only [coord] at h1 h2
    exact Prod.ext h2 (by linear_combination h1 + a * h2)
  · simp only [coord] at h1 h2
    have hne : a - a' ≠ 0 := sub_ne_zero.mpr fun h => hij (by rw [h])
    have e1 : (a - a') * q.1 = (a - a') * q'.1 := by linear_combination h2 - h1
    have hx : q.1 = q'.1 := mul_left_cancel₀ hne e1
    exact Prod.ext hx (by linear_combination h1 + a * hx)

theorem inc_pts (P Q : Pt F) (L M : Ln F) (hPQ : P ≠ Q) (hLM : L ≠ M)
    (h1 : inc P L = true) (h2 : inc Q L = true) (h3 : inc P M = true) (h4 : inc Q M = true) :
    False := by
  rcases L with ⟨i, b⟩ | _ <;> rcases M with ⟨j, c⟩ | _
  · rcases P with q | i₁ <;> rcases Q with q' | i₂
    · simp only [inc, decide_eq_true_eq] at h1 h2 h3 h4
      by_cases hij : i = j
      · subst hij
        exact hLM (by rw [h1] at h3; rw [h3])
      · exact hPQ (by rw [coord_inj hij (h1.trans h2.symm) (h3.trans h4.symm)])
    · simp only [inc, decide_eq_true_eq] at h1 h2 h3 h4
      subst h2 h4
      exact hLM (by rw [h1] at h3; rw [h3])
    · simp only [inc, decide_eq_true_eq] at h1 h2 h3 h4
      subst h1 h3
      exact hLM (by rw [h2] at h4; rw [h4])
    · simp only [inc, decide_eq_true_eq] at h1 h2 h3 h4
      exact hPQ (by rw [h1, h2])
  · rcases P with q | i₁ <;> rcases Q with q' | i₂ <;> simp only [inc, decide_eq_true_eq,
      Bool.false_eq_true] at h1 h2 h3 h4
    exact hPQ (by rw [h1, h2])
  · rcases P with q | i₁ <;> rcases Q with q' | i₂ <;> simp only [inc, decide_eq_true_eq,
      Bool.false_eq_true] at h1 h2 h3 h4
    exact hPQ (by rw [h3, h4])
  · exact hLM rfl

def sadj2 : Pt F ⊕ Ln F → Pt F ⊕ Ln F → Bool
  | .inl P, .inr L => inc P L
  | .inr L, .inl P => inc P L
  | _, _ => false

theorem sadj2_symm {s t : Pt F ⊕ Ln F} (h : sadj2 s t = true) : sadj2 t s = true := by
  cases s <;> cases t <;> simp_all [sadj2]

def PG2 (k : ℕ) (F : Type) [Field F] [DecidableEq F] : SimpleGraph (Fin k × (Pt F ⊕ Ln F)) where
  Adj u v := u.1 = v.1 ∧ sadj2 u.2 v.2 = true
  symm := ⟨by
    rintro ⟨i, u⟩ ⟨j, v⟩ ⟨h1, h2⟩
    exact ⟨h1.symm, sadj2_symm h2⟩⟩
  loopless := ⟨by
    rintro ⟨i, u⟩ ⟨-, h⟩
    cases u <;> simp [sadj2] at h⟩

theorem sadj2_sides {s t : Pt F ⊕ Ln F} (h : sadj2 s t = true) :
    s.isLeft ≠ t.isLeft := by
  cases s <;> cases t <;> simp_all [sadj2]

theorem PG2_cliqueFree (k : ℕ) : (PG2 k F).CliqueFree 3 := by
  intro s hs
  obtain ⟨⟨i, ta⟩, ⟨j, tb⟩, ⟨l, tc⟩, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
  have e1 := sadj2_sides hab.2
  have e2 := sadj2_sides hac.2
  have e3 := sadj2_sides hbc.2
  revert e1 e2 e3
  generalize ta.isLeft = x
  generalize tb.isLeft = y
  generalize tc.isLeft = z
  cases x <;> cases y <;> cases z <;> simp

theorem PG2_noTwo (k : ℕ) : NoTwoCommonNeighbours (PG2 k F) := by
  rintro ⟨i, tx⟩ ⟨j, ty⟩ ⟨a, tu⟩ ⟨b, tv⟩ hxy huv ⟨e1, f1⟩ ⟨e2, f2⟩ ⟨e3, f3⟩ ⟨e4, f4⟩
  have hij : i = j := e1.trans e2.symm
  have hab : a = b := e1.symm.trans e3
  have hx : tx ≠ ty := fun h => hxy (Prod.ext hij h)
  have hu : tu ≠ tv := fun h => huv (Prod.ext hab h)
  cases tx with
  | inl P =>
    cases tu with
    | inl _ => simp [sadj2] at f1
    | inr L =>
      cases ty with
      | inr _ => simp [sadj2] at f2
      | inl Q =>
        cases tv with
        | inl _ => simp [sadj2] at f3
        | inr M =>
          simp only [sadj2] at f1 f2 f3 f4
          exact inc_pts P Q L M (fun h => hx (by rw [h])) (fun h => hu (by rw [h])) f1 f2 f3 f4
  | inr L =>
    cases tu with
    | inr _ => simp [sadj2] at f1
    | inl P =>
      cases ty with
      | inl _ => simp [sadj2] at f2
      | inr M =>
        cases tv with
        | inr _ => simp [sadj2] at f3
        | inl Q =>
          simp only [sadj2] at f1 f2 f3 f4
          exact inc_pts P Q L M (fun h => hu (by rw [h])) (fun h => hx (by rw [h])) f1 f3 f2 f4

def lineOf : Pt F → Option F → Ln F
  | .inl q, t => .inl (t, coord t q)
  | .inr j, some b => .inl (j, b)
  | .inr _, none => .inr ()

theorem inc_lineOf (P : Pt F) (t : Option F) : inc P (lineOf P t) = true := by
  rcases P with q | j <;> rcases t with _ | b <;> simp [inc, lineOf]

omit [DecidableEq F] in
theorem lineOf_inj (P : Pt F) : Function.Injective (lineOf P) := by
  rcases P with q | j <;> rintro (_ | b) (_ | b') h <;> simp_all [lineOf]

-- Partial plane bound over any finite field `F` of cardinality `q`.
theorem pg_part_le (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (k s m l n : ℕ) (hs : s ≤ Fintype.card F + 1) (hm : m ≤ Fintype.card F * Fintype.card F)
    (hl : l ≤ 1) (hn : k * N (Fintype.card F) + (m + s + s * Fintype.card F + l) ≤ n) :
    k * E (Fintype.card F) + (s * m + s * Fintype.card F + s * l) ≤ f n := by
  classical
  set q := Fintype.card F
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have hNpos : 0 < N q := by unfold N; positivity
    have hk : k = 0 := by
      rcases Nat.mul_eq_zero.mp (by omega : k * N q = 0) with hk | hN
      · exact hk
      · omega
    have hs0 : s = 0 := by omega
    have hm0 : m = 0 := by omega
    have hl0 : l = 0 := by omega
    subst hk hs0 hm0 hl0
    simp
  obtain ⟨P, -, hP⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (F × F))) (n := m) (by simpa [q] using hm)
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (Option F))) (n := s) (by simpa [q] using hs)
  obtain ⟨Lf, -, hLf⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset Unit)) (n := l) (by simpa using hl)
  let φ : (Fin k × (Pt F ⊕ Ln F) ⊕ (P ⊕ (A ⊕ (A × F ⊕ Lf)))) →
      Fin (k + 1) × (Pt F ⊕ Ln F) := fun v =>
    match v with
    | .inl (i, w) => (i.castSucc, w)
    | .inr (.inl qv) => (Fin.last k, .inl (.inl qv.1))
    | .inr (.inr (.inl a)) => (Fin.last k, .inl (.inr a.1))
    | .inr (.inr (.inr (.inl (a, b)))) => (Fin.last k, .inr (.inl (a.1, b)))
    | .inr (.inr (.inr (.inr _))) => (Fin.last k, .inr (.inr ()))
  have hφ : Function.Injective φ := by
    have hne : ∀ i : Fin k, i.castSucc ≠ Fin.last k := fun i => (Fin.castSucc_lt_last i).ne
    rintro (⟨i, w⟩ | qv | a | ⟨a, b⟩ | u) (⟨j, w'⟩ | qv' | a' | ⟨a', b'⟩ | u') h <;>
      simp only [φ, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false,
        true_and, Fin.castSucc_inj] at h
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := h; rfl)
      | exact absurd h.1 (hne _)
      | exact absurd h.1.symm (hne _)
      | (obtain ⟨ha, rfl⟩ := h; rw [Subtype.ext ha])
      | rw [Subtype.ext h]
      | rw [Subtype.ext (Subsingleton.elim u.1 u'.1)]
  let Fe : (Fin k × (Pt F × Option F) ⊕ (P × A ⊕ (A × F ⊕ A × Lf))) →
      Sym2 (Fin k × (Pt F ⊕ Ln F) ⊕ (P ⊕ (A ⊕ (A × F ⊕ Lf)))) := fun e =>
    match e with
    | .inl (i, Q, t) => s(.inl (i, .inl Q), .inl (i, .inr (lineOf Q t)))
    | .inr (.inl (qv, a)) => s(.inr (.inl qv), .inr (.inr (.inr (.inl (a, coord a.1 qv.1)))))
    | .inr (.inr (.inl (a, b))) => s(.inr (.inr (.inl a)), .inr (.inr (.inr (.inl (a, b)))))
    | .inr (.inr (.inr (a, u))) => s(.inr (.inr (.inl a)), .inr (.inr (.inr (.inr u))))
  have hF : Function.Injective Fe := by
    rintro (⟨i, Q, t⟩ | ⟨qv, a⟩ | ⟨a, b⟩ | ⟨a, u⟩) (⟨j, Q', t'⟩ | ⟨qv', a'⟩ | ⟨a', b'⟩ | ⟨a', u'⟩) h <;>
      simp only [Fe, Sym2.eq_iff, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        and_false, false_and, or_false] at h
    · obtain ⟨⟨rfl, rfl⟩, -, ht⟩ := h
      rw [lineOf_inj _ ht]
    · obtain ⟨rfl, rfl, -⟩ := h; rfl
    · obtain ⟨rfl, -, rfl⟩ := h; rfl
    · obtain ⟨rfl, rfl⟩ := h; rfl
  have hE : ∀ e, Fe e ∈ ((PG2 (k + 1) F).comap φ).edgeSet := by
    rintro (⟨i, Q, t⟩ | ⟨qv, a⟩ | ⟨a, b⟩ | ⟨a, u⟩)
    · simp [Fe, φ, PG2, sadj2, inc_lineOf]
    · simp [Fe, φ, PG2, sadj2, inc]
    · simp [Fe, φ, PG2, sadj2, inc]
    · simp [Fe, φ, PG2, sadj2, inc]
  have hcard : Fintype.card (Fin k × (Pt F ⊕ Ln F) ⊕ (P ⊕ (A ⊕ (A × F ⊕ Lf)))) ≤ n := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_option, Fintype.card_coe, Fintype.card_unit, hP, hA, hLf]
    refine le_of_eq_of_le ?_ hn
    unfold N
    ring
  have := transport_le ((PG2 (k + 1) F).comap φ)
    (comap_cliqueFree φ hφ _ (PG2_cliqueFree (k + 1)))
    (comap_noTwo φ hφ _ (PG2_noTwo (k + 1))) hn0 hcard Fe hF hE
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_option, Fintype.card_coe, hP, hA, hLf] at this
  refine le_of_eq_of_le ?_ this
  unfold E
  ring

-- Partial-grid deletion bound over any finite field `F` of cardinality `q`.
theorem pg_grid_le (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (k a b t iv ih li n : ℕ)
    (ha : a ≤ Fintype.card F) (hb : b ≤ Fintype.card F) (ht : t ≤ a * b)
    (hiv : iv ≤ 1) (hih : ih ≤ 1) (hli : li ≤ 1)
    (hn : k * N (Fintype.card F) + (N (Fintype.card F) - (a + b + t + iv + ih + li)) ≤ n) :
    let q := Fintype.card F
    k * E q + ((q - a) * q + (q - b) * q + (q * q - t) * (q - 1) +
      (1 - iv) * (q - a) + (1 - ih) * (q - b) + (q - 1) * q +
      (1 - li) * (q + 1 - iv - ih)) ≤ f n := by
  classical
  intro q
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqpos : 0 < q := by omega
  have hNpos : 0 < N q := by unfold N; positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exfalso
    have hmul_ab : a * b ≤ q * q := Nat.mul_le_mul ha hb
    have hq_sq : 4 ≤ q * q := Nat.mul_le_mul hq2 hq2
    have hN_eq : N q = 2 * (q * q) + 2 * q + 2 := by unfold N; ring
    have hbound : a + b + t + iv + ih + li < N q := by omega
    change k * N q + (N q - (a + b + t + iv + ih + li)) ≤ 0 at hn
    omega
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset F)) (n := a) (by simpa [q] using ha)
  obtain ⟨B, -, hB⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset F)) (n := b) (by simpa [q] using hb)
  obtain ⟨T, hTAB, hT⟩ := Finset.exists_subset_card_eq
    (s := A ×ˢ B) (n := t) (by rw [card_product, hA, hB]; exact ht)
  let ivSet : Finset (Option F) := if iv = 1 then {none} else ∅
  let ihSet : Finset (Option F) := if ih = 1 then {some (0 : F)} else ∅
  have hI_disj : Disjoint ivSet ihSet := by
    by_cases hv : iv = 1 <;> by_cases hh : ih = 1 <;> simp [ivSet, ihSet, hv, hh]
  have hI_sub : ivSet ∪ ihSet ⊆ (univ : Finset (Option F)) := subset_univ _
  let I : Finset (Option F) := univ \ (ivSet ∪ ihSet)
  have hI_card : #I = q + 1 - iv - ih := by
    rw [card_sdiff_of_subset hI_sub, card_union_of_disjoint hI_disj]
    have h1 : #ivSet = iv := by
      by_cases hv : iv = 1
      · simp [ivSet, hv]
      · have : iv = 0 := by omega
        simp [ivSet, this]
    have h2 : #ihSet = ih := by
      by_cases hh : ih = 1
      · simp [ihSet, hh]
      · have : ih = 0 := by omega
        simp [ihSet, this]
    simp only [card_univ, Fintype.card_option, h1, h2, q]
    omega
  let P : Finset (F × F) := univ \ T
  have hP_card : #P = q * q - t := by
    rw [card_sdiff_of_subset (subset_univ _), hT]; simp [q]
  let LV : Finset F := univ \ A
  have hLV_card : #LV = q - a := by
    rw [card_sdiff_of_subset (subset_univ _), hA]; simp [q]
  let LH : Finset F := univ \ B
  have hLH_card : #LH = q - b := by
    rw [card_sdiff_of_subset (subset_univ _), hB]; simp [q]
  let NZ : Finset F := univ.erase 0
  have hNZ_card : #NZ = q - 1 := by simp [NZ, q]
  let LO : Finset (F × F) := NZ ×ˢ univ
  have hLO_card : #LO = (q - 1) * q := by
    rw [card_product, hNZ_card]; simp [q]
  let IV : Finset Unit := if iv = 1 then ∅ else {()}
  have hIV_card : #IV = 1 - iv := by
    by_cases hv : iv = 1
    · simp [IV, hv]
    · have : iv = 0 := by omega
      simp [IV, this]
  let IH : Finset Unit := if ih = 1 then ∅ else {()}
  have hIH_card : #IH = 1 - ih := by
    by_cases hh : ih = 1
    · simp [IH, hh]
    · have : ih = 0 := by omega
      simp [IH, this]
  let LI : Finset Unit := if li = 1 then ∅ else {()}
  have hLI_card : #LI = 1 - li := by
    by_cases hl : li = 1
    · simp [LI, hl]
    · have : li = 0 := by omega
      simp [LI, this]
  have hmem_P_of_LV : ∀ x : LV, ∀ y : F, (x.1, y) ∈ P := by
    intro x y
    simp only [P, mem_sdiff, mem_univ, true_and]
    intro hmem
    have hxA : x.1 ∈ A := (mem_product.mp (hTAB hmem)).1
    exact (mem_sdiff.mp x.2).2 hxA
  have hmem_P_of_LH : ∀ y : LH, ∀ x : F, (x, y.1) ∈ P := by
    intro y x
    simp only [P, mem_sdiff, mem_univ, true_and]
    intro hmem
    have hyB : y.1 ∈ B := (mem_product.mp (hTAB hmem)).2
    exact (mem_sdiff.mp y.2).2 hyB
  have hmem_I_none : ∀ _ : IV, (none : Option F) ∈ I := by
    intro u
    have hv : iv ≠ 1 := fun h => by
      have hu := u.2; simp only [IV, h, ↓reduceIte, notMem_empty] at hu
    dsimp only [I]
    rw [mem_sdiff, mem_union]
    refine ⟨mem_univ _, not_or.mpr ⟨?_, ?_⟩⟩
    · dsimp only [ivSet]; rw [if_neg hv]; exact notMem_empty _
    · dsimp only [ihSet]
      by_cases hh : ih = 1
      · rw [if_pos hh, mem_singleton]; intro c; exact nomatch c
      · rw [if_neg hh]; exact notMem_empty _
  have hmem_I_zero : ∀ _ : IH, (some (0 : F)) ∈ I := by
    intro u
    have hh : ih ≠ 1 := fun h => by
      have hu := u.2; simp only [IH, h, ↓reduceIte, notMem_empty] at hu
    dsimp only [I]
    rw [mem_sdiff, mem_union]
    refine ⟨mem_univ _, not_or.mpr ⟨?_, ?_⟩⟩
    · dsimp only [ivSet]
      by_cases hv : iv = 1
      · rw [if_pos hv, mem_singleton]; intro c; exact nomatch c
      · rw [if_neg hv]; exact notMem_empty _
    · dsimp only [ihSet]; rw [if_neg hh]; exact notMem_empty _
  have hmem_I_nz : ∀ m : NZ, some m.1 ∈ I := by
    intro m
    have hm0 : m.1 ≠ 0 := (mem_erase.mp m.2).1
    dsimp only [I]
    rw [mem_sdiff, mem_union]
    refine ⟨mem_univ _, not_or.mpr ⟨?_, ?_⟩⟩
    · dsimp only [ivSet]
      by_cases hv : iv = 1
      · rw [if_pos hv, mem_singleton]; intro c; exact nomatch c
      · rw [if_neg hv]; exact notMem_empty _
    · dsimp only [ihSet]
      by_cases hh : ih = 1
      · rw [if_pos hh, mem_singleton]; exact fun h => hm0 (Option.some.inj h)
      · rw [if_neg hh]; exact notMem_empty _
  have hmem_LO : ∀ m : NZ, ∀ c : F, (m.1, c) ∈ LO := by
    intro m c
    simp [LO, m.2]
  have hLO_ne : ∀ mc : LO, mc.1.1 ≠ 0 := by
    intro mc
    exact (mem_erase.mp (mem_product.mp mc.2).1).1
  let V := Fin k × (Pt F ⊕ Ln F) ⊕ (P ⊕ (I ⊕ (LV ⊕ (LH ⊕ (LO ⊕ LI)))))
  let φ : V → Fin (k + 1) × (Pt F ⊕ Ln F) := fun v =>
    match v with
    | .inl (i, w) => (i.castSucc, w)
    | .inr (.inl p) => (Fin.last k, .inl (.inl p.1))
    | .inr (.inr (.inl j)) => (Fin.last k, .inl (.inr j.1))
    | .inr (.inr (.inr (.inl x))) => (Fin.last k, .inr (.inl (none, x.1)))
    | .inr (.inr (.inr (.inr (.inl y)))) => (Fin.last k, .inr (.inl (some 0, y.1)))
    | .inr (.inr (.inr (.inr (.inr (.inl mc))))) => (Fin.last k, .inr (.inl (some mc.1.1, mc.1.2)))
    | .inr (.inr (.inr (.inr (.inr (.inr _))))) => (Fin.last k, .inr (.inr ()))
  have hφ : Function.Injective φ := by
    have hne : ∀ i : Fin k, i.castSucc ≠ Fin.last k := fun i => (Fin.castSucc_lt_last i).ne
    rintro (⟨i, w⟩ | p | j | x | y | mc | u) (⟨i', w'⟩ | p' | j' | x' | y' | mc' | u') h
    all_goals simp only [φ, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      and_false, false_and, true_and, Fin.castSucc_inj, Option.some.injEq] at h
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := h; rfl)
      | exact absurd h.1 (hne _)
      | exact absurd h.1.symm (hne _)
      | (rw [Subtype.ext h])
      | (rw [Subtype.ext (Prod.ext h.1 h.2)])
      | (exact absurd h.1 (hLO_ne _).symm)
      | (exact absurd h.1 (hLO_ne _))
      | (rw [Subtype.ext (Subsingleton.elim u.1 u'.1)])
  let Ed := Fin k × (Pt F × Option F) ⊕
    ((LV × F) ⊕ ((LH × F) ⊕ ((P × NZ) ⊕ ((IV × LV) ⊕ ((IH × LH) ⊕ (LO ⊕ (LI × I)))))))
  let Fe : Ed → Sym2 V := fun e =>
    match e with
    | .inl (i, Q, s) => s(.inl (i, .inl Q), .inl (i, .inr (lineOf Q s)))
    | .inr (.inl (x, y)) => s(.inr (.inl ⟨(x.1, y), hmem_P_of_LV x y⟩), .inr (.inr (.inr (.inl x))))
    | .inr (.inr (.inl (y, x))) => s(.inr (.inl ⟨(x, y.1), hmem_P_of_LH y x⟩), .inr (.inr (.inr (.inr (.inl y)))))
    | .inr (.inr (.inr (.inl (p, m)))) =>
        s(.inr (.inl p), .inr (.inr (.inr (.inr (.inr (.inl ⟨(m.1, coord (some m.1) p.1), hmem_LO m _⟩))))))
    | .inr (.inr (.inr (.inr (.inl (u, x))))) =>
        s(.inr (.inr (.inl ⟨none, hmem_I_none u⟩)), .inr (.inr (.inr (.inl x))))
    | .inr (.inr (.inr (.inr (.inr (.inl (u, y)))))) =>
        s(.inr (.inr (.inl ⟨some 0, hmem_I_zero u⟩)), .inr (.inr (.inr (.inr (.inl y)))))
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl mc)))))) =>
        s(.inr (.inr (.inl ⟨some mc.1.1, hmem_I_nz ⟨mc.1.1, (mem_product.mp mc.2).1⟩⟩)),
          .inr (.inr (.inr (.inr (.inr (.inl mc))))))
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (u, j))))))) =>
        s(.inr (.inr (.inl j)), .inr (.inr (.inr (.inr (.inr (.inr u))))))
  have hF : Function.Injective Fe := by
    rintro (⟨i, Q, s⟩ | ⟨x, y⟩ | ⟨y, x⟩ | ⟨p, m⟩ | ⟨u, x⟩ | ⟨u, y⟩ | mc | ⟨u, j⟩)
           (⟨i', Q', s'⟩ | ⟨x', y'⟩ | ⟨y', x'⟩ | ⟨p', m'⟩ | ⟨u', x'⟩ | ⟨u', y'⟩ | mc' | ⟨u', j'⟩) h <;>
      dsimp only [Fe] at h <;>
      rw [Sym2.eq_iff] at h <;>
      simp only [V, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
        Subtype.mk.injEq, reduceCtorEq, and_false, false_and, or_false] at h
    · obtain ⟨⟨rfl, rfl⟩, ⟨-, hL⟩⟩ := h
      exact congrArg Sum.inl (Prod.ext rfl (Prod.ext rfl (lineOf_inj _ hL)))
    · obtain ⟨⟨hx, rfl⟩, -⟩ := h; rw [Subtype.ext hx]
    · obtain ⟨⟨rfl, hy⟩, -⟩ := h; rw [Subtype.ext hy]
    · obtain ⟨rfl, hm, -⟩ := h; rw [Subtype.ext hm]
    · obtain ⟨-, rfl⟩ := h; rw [Subsingleton.elim u u']
    · obtain ⟨-, rfl⟩ := h; rw [Subsingleton.elim u u']
    · obtain ⟨-, rfl⟩ := h; rfl
    · obtain ⟨rfl, hu⟩ := h; rw [Subsingleton.elim u u']
  have hE : ∀ e, Fe e ∈ ((PG2 (k + 1) F).comap φ).edgeSet := by
    rintro (⟨i, Q, s⟩ | ⟨x, y⟩ | ⟨y, x⟩ | ⟨p, m⟩ | ⟨u, x⟩ | ⟨u, y⟩ | mc | ⟨u, j⟩)
    · simp only [Fe, φ, PG2, mem_edgeSet, comap_adj, sadj2, inc_lineOf, and_self]
    · simp only [Fe, φ, PG2, mem_edgeSet, comap_adj, sadj2, inc, coord, decide_true, and_self]
    · simp only [Fe, φ, PG2, mem_edgeSet, comap_adj, sadj2, inc, coord, zero_mul, sub_zero,
        decide_true, and_self]
    · simp only [Fe, φ, PG2, mem_edgeSet, comap_adj, sadj2, inc, decide_true, and_self]
    · simp only [Fe, φ, PG2, mem_edgeSet, comap_adj, sadj2, inc, decide_true, and_self]
    · simp only [Fe, φ, PG2, mem_edgeSet, comap_adj, sadj2, inc, decide_true, and_self]
    · simp only [Fe, φ, PG2, mem_edgeSet, comap_adj, sadj2, inc, decide_true, and_self]
    · simp only [Fe, φ, PG2, mem_edgeSet, comap_adj, sadj2, inc, and_self]
  have hcard : Fintype.card V ≤ n := by
    simp only [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_option, Fintype.card_coe, Fintype.card_unit,
      hP_card, hI_card, hLV_card, hLH_card, hLO_card, hLI_card]
    change k * (q * q + (q + 1) + ((q + 1) * q + 1)) +
      (q * q - t + (q + 1 - iv - ih + (q - a + (q - b + ((q - 1) * q + (1 - li)))))) ≤ n
    have hmul_ab : a * b ≤ q * q := Nat.mul_le_mul ha hb
    have hq_dist : (q - 1) * q = q * q - q := by
      rw [Nat.sub_mul, one_mul]
    have hN_eq : N q = 2 * (q * q) + 2 * q + 2 := by unfold N; ring
    have hsum : q * q - t + (q + 1 - iv - ih + (q - a + (q - b + ((q - 1) * q + (1 - li))))) =
        N q - (a + b + t + iv + ih + li) := by
      rw [hq_dist, hN_eq]
      have : q ≤ q * q := Nat.le_mul_self q
      omega
    have hsum2 : k * (q * q + (q + 1) + ((q + 1) * q + 1)) = k * N q := by
      unfold N; ring
    rw [hsum, hsum2]; exact hn
  have hres := transport_le ((PG2 (k + 1) F).comap φ)
    (comap_cliqueFree φ hφ _ (PG2_cliqueFree (k + 1)))
    (comap_noTwo φ hφ _ (PG2_noTwo (k + 1))) hn0 hcard Fe hF hE
  simp only [Ed, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_option, Fintype.card_coe,
    hP_card, hI_card, hLV_card, hLH_card, hNZ_card, hLO_card, hLI_card, hIV_card, hIH_card] at hres
  refine le_of_eq_of_le ?_ hres
  change k * E q + ((q - a) * q + (q - b) * q + (q * q - t) * (q - 1) +
      (1 - iv) * (q - a) + (1 - ih) * (q - b) + (q - 1) * q +
      (1 - li) * (q + 1 - iv - ih)) =
    k * ((q * q + (q + 1)) * (q + 1)) +
      ((q - a) * q + ((q - b) * q + ((q * q - t) * (q - 1) +
        ((1 - iv) * (q - a) + ((1 - ih) * (q - b) +
          ((q - 1) * q + (1 - li) * (q + 1 - iv - ih)))))))
  unfold E
  ring

end FiniteFieldPG

theorem candB_pp_le (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n k r s : ℕ) (hs : s ≤ Fintype.card F + 1) (hkr : k * N (Fintype.card F) + r ≤ n) :
    k * E (Fintype.card F) + candB (Fintype.card F) r s ≤ f n := by
  set q := Fintype.card F
  unfold candB
  split_ifs with hfit
  · have hmin := min_le_left (r - 1 - s * (q + 1)) (q * q)
    have e : s * (q + 1) = s * q + s := by ring
    have hle : k * N q + (min (r - 1 - s * (q + 1)) (q * q) + s + s * q + 1) ≤ n := by omega
    have := pg_part_le F k s (min (r - 1 - s * (q + 1)) (q * q)) 1 n hs (min_le_right _ _) le_rfl hle
    refine le_of_eq_of_le ?_ this
    ring
  · have hle : k * N q + (0 + 0 + 0 * q + 0) ≤ n := by omega
    have := pg_part_le F k 0 0 0 n (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hle
    simpa [q] using this

theorem part3_pp_le (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) :
    E (Fintype.card F) * (n / N (Fintype.card F)) + part3 (Fintype.card F) (n % N (Fintype.card F)) ≤ f n := by
  set q := Fintype.card F
  have hN : N q = 2 * (q * q) + 2 * q + 2 := by unfold N; ring
  have hNpos : 0 < N q := by omega
  have hr : n % N q < N q := Nat.mod_lt _ hNpos
  have hkr : n / N q * N q + n % N q ≤ n := by
    rw [mul_comm]; exact (Nat.div_add_mod n (N q)).le
  have hs : (n % N q + q) / (2 * (q + 1)) + 1 ≤ q + 1 := by
    have : (n % N q + q) / (2 * (q + 1)) < q + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have e : (q + 1) * (2 * (q + 1)) = 2 * (q * q) + 4 * q + 2 := by ring
      omega
    omega
  have h1 := candB_pp_le F n (n / N q) (n % N q) ((n % N q + q) / (2 * (q + 1))) (by omega) hkr
  have h2 := candB_pp_le F n (n / N q) (n % N q) ((n % N q + q) / (2 * (q + 1)) + 1) hs hkr
  unfold part3
  rcases le_total (candB q (n % N q) ((n % N q + q) / (2 * (q + 1))))
    (candB q (n % N q) ((n % N q + q) / (2 * (q + 1)) + 1)) with h | h
  · rw [max_eq_right h, mul_comm]; exact h2
  · rw [max_eq_left h, mul_comm]; exact h1

theorem gridEdges_pp_le (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n k d a b t iv ih li : ℕ) (hkr : k * N (Fintype.card F) + (N (Fintype.card F) - d) ≤ n) :
    k * E (Fintype.card F) + gridEdges (Fintype.card F) d a b t iv ih li ≤ f n := by
  set q := Fintype.card F
  unfold gridEdges
  split_ifs with hcond
  · obtain ⟨ha, hb, ht, hiv, hih, hli, hsum⟩ := hcond
    exact pg_grid_le F k a b t iv ih li n ha hb ht hiv hih hli (by rw [hsum]; exact hkr)
  · have hle : k * N q + (0 + 0 + 0 * q + 0) ≤ n := by omega
    have := pg_part_le F k 0 0 0 n (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hle
    simpa [q] using this

theorem gridFor_pp_le (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n k d iv ih li : ℕ) (hkr : k * N (Fintype.card F) + (N (Fintype.card F) - d) ≤ n) :
    k * E (Fintype.card F) + gridFor (Fintype.card F) d iv ih li ≤ f n := by
  set q := Fintype.card F
  have hzero : k * E q + 0 ≤ f n := by
    have hle : k * N q + (0 + 0 + 0 * q + 0) ≤ n := by omega
    have := pg_part_le F k 0 0 0 n (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hle
    simpa [q] using this
  change k * E q + gridFor q d iv ih li ≤ f n
  unfold gridFor
  by_cases hlt : d < iv + ih + li
  · rw [if_pos hlt]; exact hzero
  · rw [if_neg hlt]
    dsimp only
    have htryAB : ∀ a b, k * E q + (if a + b ≤ d - iv - ih - li then
        gridEdges q d a b (d - iv - ih - li - a - b) iv ih li else 0) ≤ f n := by
      intro a b
      by_cases hab : a + b ≤ d - iv - ih - li
      · rw [if_pos hab]; exact gridEdges_pp_le F n k d a b _ iv ih li hkr
      · rw [if_neg hab]; exact hzero
    have htryA : ∀ a, k * E q + (if a = 0 then 0 else
        max (if a + (d - iv - ih - li) / (a + 1) ≤ d - iv - ih - li then
              gridEdges q d a ((d - iv - ih - li) / (a + 1))
                (d - iv - ih - li - a - (d - iv - ih - li) / (a + 1)) iv ih li else 0)
            (if a + ((d - iv - ih - li) / (a + 1) + 1) ≤ d - iv - ih - li then
              gridEdges q d a ((d - iv - ih - li) / (a + 1) + 1)
                (d - iv - ih - li - a - ((d - iv - ih - li) / (a + 1) + 1)) iv ih li else 0)) ≤ f n := by
      intro a
      by_cases ha0 : a = 0
      · rw [if_pos ha0]; exact hzero
      · rw [if_neg ha0, ← Nat.add_max_add_left]
        exact max_le (htryAB a _) (htryAB a _)
    rw [← Nat.add_max_add_left, ← Nat.add_max_add_left]
    exact max_le (htryA _) (max_le (htryA _) (htryA _))

theorem fastGrid_pp_le (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n k d : ℕ) (hd : d ≤ N (Fintype.card F)) (hkr : k * N (Fintype.card F) + (N (Fintype.card F) - d) ≤ n) :
    k * E (Fintype.card F) + fastGrid (Fintype.card F) d ≤ f n := by
  set q := Fintype.card F
  have hzero : k * E q + 0 ≤ f n := by
    have hle : k * N q + (0 + 0 + 0 * q + 0) ≤ n := by omega
    have := pg_part_le F k 0 0 0 n (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hle
    simpa [q] using this
  change k * E q + fastGrid q d ≤ f n
  unfold fastGrid
  by_cases hd0 : d = 0
  · rw [if_pos hd0]
    subst hd0
    have hle : (k + 1) * N q + (0 + 0 + 0 * q + 0) ≤ n := by
      have : (k + 1) * N q = k * N q + N q := by ring
      omega
    have := pg_part_le F (k + 1) 0 0 0 n (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hle
    simp only [Nat.add_mul, one_mul, zero_mul, Nat.add_zero] at this
    refine le_of_eq_of_le ?_ this
    ring
  · rw [if_neg hd0]
    by_cases hdbig : 6 * q + 6 < d
    · rw [if_pos hdbig]; exact hzero
    · rw [if_neg hdbig]
      dsimp only
      have hs1 : k * E q + (if 1 ≤ d ∧ d ≤ q + 1 then gridEdges q d 0 (d - 1) 0 0 1 0 else 0) ≤ f n := by
        by_cases h1 : 1 ≤ d ∧ d ≤ q + 1
        · rw [if_pos h1]; exact gridEdges_pp_le F n k d 0 (d - 1) 0 0 1 0 hkr
        · rw [if_neg h1]; exact hzero
      have hs2 : k * E q + (if d = q + 2 then gridEdges q d 0 q 0 0 1 1 else 0) ≤ f n := by
        by_cases h2 : d = q + 2
        · rw [if_pos h2]; exact gridEdges_pp_le F n k d 0 q 0 0 1 1 hkr
        · rw [if_neg h2]; exact hzero
      have hg1 : k * E q + gridFor q d 0 1 0 ≤ f n := gridFor_pp_le F n k d 0 1 0 hkr
      have hg2 : k * E q + gridFor q d 1 1 0 ≤ f n := gridFor_pp_le F n k d 1 1 0 hkr
      have hg3 : k * E q + gridFor q d 1 1 1 ≤ f n := gridFor_pp_le F n k d 1 1 1 hkr
      rw [← Nat.add_max_add_left, ← Nat.add_max_add_left, ← Nat.add_max_add_left, ← Nat.add_max_add_left]
      exact max_le (max_le hs1 hs2) (max_le hg1 (max_le hg2 hg3))

theorem blkPP_le (q n : ℕ) (hq : ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e = q) :
    blkPP q n ≤ f n := by
  classical
  obtain ⟨p, e, hp, he, rfl⟩ := hq
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero e := ⟨he.ne'⟩
  haveI : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p e) = p ^ e := by
    simpa [Nat.card_eq_fintype_card] using GaloisField.card p e he.ne'
  have hge2 : 2 ≤ p ^ e := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  unfold blkPP
  rw [if_pos hge2]
  dsimp only
  have hNpos : 0 < N (p ^ e) := by unfold N; positivity
  by_cases hr0 : n % N (p ^ e) = 0
  · rw [if_pos hr0, Nat.add_zero]
    have hkr : n / N (p ^ e) * N (p ^ e) + (0 + 0 + 0 * p ^ e + 0) ≤ n := by
      have hdm := Nat.div_add_mod n (N (p ^ e))
      rw [hr0, Nat.add_zero, mul_comm] at hdm
      omega
    have := pg_part_le (GaloisField p e) (n / N (p ^ e)) 0 0 0 n
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (by rwa [hcard])
    rw [hcard] at this
    simpa [mul_comm] using this
  · rw [if_neg hr0, ← Nat.add_max_add_left]
    refine max_le ?_ ?_
    · have := part3_pp_le (GaloisField p e) n
      rwa [hcard] at this
    · have hmod_lt : n % N (p ^ e) < N (p ^ e) := Nat.mod_lt _ hNpos
      have hkr : n / N (p ^ e) * N (p ^ e) + (N (p ^ e) - (N (p ^ e) - n % N (p ^ e))) ≤ n := by
        have hdm := Nat.div_add_mod n (N (p ^ e))
        rw [mul_comm] at hdm
        omega
      have := fastGrid_pp_le (GaloisField p e) n (n / N (p ^ e)) (N (p ^ e) - n % N (p ^ e))
        (by rw [hcard]; omega) (by rwa [hcard])
      rw [hcard] at this
      rwa [mul_comm]

theorem extraPrimes_prime : ∀ p ∈ extraPrimes, Nat.Prime p := by
  decide

theorem primePows_valid : ∀ pe ∈ primePows, pe.1.Prime ∧ 0 < pe.2 := by
  decide

theorem qList_valid : ∀ q ∈ qList, ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e = q := by
  intro q hq
  simp only [qList, List.mem_append, List.mem_map] at hq
  rcases hq with ((h7 | h8) | hex) | ⟨⟨p, e⟩, hpe, rfl⟩
  · exact ⟨q, 1, SqueezeBench.ExGirthFive.Lower.V007.primes_prime q h7, by decide, pow_one q⟩
  · exact ⟨q, 1, SqueezeBench.ExGirthFive.Lower.V008.primes_prime q h8, by decide, pow_one q⟩
  · exact ⟨q, 1, extraPrimes_prime q hex, by decide, pow_one q⟩
  · exact ⟨p, e, (primePows_valid (p, e) hpe).1, (primePows_valid (p, e) hpe).2, rfl⟩

theorem blocksPP_valid : SqueezeBench.LowerBoundHolds SqueezeBench.ExGirthFive.f blocksPP := by
  intro n
  have h : ∀ l : List ℕ, (∀ q ∈ l, ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e = q) →
      (l.map fun q => blkPP q n).foldr max 0 ≤ f n := by
    intro l hl
    induction l with
    | nil => exact Nat.zero_le _
    | cons c t ih =>
        exact max_le (blkPP_le c n (hl c (by simp))) (ih fun q hq => hl q (by simp [hq]))
  exact h qList qList_valid

theorem valid : SqueezeBench.LowerBoundHolds SqueezeBench.ExGirthFive.f record :=
  SqueezeBench.maxWith_valid SqueezeBench.ExGirthFive.Lower.V012.valid blocksPP_valid

theorem improves : SqueezeBench.ImprovesLower SqueezeBench.ExGirthFive.Lower.V012.record record :=
  SqueezeBench.maxWith_improves

theorem strict :
    SqueezeBench.StrictlyImprovesLower SqueezeBench.ExGirthFive.nMin
      SqueezeBench.ExGirthFive.Lower.V012.record record :=
  SqueezeBench.maxWith_strict (nMin := SqueezeBench.ExGirthFive.nMin) (n₀ := 88)
    (by decide) (by decide +kernel)

end SqueezeBench.ExGirthFive.Lower.V013
