import SqueezeBench.Problems.CapSet.Records.Lower.V006.Def
import SqueezeBench.Problems.CapSet.Records.Lower.V005.Proof

/-! Record V006 for CapSet, lower direction, by jawfish5-gif, with AI assistance from Grok Bot (Newton): the three obligations.
Keep the statements as written; they are copied from
`Challenges/CapSet/Lower/V006.lean`. -/

namespace SqueezeBench.CapSet.Lower.V006

open SqueezeBench SqueezeBench.CapSet SqueezeBench.CapSet.Lower.V005 Finset

-- ## Recursive admissibility and Tyrrell's Lemma 2.9 (two-level extended product).

section Recursive

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

structure RecAdmissible {m : ℕ} (S : Finset (Fin m → Fin 3)) : Prop where
  adm : Admissible S
  hasZero : ∀ s ∈ S, ∃ k, s k = 0
  recPair : ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
    (∃ k, s k = 0 ∧ t k = 0) ∨
    ((∃ i, (s i = 0 ∧ t i = 1) ∨ (s i = 1 ∧ t i = 0)) ∧
     (∃ j, (s j = 0 ∧ t j = 2) ∨ (s j = 2 ∧ t j = 0)))

def recColl {m : ℕ} (A : Fin 3 → Finset G) (S : Finset (Fin m → Fin 3)) :
    Fin 3 → Finset (Fin m → G)
  | 0 => ext A S
  | 1 => piece A (fun _ => 1)
  | 2 => piece A (fun _ => 2)

omit [DecidableEq G] in
theorem isCap_piece_const {m : ℕ} {A : Fin 3 → Finset G} {v : Fin 3} (hcap : IsCap (A v)) :
    IsCap (piece A (fun _ : Fin m => v)) := by
  intro x hx y hy z hz hsum
  funext j
  exact hcap (x j) (mem_piece.mp hx j) (y j) (mem_piece.mp hy j) (z j) (mem_piece.mp hz j)
    (by simpa using congrFun hsum j)

-- Tyrrell's Lemma 2.9: a recursively admissible set lifts an extendable collection from G to G^m.
theorem Extendable.lift {m : ℕ} {A : Fin 3 → Finset G} {S : Finset (Fin m → Fin 3)}
    (hA : Extendable A) (hS : RecAdmissible S) : Extendable (recColl A S) where
  cap := by
    intro i
    fin_cases i
    · exact isCap_ext hA hS.adm
    · exact isCap_piece_const (hA.cap 1)
    · exact isCap_piece_const (hA.cap 2)
  e1 := by
    intro x hx y hy z hz hsum
    obtain ⟨s, hs, hxs⟩ := mem_ext.mp hx
    obtain ⟨t, ht, hyt⟩ := mem_ext.mp hy
    have hj : ∀ j, x j + y j + z j = 0 := fun j => by simpa using congrFun hsum j
    rw [Finset.mem_union] at hz
    by_cases hst : s = t
    · subst hst
      obtain ⟨k, hk⟩ := hS.hasZero s hs
      rcases hz with hz | hz
      · exact hA.e1' (mem_of_eq (hxs k) hk) (mem_of_eq (hyt k) hk) (by decide : (1 : Fin 3) ≠ 0)
          (mem_piece.mp hz k) (hj k)
      · exact hA.e1' (mem_of_eq (hxs k) hk) (mem_of_eq (hyt k) hk) (by decide : (2 : Fin 3) ≠ 0)
          (mem_piece.mp hz k) (hj k)
    · rcases hS.recPair s hs t ht hst with ⟨k, hk1, hk2⟩ | ⟨⟨i, hi⟩, ⟨j, hj2⟩⟩
      · rcases hz with hz | hz
        · exact hA.e1' (mem_of_eq (hxs k) hk1) (mem_of_eq (hyt k) hk2) (by decide : (1 : Fin 3) ≠ 0)
            (mem_piece.mp hz k) (hj k)
        · exact hA.e1' (mem_of_eq (hxs k) hk1) (mem_of_eq (hyt k) hk2) (by decide : (2 : Fin 3) ≠ 0)
            (mem_piece.mp hz k) (hj k)
      · rcases hz with hz | hz
        · rcases hj2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hA.e2' (by decide) (by decide) (by decide)
              (mem_of_eq (hxs j) h1) (h2 ▸ hyt j : y j ∈ A 2) (mem_piece.mp hz j) (hj j)
          · exact hA.e2' (by decide) (by decide) (by decide)
              (h1 ▸ hxs j : x j ∈ A 2) (mem_of_eq (hyt j) h2) (mem_piece.mp hz j) (hj j)
        · rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hA.e2' (by decide) (by decide) (by decide)
              (mem_of_eq (hxs i) h1) (h2 ▸ hyt i : y i ∈ A 1) (mem_piece.mp hz i) (hj i)
          · exact hA.e2' (by decide) (by decide) (by decide)
              (h1 ▸ hxs i : x i ∈ A 1) (mem_of_eq (hyt i) h2) (mem_piece.mp hz i) (hj i)
  e2 := by
    intro x hx y hy z hz hsum
    obtain ⟨s, hs, hxs⟩ := mem_ext.mp hx
    obtain ⟨k, hk⟩ := hS.hasZero s hs
    exact hA.e2 (x k) (mem_of_eq (hxs k) hk) (y k) (mem_piece.mp hy k) (z k) (mem_piece.mp hz k)
      (by simpa using congrFun hsum k)

end Recursive

-- `Sm m = I(m, m-1)` is recursively admissible.
theorem Sm_recAdmissible (m : ℕ) : RecAdmissible (Sm m) where
  adm := Sm_admissible m
  hasZero := by
    intro s hs
    rw [Sm, Finset.mem_image] at hs
    obtain ⟨r, -, rfl⟩ := hs
    exact ⟨r, tri_self r⟩
  recPair := by
    intro s hs t ht hst
    rw [Sm, Finset.mem_image] at hs ht
    obtain ⟨r, -, rfl⟩ := hs
    obtain ⟨r', -, rfl⟩ := ht
    have hrr : r ≠ r' := fun h => hst (h ▸ rfl)
    right
    rcases lt_or_gt_of_ne hrr with h | h
    · exact ⟨⟨r, Or.inl ⟨tri_self r, tri_lt h⟩⟩, ⟨r', Or.inr ⟨tri_gt h, tri_self r'⟩⟩⟩
    · exact ⟨⟨r', Or.inr ⟨tri_lt h, tri_self r'⟩⟩, ⟨r, Or.inl ⟨tri_self r, tri_gt h⟩⟩⟩

-- Extendable collection in `Fin m → Fin 6 → ZMod 3` of sizes `(V005.fam m, 112^m, 112^m)`.
def Bm (m : ℕ) : Fin 3 → Finset (Fin m → Fin 6 → ZMod 3) := recColl A6 (Sm m)

theorem Bm_ext (m : ℕ) : Extendable (Bm m) := Extendable.lift A6_ext (Sm_recAdmissible m)

theorem Bm0_card (m : ℕ) : (Bm m 0).card = V005.fam m := card_ext_Sm m

theorem Bm1_card (m : ℕ) : (Bm m 1).card = 112 ^ m := by
  simp only [Bm, recColl, piece, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [show (A6 1).card = 112 from A1_card]

theorem Bm2_card (m : ℕ) : (Bm m 2).card = 112 ^ m := by
  simp only [Bm, recColl, piece, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [show (A6 2).card = 112 from A2_card]

theorem three_add_fn {m : ℕ} (w : Fin m → Fin 6 → ZMod 3) : w + w + w = 0 := by
  funext i
  exact three_add (w i)

-- Flattening `Fin k → Fin m → Fin 6 → ZMod 3` directly to `Fin (k * (m * 6)) → ZMod 3`.
def flat3 (k m : ℕ) (x : Fin k → Fin m → Fin 6 → ZMod 3) : Fin (k * (m * 6)) → ZMod 3 :=
  flat k (m * 6) (fun a => flat m 6 (x a))

def flat3Hom (k m : ℕ) : (Fin k → Fin m → Fin 6 → ZMod 3) →+ (Fin (k * (m * 6)) → ZMod 3) :=
  { toFun := flat3 k m, map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem flat3_injective (k m : ℕ) : Function.Injective (flat3Hom k m) := by
  intro x y h
  have h1 := flat_injective k (m * 6) h
  funext a
  exact flat_injective m 6 (congrFun h1 a)

-- General two-level bound: any constant-weight `w` admissible set `T` of size `|T|` in `{0,1,2}^k`
-- gives a cap of size `|T| * (V005.fam m)^(k - w) * (112^m)^w` in dimension `k * (m * 6)`.
theorem two_level_le {k w : ℕ} (hk : 1 ≤ k) {T : Finset (Fin k → Fin 3)}
    (hT : Admissible T) (hw : ∀ s ∈ T, (Finset.univ.filter fun j => s j ≠ 0).card = w)
    (m : ℕ) (hm : 1 ≤ m) :
    T.card * V005.fam m ^ (k - w) * (112 ^ m) ^ w ≤ SqueezeBench.CapSet.f (k * (m * 6)) := by
  have hcap : IsCap ((ext (Bm m) T).map ⟨flat3Hom k m, flat3_injective k m⟩) :=
    (isCap_ext (Bm_ext m) hT).map _ _
  have hcard : (ext (Bm m) T).card = T.card * V005.fam m ^ (k - w) * (112 ^ m) ^ w := by
    rw [card_ext (Bm_ext m) hT three_add_fn]
    have hprod : ∀ s ∈ T, ∏ j : Fin k, (Bm m (s j)).card = V005.fam m ^ (k - w) * (112 ^ m) ^ w := by
      intro s hs
      have hcard_nz : (Finset.univ.filter fun j : Fin k => ¬s j = 0).card = w := hw s hs
      have hcard_z : (Finset.univ.filter fun j : Fin k => s j = 0).card = k - w := by
        have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun j : Fin k => s j = 0)
        simp only [Finset.card_univ, Fintype.card_fin] at hsum
        omega
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin k => s j = 0)]
      have hz : ∏ j ∈ Finset.univ.filter (fun j : Fin k => s j = 0), (Bm m (s j)).card =
          V005.fam m ^ (k - w) := by
        rw [Finset.prod_congr rfl (g := fun _ => V005.fam m) ?_, Finset.prod_const, hcard_z]
        intro j hj
        rw [(Finset.mem_filter.mp hj).2, Bm0_card]
      have hnz : ∏ j ∈ Finset.univ.filter (fun j : Fin k => ¬s j = 0), (Bm m (s j)).card =
          (112 ^ m) ^ w := by
        rw [Finset.prod_congr rfl (g := fun _ => 112 ^ m) ?_, Finset.prod_const, hcard_nz]
        intro j hj
        have hne : s j ≠ 0 := (Finset.mem_filter.mp hj).2
        generalize hv : s j = v at hne ⊢
        fin_cases v
        · exact absurd rfl hne
        · exact Bm1_card m
        · exact Bm2_card m
      rw [hz, hnz]
    rw [Finset.sum_congr rfl hprod, Finset.sum_const, smul_eq_mul, mul_assoc]
  have hf := card_le_f (by nlinarith) hcap
  rwa [Finset.card_map, hcard] at hf

-- ## Base-3 code decoding and decidable checkers for admissible sets.

def dec3 (k : ℕ) (c : ℕ) : Fin k → Fin 3 :=
  fun j => ⟨(c / 3 ^ j.val) % 3, Nat.mod_lt _ (by decide)⟩

theorem dec3_inj : ∀ {k c₁ c₂ : ℕ}, c₁ < 3 ^ k → c₂ < 3 ^ k → dec3 k c₁ = dec3 k c₂ → c₁ = c₂
  | 0, c₁, c₂, h1, h2, _ => by omega
  | k + 1, c₁, c₂, h1, h2, heq => by
    have h0 : c₁ % 3 = c₂ % 3 := by
      have := congrArg Fin.val (congrFun heq ⟨0, Nat.succ_pos k⟩)
      simpa [dec3] using this
    have hdiv : dec3 k (c₁ / 3) = dec3 k (c₂ / 3) := by
      funext j
      have := congrFun heq j.succ
      simpa [dec3, pow_succ', Nat.div_div_eq_div_mul] using this
    have hd := dec3_inj (k := k) (c₁ := c₁ / 3) (c₂ := c₂ / 3)
      (Nat.div_lt_of_lt_mul (by rw [pow_succ'] at h1; exact h1))
      (Nat.div_lt_of_lt_mul (by rw [pow_succ'] at h2; exact h2)) hdiv
    omega

def goodN (a b c : ℕ) : Bool :=
  (a == 0 && b == 0 && c != 0) || (a == 0 && c == 0 && b != 0) ||
  (b == 0 && c == 0 && a != 0) || (a != b && b != c && a != c)

theorem good_of_goodN {a b c : Fin 3} (h : goodN a.val b.val c.val = true) : Good a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [goodN, Good]

def pairCheck : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, a, b => (a % 3 == 0 && b % 3 != 0) || pairCheck k (a / 3) (b / 3)

theorem pair_of_check : ∀ {k a b : ℕ}, pairCheck k a b = true →
    ∃ i : Fin k, dec3 k a i = 0 ∧ dec3 k b i ≠ 0
  | 0, _, _, h => by simp [pairCheck] at h
  | k + 1, a, b, h => by
    simp only [pairCheck, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    rcases h with ⟨h1, h2⟩ | h
    · refine ⟨⟨0, Nat.succ_pos k⟩, ?_, ?_⟩
      · apply Fin.ext; simpa [dec3] using h1
      · intro heq; exact h2 (by simpa [dec3] using congrArg Fin.val heq)
    · obtain ⟨i, hi1, hi2⟩ := pair_of_check h
      refine ⟨i.succ, ?_, ?_⟩
      · simpa [dec3, pow_succ', Nat.div_div_eq_div_mul] using hi1
      · simpa [dec3, pow_succ', Nat.div_div_eq_div_mul] using hi2

def tripleCheck : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | k + 1, a, b, c => goodN (a % 3) (b % 3) (c % 3) || tripleCheck k (a / 3) (b / 3) (c / 3)

theorem triple_of_check : ∀ {k a b c : ℕ}, tripleCheck k a b c = true →
    ∃ i : Fin k, Good (dec3 k a i) (dec3 k b i) (dec3 k c i)
  | 0, _, _, _, h => by simp [tripleCheck] at h
  | k + 1, a, b, c, h => by
    simp only [tripleCheck, Bool.or_eq_true] at h
    rcases h with h0 | h
    · exact ⟨⟨0, Nat.succ_pos k⟩, good_of_goodN (by simpa [dec3] using h0)⟩
    · obtain ⟨i, hi⟩ := triple_of_check h
      exact ⟨i.succ, by simpa [dec3, pow_succ', Nat.div_div_eq_div_mul] using hi⟩

def weightCheck : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, c => (if c % 3 == 0 then 0 else 1) + weightCheck k (c / 3)

theorem weight_of_check : ∀ {k c : ℕ},
    (Finset.univ.filter fun j : Fin k => dec3 k c j ≠ 0).card = weightCheck k c
  | 0, _ => rfl
  | k + 1, c => by
    rw [Fin.card_filter_univ_succ, weightCheck]
    have hhead : (if dec3 (k + 1) c 0 ≠ 0 then 1 else 0) = (if c % 3 == 0 then 0 else 1) := by
      by_cases h : c % 3 = 0
      · have h0 : dec3 (k + 1) c 0 = 0 := Fin.ext (by simpa [dec3] using h)
        simp [h, h0]
      · have h0 : dec3 (k + 1) c 0 ≠ 0 := fun heq => h (by simpa [dec3] using congrArg Fin.val heq)
        simp [h, h0]
    have htail : (Finset.univ.filter fun j : Fin k => dec3 (k + 1) c j.succ ≠ 0).card =
        weightCheck k (c / 3) := by
      rw [← weight_of_check]
      congr 1
      ext j
      simp [dec3, pow_succ', Nat.div_div_eq_div_mul]
    rw [htail]
    split_ifs <;> simp_all [Nat.add_comm]

theorem card_of_dec3 {k : ℕ} {codes : List ℕ} (hlt : ∀ c ∈ codes, c < 3 ^ k)
    (hpw : codes.Pairwise (· < ·)) :
    (codes.map (dec3 k)).toFinset.card = codes.length := by
  rw [List.toFinset_card_of_nodup (List.Nodup.map_on
    (fun a ha b hb h => dec3_inj (hlt a ha) (hlt b hb) h) (hpw.imp ne_of_lt)),
    List.length_map]

theorem good_symm_12 {a b c : Fin 3} (h : Good a b c) : Good b a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [Good]

theorem good_symm_23 {a b c : Fin 3} (h : Good a b c) : Good a c b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [Good]

-- Check all unordered triples of a sorted list (only `a < b < c`).
def checkPairsFrom (k a : ℕ) : List ℕ → Bool
  | [] => true
  | b :: rest => rest.all (fun c => tripleCheck k a b c) && checkPairsFrom k a rest

def checkTriplesSorted (k : ℕ) : List ℕ → Bool
  | [] => true
  | a :: rest => checkPairsFrom k a rest && checkTriplesSorted k rest

theorem triple_of_sorted_aux {k a : ℕ} : ∀ {l : List ℕ},
    checkPairsFrom k a l = true → l.Pairwise (· < ·) →
    ∀ {b c : ℕ}, b ∈ l → c ∈ l → b < c → tripleCheck k a b c = true
  | [], _, _, _, _, hb, _, _ => by simp at hb
  | x :: xs, h, hpw, b, c, hb, hc, hlt => by
    simp only [checkPairsFrom, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp hb with rfl | hb'
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact absurd hlt (lt_irrefl _)
      · exact h.1 c hc'
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact absurd hlt (not_lt.mpr (hhead b hb').le)
      · exact triple_of_sorted_aux h.2 htail hb' hc' hlt

theorem triple_of_sorted {k : ℕ} : ∀ {l : List ℕ},
    checkTriplesSorted k l = true → l.Pairwise (· < ·) →
    ∀ {a b c : ℕ}, a ∈ l → b ∈ l → c ∈ l → a < b → b < c → tripleCheck k a b c = true
  | [], _, _, _, _, _, ha, _, _, _, _ => by simp at ha
  | x :: xs, h, hpw, a, b, c, ha, hb, hc, hab, hbc => by
    simp only [checkTriplesSorted, Bool.and_eq_true] at h
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd hab (lt_irrefl _)
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact absurd (hab.trans hbc) (lt_irrefl _)
        · exact triple_of_sorted_aux h.1 htail hb' hc' hbc
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd hab (not_lt.mpr (hhead a ha').le)
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact absurd (hab.trans hbc) (not_lt.mpr (hhead a ha').le)
        · exact triple_of_sorted h.2 htail ha' hb' hc' hab hbc

theorem adm_of_sorted {k : ℕ} {codes : List ℕ}
    (hpw : codes.Pairwise (· < ·))
    (hp : codes.all (fun a => codes.all (fun b => a == b || pairCheck k a b)) = true)
    (ht : checkTriplesSorted k codes = true) :
    Admissible (codes.map (dec3 k)).toFinset where
  pair := by
    intro s hs t ht' hst
    simp only [List.mem_toFinset, List.mem_map] at hs ht'
    obtain ⟨a, ha, rfl⟩ := hs
    obtain ⟨b, hb, rfl⟩ := ht'
    have hab : a ≠ b := fun h => hst (h ▸ rfl)
    simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
    exact pair_of_check ((hp a ha b hb).resolve_left hab)
  triple := by
    intro s hs t ht' u hu hst htu hsu
    simp only [List.mem_toFinset, List.mem_map] at hs ht' hu
    obtain ⟨a, ha, rfl⟩ := hs
    obtain ⟨b, hb, rfl⟩ := ht'
    obtain ⟨c, hc, rfl⟩ := hu
    have hab : a ≠ b := fun h => hst (h ▸ rfl)
    have hbc : b ≠ c := fun h => htu (h ▸ rfl)
    have hac : a ≠ c := fun h => hsu (h ▸ rfl)
    rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
      rcases lt_or_gt_of_ne hac with h3 | h3
    · exact triple_of_check (triple_of_sorted ht hpw ha hb hc h1 h2)
    · exact absurd (h1.trans h2) (lt_asymm h3)
    · obtain ⟨i, hi⟩ := triple_of_check (triple_of_sorted ht hpw ha hc hb h3 h2)
      exact ⟨i, good_symm_23 hi⟩
    · obtain ⟨i, hi⟩ := triple_of_check (triple_of_sorted ht hpw hc ha hb h3 h1)
      exact ⟨i, good_symm_23 (good_symm_12 hi)⟩
    · obtain ⟨i, hi⟩ := triple_of_check (triple_of_sorted ht hpw hb ha hc h1 h3)
      exact ⟨i, good_symm_12 hi⟩
    · obtain ⟨i, hi⟩ := triple_of_check (triple_of_sorted ht hpw hb hc ha h2 h3)
      exact ⟨i, good_symm_12 (good_symm_23 hi)⟩
    · exact absurd (h2.trans h1) (lt_asymm h3)
    · obtain ⟨i, hi⟩ := triple_of_check (triple_of_sorted ht hpw hc hb ha h2 h1)
      exact ⟨i, good_symm_12 (good_symm_23 (good_symm_12 hi))⟩

-- ## Concrete admissible sets: I(4,2) (size 6), I(6,3) (size 20), and cyclic I(8,4) (size 70).

def codes42 : List ℕ := [4, 10, 15, 28, 33, 45]
def codes63 : List ℕ := [13, 31, 46, 51, 85, 100, 105, 136, 141, 144, 247, 262, 267, 298, 303, 306, 406, 411, 414, 432]

theorem fam42_le (m : ℕ) (hm : 1 ≤ m) : fam42 m ≤ SqueezeBench.CapSet.f (4 * (m * 6)) := by
  have hlt : ∀ c ∈ codes42, c < 3 ^ 4 := by decide +kernel
  have hpw : codes42.Pairwise (· < ·) := by decide +kernel
  have hp : codes42.all (fun a => codes42.all (fun b => a == b || pairCheck 4 a b)) = true := by
    decide +kernel
  have ht : checkTriplesSorted 4 codes42 = true := by decide +kernel
  have hw : ∀ c ∈ codes42, weightCheck 4 c = 2 := by decide +kernel
  have hadm := adm_of_sorted hpw hp ht
  have hw' : ∀ s ∈ (codes42.map (dec3 4)).toFinset, (Finset.univ.filter fun j => s j ≠ 0).card = 2 := by
    intro s hs
    simp only [List.mem_toFinset, List.mem_map] at hs
    obtain ⟨c, hc, rfl⟩ := hs
    rw [weight_of_check, hw c hc]
  have h := two_level_le (k := 4) (w := 2) (by decide) hadm hw' m hm
  rwa [card_of_dec3 hlt hpw] at h

theorem fam63_le (m : ℕ) (hm : 1 ≤ m) : fam63 m ≤ SqueezeBench.CapSet.f (6 * (m * 6)) := by
  have hlt : ∀ c ∈ codes63, c < 3 ^ 6 := by decide +kernel
  have hpw : codes63.Pairwise (· < ·) := by decide +kernel
  have hp : codes63.all (fun a => codes63.all (fun b => a == b || pairCheck 6 a b)) = true := by
    decide +kernel
  have ht : checkTriplesSorted 6 codes63 = true := by decide +kernel
  have hw : ∀ c ∈ codes63, weightCheck 6 c = 3 := by decide +kernel
  have hadm := adm_of_sorted hpw hp ht
  have hw' : ∀ s ∈ (codes63.map (dec3 6)).toFinset, (Finset.univ.filter fun j => s j ≠ 0).card = 3 := by
    intro s hs
    simp only [List.mem_toFinset, List.mem_map] at hs
    obtain ⟨c, hc, rfl⟩ := hs
    rw [weight_of_check, hw c hc]
  have h := two_level_le (k := 6) (w := 3) (by decide) hadm hw' m hm
  rwa [card_of_dec3 hlt hpw] at h

-- Cyclic I(8,4): 70 vectors in 10 cyclic orbits under `rot8`.
def rot8 (c : ℕ) : ℕ := c / 3 + (c % 3) * 2187

theorem rot8_lt {c : ℕ} (hc : c < 3 ^ 8) : rot8 c < 3 ^ 8 := by
  simp only [rot8]; omega

theorem rot8_iter_lt : ∀ (a : ℕ) {c : ℕ}, c < 3 ^ 8 → rot8^[a] c < 3 ^ 8
  | 0, _, hc => hc
  | a + 1, c, hc => by rw [Function.iterate_succ_apply]; exact rot8_iter_lt a (rot8_lt hc)

theorem dec3_rot8 {c : ℕ} (hc : c < 3 ^ 8) (j : Fin 8) :
    dec3 8 (rot8 c) j = dec3 8 c ⟨(j.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ := by
  apply Fin.ext
  dsimp [dec3, rot8]
  by_cases hj : j.val < 7
  · have hmod : (j.val + 1) % 8 = j.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hpow : 2187 = 3 ^ j.val * (3 * 3 ^ (6 - j.val)) := by
      rw [← pow_succ', ← pow_add, show j.val + (6 - j.val + 1) = 7 by omega]; rfl
    rw [hpow, ← mul_assoc, mul_comm (c % 3), mul_assoc,
      Nat.add_mul_div_left _ _ (by positivity : 0 < 3 ^ j.val),
      ← mul_assoc, mul_comm (c % 3) 3, mul_assoc,
      Nat.add_mul_mod_self_left, Nat.div_div_eq_div_mul, ← pow_succ']
  · have hj7 : j.val = 7 := by omega
    rw [hj7]
    have hlt : c / 3 < 2187 := by omega
    have hdiv : (c / 3 + c % 3 * 2187) / 2187 = c % 3 := by
      rw [Nat.add_mul_div_right _ _ (by decide : 0 < 2187), Nat.div_eq_of_lt hlt, zero_add]
    simp [show (7 + 1) % 8 = 0 by decide, show (3 : ℕ) ^ 7 = 2187 by decide, hdiv]

theorem dec3_rot8_iter : ∀ (a : ℕ) {c : ℕ}, c < 3 ^ 8 → ∀ j : Fin 8,
    dec3 8 (rot8^[a] c) j = dec3 8 c ⟨(j.val + a) % 8, Nat.mod_lt _ (by decide)⟩
  | 0, c, _, j => by
    have : j.val % 8 = j.val := Nat.mod_eq_of_lt j.isLt
    simp [this]
  | a + 1, c, hc, j => by
    rw [Function.iterate_succ_apply', dec3_rot8 (rot8_iter_lt a hc), dec3_rot8_iter a hc]
    congr 1; apply Fin.ext; simp only [Nat.mod_add_mod]; ring_nf

theorem rot8_eight {c : ℕ} (hc : c < 3 ^ 8) : rot8^[8] c = c := by
  apply dec3_inj (rot8_iter_lt 8 hc) hc
  funext j
  rw [dec3_rot8_iter 8 hc]
  congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt j.isLt]

def reps84 : List ℕ := [41, 94, 139, 155, 259, 289, 344, 410, 521, 820]

def orbTab84 : List (ℕ × ℕ × ℕ) := [
  (41, 41, 0), (94, 94, 0), (123, 41, 7), (139, 139, 0), (155, 155, 0), (259, 259, 0), (282, 94, 7), (289, 289, 0), (344, 344, 0), (369, 41, 6), (410, 410, 0), (417, 139, 7), (433, 259, 5), (465, 155, 7), (521, 521, 0), (761, 289, 2), (777, 259, 7), (820, 820, 0), (846, 94, 6), (867, 289, 7), (947, 521, 5), (977, 139, 3), (1032, 344, 7), (1054, 94, 4), (1107, 41, 5), (1230, 410, 3), (1243, 289, 5), (1251, 139, 6), (1299, 259, 4), (1395, 155, 6), (1475, 155, 2), (1496, 344, 2), (1563, 521, 7), (1624, 344, 4), (1963, 521, 3), (2218, 94, 1), (2233, 139, 1), (2273, 259, 1), (2283, 289, 1), (2331, 259, 6), (2460, 820, 1), (2538, 94, 5), (2601, 289, 6), (2728, 344, 5), (2841, 521, 4), (2926, 94, 2), (2931, 139, 2), (3096, 344, 6), (3162, 94, 3), (3321, 41, 4), (3403, 41, 3), (3649, 41, 2), (3690, 410, 2), (3729, 289, 4), (3753, 139, 5), (3897, 259, 3), (4185, 155, 5), (4387, 41, 1), (4425, 155, 1), (4488, 344, 1), (4510, 410, 1), (4547, 521, 1), (4627, 289, 3), (4689, 521, 6), (4699, 139, 4), (4865, 155, 3), (4872, 344, 3), (5131, 259, 2), (5889, 521, 2), (5995, 155, 4)
]

def codes84 : List ℕ := orbTab84.map Prod.fst

def checkRepTriples8 (r : ℕ) : List ℕ → Bool
  | [] => true
  | y :: rest =>
    (if r == y then true else rest.all (fun z => r == z || tripleCheck 8 r y z)) &&
    checkRepTriples8 r rest

theorem triple_of_rep_aux {r : ℕ} : ∀ {l : List ℕ},
    checkRepTriples8 r l = true → l.Pairwise (· < ·) →
    ∀ {y z : ℕ}, y ∈ l → z ∈ l → y < z → r ≠ y → r ≠ z → tripleCheck 8 r y z = true
  | [], _, _, _, _, hy, _, _, _, _ => by simp at hy
  | x :: xs, h, hpw, y, z, hy, hz, hyz, hry, hrz => by
    simp only [checkRepTriples8, Bool.and_eq_true] at h
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp hy with rfl | hy'
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact absurd hyz (lt_irrefl _)
      · have h1 := h.1
        simp only [beq_iff_eq, hry, ↓reduceIte, List.all_eq_true, Bool.or_eq_true] at h1
        exact (h1 z hz').resolve_left hrz
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact absurd hyz (not_lt.mpr (hhead y hy').le)
      · exact triple_of_rep_aux h.2 htail hy' hz' hyz hry hrz

theorem codes84_rot_mem (hclosed : codes84.all (fun c => codes84.contains (rot8 c)) = true) :
    ∀ a c, c ∈ codes84 → rot8^[a] c ∈ codes84
  | 0, _, hc => hc
  | a + 1, c, hc => by
    rw [Function.iterate_succ_apply]
    have hcl : ∀ x ∈ codes84, rot8 x ∈ codes84 := by
      simpa only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] using hclosed
    exact codes84_rot_mem hclosed a (rot8 c) (hcl c hc)

theorem fam84_le (m : ℕ) (hm : 1 ≤ m) : fam84 m ≤ SqueezeBench.CapSet.f (8 * (m * 6)) := by
  have hlt : ∀ c ∈ codes84, c < 3 ^ 8 := by decide +kernel
  have hrlt : ∀ r ∈ reps84, r < 3 ^ 8 := by decide +kernel
  have hpw : codes84.Pairwise (· < ·) := by decide +kernel
  have hclosed : codes84.all (fun c => codes84.contains (rot8 c)) = true := by decide +kernel
  have horb : orbTab84.all (fun t => reps84.contains t.2.1 && decide (t.2.2 < 8) && (rot8^[t.2.2] t.2.1 == t.1)) = true := by
    decide +kernel
  have hpair : reps84.all (fun r => codes84.all (fun y => r == y || pairCheck 8 r y)) = true := by
    decide +kernel
  have htrip : reps84.all (fun r => checkRepTriples8 r codes84) = true := by decide +kernel
  have hw : ∀ c ∈ codes84, weightCheck 8 c = 4 := by decide +kernel
  have hrep_of : ∀ c ∈ codes84, ∃ r ∈ reps84, ∃ a < 8, rot8^[a] r = c := by
    intro c hc
    rw [codes84, List.mem_map] at hc
    obtain ⟨⟨c', r, a⟩, hmem, rfl⟩ := hc
    simp only [List.all_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
      beq_iff_eq] at horb
    obtain ⟨⟨hr, ha⟩, heq⟩ := horb (c', r, a) hmem
    exact ⟨r, hr, a, ha, heq⟩
  have hshift_ne : ∀ {a x y : ℕ}, a < 8 → x < 3 ^ 8 → y < 3 ^ 8 → x ≠ y →
      rot8^[8 - a] x ≠ rot8^[8 - a] y := by
    intro a x y ha hx hy hne heq
    have h1 := congrArg (rot8^[a]) heq
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show a + (8 - a) = 8 by omega, rot8_eight hx, rot8_eight hy] at h1
    exact hne h1
  have hadm : Admissible (codes84.map (dec3 8)).toFinset := {
    pair := by
      intro s hs t ht hst
      simp only [List.mem_toFinset, List.mem_map] at hs ht
      obtain ⟨x, hx, rfl⟩ := hs
      obtain ⟨y, hy, rfl⟩ := ht
      have hxy : x ≠ y := fun h => hst (h ▸ rfl)
      obtain ⟨r, hr, a, ha, rfl⟩ := hrep_of x hx
      have hy' : rot8^[8 - a] y ∈ codes84 := codes84_rot_mem hclosed (8 - a) y hy
      have hry : r ≠ rot8^[8 - a] y := by
        have h1 := hshift_ne ha (hlt _ hx) (hlt y hy) hxy
        rwa [← Function.iterate_add_apply, show 8 - a + a = 8 by omega, rot8_eight (hrlt r hr)] at h1
      simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hpair
      obtain ⟨i, hi1, hi2⟩ := pair_of_check ((hpair r hr _ hy').resolve_left hry)
      refine ⟨⟨(i.val + (8 - a)) % 8, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
      · rw [dec3_rot8_iter a (hrlt r hr)]
        convert hi1 using 2
        apply Fin.ext; simp only [Nat.mod_add_mod]; omega
      · rw [dec3_rot8_iter (8 - a) (hlt y hy)] at hi2
        exact hi2
    triple := by
      intro s hs t ht u hu hst htu hsu
      simp only [List.mem_toFinset, List.mem_map] at hs ht hu
      obtain ⟨x, hx, rfl⟩ := hs
      obtain ⟨y, hy, rfl⟩ := ht
      obtain ⟨z, hz, rfl⟩ := hu
      have hxy : x ≠ y := fun h => hst (h ▸ rfl)
      have hyz : y ≠ z := fun h => htu (h ▸ rfl)
      have hxz : x ≠ z := fun h => hsu (h ▸ rfl)
      obtain ⟨r, hr, a, ha, rfl⟩ := hrep_of x hx
      set y' := rot8^[8 - a] y
      set z' := rot8^[8 - a] z
      have hy' : y' ∈ codes84 := codes84_rot_mem hclosed (8 - a) y hy
      have hz' : z' ∈ codes84 := codes84_rot_mem hclosed (8 - a) z hz
      have hry : r ≠ y' := by
        have h1 := hshift_ne ha (hlt _ hx) (hlt y hy) hxy
        rwa [← Function.iterate_add_apply, show 8 - a + a = 8 by omega, rot8_eight (hrlt r hr)] at h1
      have hrz : r ≠ z' := by
        have h1 := hshift_ne ha (hlt _ hx) (hlt z hz) hxz
        rwa [← Function.iterate_add_apply, show 8 - a + a = 8 by omega, rot8_eight (hrlt r hr)] at h1
      have hy'z' : y' ≠ z' := hshift_ne ha (hlt y hy) (hlt z hz) hyz
      simp only [List.all_eq_true] at htrip
      have hgood_shift : ∃ i : Fin 8, Good (dec3 8 r i) (dec3 8 y' i) (dec3 8 z' i) := by
        rcases lt_or_gt_of_ne hy'z' with hlt_yz | hlt_zy
        · exact triple_of_check (triple_of_rep_aux (htrip r hr) hpw hy' hz' hlt_yz hry hrz)
        · obtain ⟨i, hi⟩ := triple_of_check (triple_of_rep_aux (htrip r hr) hpw hz' hy' hlt_zy hrz hry)
          exact ⟨i, good_symm_23 hi⟩
      obtain ⟨i, hi⟩ := hgood_shift
      refine ⟨⟨(i.val + (8 - a)) % 8, Nat.mod_lt _ (by decide)⟩, ?_⟩
      rw [dec3_rot8_iter (8 - a) (hlt y hy), dec3_rot8_iter (8 - a) (hlt z hz)] at hi
      rw [dec3_rot8_iter a (hrlt r hr)]
      convert hi using 2
      apply Fin.ext; simp only [Nat.mod_add_mod]; omega
  }
  have hw' : ∀ s ∈ (codes84.map (dec3 8)).toFinset, (Finset.univ.filter fun j => s j ≠ 0).card = 4 := by
    intro s hs
    simp only [List.mem_toFinset, List.mem_map] at hs
    obtain ⟨c, hc, rfl⟩ := hs
    rw [weight_of_check, hw c hc]
  have h := two_level_le (k := 8) (w := 4) (by decide) hadm hw' m hm
  rwa [card_of_dec3 hlt hpw] at h

-- ## Combined stride-6 family bound and linear-time dynamic programme.

theorem fam6_le (m : ℕ) (hm : 1 ≤ m) : fam6 m ≤ SqueezeBench.CapSet.f (6 * m) := by
  rw [fam6]
  refine max_le (by rw [mul_comm]; exact V005.fam_le m hm) (max_le ?_ (max_le ?_ ?_))
  · split
    · rename_i h
      simp only [beq_iff_eq] at h
      have hpos : 1 ≤ m / 4 := by omega
      have heq : 4 * ((m / 4) * 6) = 6 * m := by omega
      rw [← heq]; exact fam42_le (m / 4) hpos
    · exact Nat.zero_le _
  · split
    · rename_i h
      simp only [beq_iff_eq] at h
      have hpos : 1 ≤ m / 6 := by omega
      have heq : 6 * ((m / 6) * 6) = 6 * m := by omega
      rw [← heq]; exact fam63_le (m / 6) hpos
    · exact Nat.zero_le _
  · split
    · rename_i h
      simp only [beq_iff_eq] at h
      have hpos : 1 ≤ m / 8 := by omega
      have heq : 8 * ((m / 8) * 6) = 6 * m := by omega
      rw [← heq]; exact fam84_le (m / 8) hpos
    · exact Nat.zero_le _

theorem dp_length : ∀ k, (dp k).length = k + 1
  | 0 => rfl
  | k + 1 => by simp [dp, dp_length k]

theorem best_succ (k : ℕ) : best (k + 1) = step (dp k) := by
  rw [best, dp, List.headD_cons]

theorem best_zero : best 0 = 1 := rfl

theorem dp_getD : ∀ k j, j ≤ k → (dp k).getD j 0 = best (k - j)
  | 0, 0, _ => rfl
  | 0, j + 1, h => by omega
  | k + 1, 0, _ => by rw [Nat.sub_zero, best_succ, dp, List.getD_cons_zero]
  | k + 1, j + 1, h => by
    rw [dp, List.getD_cons_succ, dp_getD k j (by omega), Nat.add_sub_add_right]

theorem dp_getD_of_gt (k j : ℕ) (h : k < j) : (dp k).getD j 0 = 0 :=
  List.getD_eq_default _ _ (by rw [dp_length]; omega)

theorem term_le (k : ℕ) (ih : ∀ i < k + 1, 1 ≤ i → best i ≤ SqueezeBench.CapSet.f i)
    {d s : ℕ} (hd : 1 ≤ d) (hs : s ≤ SqueezeBench.CapSet.f d) :
    s * (dp k).getD (d - 1) 0 ≤ SqueezeBench.CapSet.f (k + 1) := by
  by_cases hdk : d ≤ k + 1
  · rw [dp_getD k (d - 1) (by omega)]
    by_cases heq : d = k + 1
    · rw [show k - (d - 1) = 0 by omega, best_zero, mul_one, ← heq]
      exact hs
    · have h1 : 1 ≤ k - (d - 1) := by omega
      have hrec := ih (k - (d - 1)) (by omega) h1
      calc s * best (k - (d - 1))
          ≤ SqueezeBench.CapSet.f d * SqueezeBench.CapSet.f (k - (d - 1)) :=
            Nat.mul_le_mul hs hrec
        _ ≤ SqueezeBench.CapSet.f (d + (k - (d - 1))) := V001.f_mul_le _ _ hd h1
        _ = SqueezeBench.CapSet.f (k + 1) := by rw [show d + (k - (d - 1)) = k + 1 by omega]
  · rw [dp_getD_of_gt k (d - 1) (by omega), mul_zero]
    exact Nat.zero_le _

theorem walk6_le (k : ℕ) (ih : ∀ i < k + 1, 1 ≤ i → best i ≤ SqueezeBench.CapSet.f i) :
    ∀ (l : List ℕ) (m acc : ℕ), 1 ≤ m →
      (∀ j, l.getD j 0 = (dp k).getD (6 * (m - 1) + j) 0) →
      acc ≤ SqueezeBench.CapSet.f (k + 1) →
      walk6 m acc l ≤ SqueezeBench.CapSet.f (k + 1)
  | _ :: _ :: _ :: _ :: _ :: b :: rest, m, acc, hm, hget, hacc => by
    rw [walk6]
    have hb : b = (dp k).getD (6 * m - 1) 0 := by
      have := hget 5
      simpa [show 6 * (m - 1) + 5 = 6 * m - 1 by omega] using this
    refine walk6_le k ih rest (m + 1) (max acc (fam6 m * b)) (by omega) ?_ ?_
    · intro j
      have := hget (j + 6)
      simpa [show 6 * (m - 1) + (j + 6) = 6 * m + j by omega] using this
    · rw [hb]
      exact max_le hacc (term_le k ih (by omega) (fam6_le m hm))
  | [], _, acc, _, _, hacc => hacc
  | [_], _, acc, _, _, hacc => hacc
  | [_, _], _, acc, _, _, hacc => hacc
  | [_, _, _], _, acc, _, _, hacc => hacc
  | [_, _, _, _], _, acc, _, _, hacc => hacc
  | [_, _, _, _, _], _, acc, _, _, hacc => hacc

theorem best_le : ∀ n, 1 ≤ n → best n ≤ SqueezeBench.CapSet.f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [best_succ, step]
    have hin : V004.tbl.foldl (fun acc p => max acc (p.2 * (dp k).getD (p.1 - 1) 0)) 0
        ≤ SqueezeBench.CapSet.f (k + 1) :=
      V005.foldl_le (fun acc hacc p hp => max_le hacc (term_le k ih (V004.tbl_pos p hp) (V004.tbl_valid p hp)))
        0 (Nat.zero_le _)
    exact walk6_le k ih (dp k) 1 _ (by decide) (fun j => by simp) hin

theorem v_valid : SqueezeBench.LowerBoundHolds SqueezeBench.CapSet.f v :=
  SqueezeBench.pin_lowerBoundHolds fun n hn => best_le n (by simpa using hn)

theorem valid : SqueezeBench.LowerBoundHolds SqueezeBench.CapSet.f record :=
  SqueezeBench.maxWith_valid SqueezeBench.CapSet.Lower.V005.valid v_valid

theorem improves : SqueezeBench.ImprovesLower SqueezeBench.CapSet.Lower.V005.record record :=
  SqueezeBench.maxWith_improves

theorem strict :
    SqueezeBench.StrictlyImprovesLower SqueezeBench.CapSet.nMin SqueezeBench.CapSet.Lower.V005.record record :=
  SqueezeBench.maxWith_strict (nMin := SqueezeBench.CapSet.nMin) (n₀ := 168) (by decide)
    (by decide +kernel)

end SqueezeBench.CapSet.Lower.V006
