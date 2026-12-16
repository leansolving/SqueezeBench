import SqueezeBench.Problems.Roth.Records.Upper.V008.Def
import SqueezeBench.Problems.Roth.Records.Upper.V007.Proof

/-! Record V008 for Roth, upper direction: the three obligations.
Keep the statements as written; they are copied from
`Challenges/Roth/Upper/V008.lean`. -/

namespace SqueezeBench.Roth.Upper.V008

open Finset

/-! ### A kernel-checked exhaustive search for `r₃ N ≤ t`

`go N RC tg f t y F Cr` decides positions `y, y+1, …` in turn (`t` chosen so far, all `< y`).
`F` has bit `k` set only when `k` would close a 3-AP with two chosen elements; `Cr` has bit
`N-1-e` set for each chosen `e`, so that the reflection `k = 2y - e` of the chosen set about a
new element `y` is a shift of `Cr`.  A branch is cut when the undecided positions `[y, N)` form a
window whose `r₃` (read from the table `RC`, six bits per entry) is too small to reach `tg`. -/

def Rn (RC m : ℕ) : ℕ := (RC >>> (6 * m)) % 64

def Rf (RC tg m : ℕ) : ℕ := if Rn RC m + 1 < tg then Rn RC m else m

def bnd (N : ℕ) (R : ℕ → ℕ) (m : ℕ) : ℕ := if m < N then R m else m

def refl (N Cr y : ℕ) : ℕ :=
  if N - 1 ≤ 2 * y then Cr <<< (2 * y - (N - 1)) else Cr >>> (N - 1 - 2 * y)

def go (N RC tg : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, t, y, F, Cr =>
    if tg ≤ t then false
    else if t + bnd N (Rf RC tg) (N - y) < tg then true
    else go N RC tg f t (y + 1) F Cr &&
      (F.testBit y || go N RC tg f (t + 1) (y + 1)
        (F ||| refl N Cr y)
        (Cr ||| 2 ^ (N - 1 - y)))

theorem shift_le (B : Finset ℕ) (x m : ℕ) (hB : ∀ a ∈ B, x ≤ a ∧ a < x + m)
    (h3 : ThreeAPFree (B : Set ℕ)) : B.card ≤ rothNumberNat m := by
  have hinj : Set.InjOn (fun a => a - x) (B : Set ℕ) := by
    intro a ha b hb e
    have h1 := hB a ha
    have h2 := hB b hb
    have e' : a - x = b - x := e
    omega
  refine ThreeAPFree.le_rothNumberNat (B.image fun a => a - x) ?_ ?_ (card_image_of_injOn hinj)
  · intro a ha b hb c hc e
    simp only [coe_image, Set.mem_image, mem_coe] at ha hb hc
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    obtain ⟨c', hc', rfl⟩ := hc
    have h1 := hB a' ha'
    have h2 := hB b' hb'
    have h4 := hB c' hc'
    have := h3 (mem_coe.mpr ha') (mem_coe.mpr hb') (mem_coe.mpr hc')
      (by have e' : a' - x + (c' - x) = b' - x + (b' - x) := e; omega)
    rw [this]
  · intro a ha
    obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
    have := hB a' ha'
    omega

theorem window (N : ℕ) (R : ℕ → ℕ) (hR : ∀ m < N, rothNumberNat m ≤ R m) (x : ℕ)
    (B : Finset ℕ) (hB : ∀ a ∈ B, x ≤ a ∧ a < N) (h3 : ThreeAPFree (B : Set ℕ)) :
    B.card ≤ bnd N R (N - x) := by
  unfold bnd
  split_ifs with h
  · exact (shift_le B x (N - x) (fun a ha => by have := hB a ha; omega) h3).trans (hR _ h)
  · have hs : B ⊆ Ico x N := fun a ha => mem_Ico.mpr (hB a ha)
    have := card_le_card hs
    simpa using this

theorem go_sound (N RC tg : ℕ) (hR : ∀ m < N, rothNumberNat m ≤ Rf RC tg m) :
    ∀ (f t y F Cr : ℕ), go N RC tg f t y F Cr = true →
    ∀ S : Finset ℕ, S.card = t → (∀ s ∈ S, s < y) →
    (∀ j, Cr.testBit j = true → ∃ e ∈ S, j = N - 1 - e) →
    (∀ k, F.testBit k = true → ∃ a ∈ S, ∃ b ∈ S, a + k = b + b) →
    ∀ A : Finset ℕ, (∀ a ∈ A, a < N) → ThreeAPFree (A : Set ℕ) → S ⊆ A →
      (∀ a ∈ A, a ∉ S → y ≤ a) → A.card < tg := by
  intro f
  induction f with
  | zero => intro t y F Cr h; simp [go] at h
  | succ f ih =>
    intro t y F Cr h S hS hlt hCr hF A hAN hA3 hSA hAy
    have hcard := card_sdiff_add_card_eq_card hSA
    unfold go at h
    split_ifs at h with h1 h2
    · have hc : (A \ S).card ≤ bnd N (Rf RC tg) (N - y) := by
        refine window N (Rf RC tg) hR y _ ?_ (hA3.mono (Finset.coe_subset.mpr sdiff_subset))
        intro a ha
        obtain ⟨haA, haS⟩ := mem_sdiff.mp ha
        exact ⟨hAy a haA haS, hAN a haA⟩
      omega
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨hskip, hpick⟩ := h
      by_cases hyA : y ∈ A
      · have hyS : y ∉ S := fun hh => by have := hlt y hh; omega
        have hFy : F.testBit y = false := by
          by_contra hne
          have hne' : F.testBit y = true := by simpa using hne
          obtain ⟨a, ha, b, hb, e⟩ := hF y hne'
          have hab := hA3 (mem_coe.mpr (hSA ha)) (mem_coe.mpr (hSA hb)) (mem_coe.mpr hyA) e
          have := hlt b hb
          omega
        rcases hpick with hp | hp
        · rw [hFy] at hp; exact absurd hp (by simp)
        · refine ih (t + 1) (y + 1) _ _ hp (insert y S) ?_ ?_ ?_ ?_ A hAN hA3 ?_ ?_
          · rw [card_insert_of_notMem hyS, hS]
          · intro s hs
            rcases mem_insert.mp hs with rfl | hs
            · omega
            · have := hlt s hs; omega
          · intro j hj
            rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_two_pow] at hj
            rcases hj with hj | hj
            · obtain ⟨e, he, rfl⟩ := hCr j hj
              exact ⟨e, mem_insert_of_mem he, rfl⟩
            · have : N - 1 - y = j := by simpa using hj
              exact ⟨y, mem_insert_self _ _, this.symm⟩
          · intro k hk
            rw [Nat.testBit_lor, Bool.or_eq_true] at hk
            rcases hk with hk | hk
            · obtain ⟨a, ha, b, hb, e⟩ := hF k hk
              exact ⟨a, mem_insert_of_mem ha, b, mem_insert_of_mem hb, e⟩
            · unfold refl at hk
              split_ifs at hk with hle
              · rw [Nat.testBit_shiftLeft] at hk
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
                obtain ⟨hk1, hk2⟩ := hk
                obtain ⟨e, he, hj⟩ := hCr _ hk2
                have := hlt e he
                have heN := hAN e (hSA he)
                exact ⟨e, mem_insert_of_mem he, y, mem_insert_self _ _, by omega⟩
              · rw [Nat.testBit_shiftRight] at hk
                obtain ⟨e, he, hj⟩ := hCr _ hk
                have := hlt e he
                have heN := hAN e (hSA he)
                exact ⟨e, mem_insert_of_mem he, y, mem_insert_self _ _, by omega⟩
          · exact insert_subset hyA hSA
          · intro a ha has
            have h3 : a ∉ S := fun hh => has (mem_insert_of_mem hh)
            have h4 : a ≠ y := fun hh => has (hh ▸ mem_insert_self _ _)
            have := hAy a ha h3
            omega
      · refine ih t (y + 1) F Cr hskip S hS ?_ hCr hF A hAN hA3 hSA ?_
        · intro s hs; have := hlt s hs; omega
        · intro a ha has
          have h4 : a ≠ y := fun hh => hyA (hh ▸ ha)
          have := hAy a ha has
          omega

theorem step_sound (N RC t : ℕ) (hR : ∀ m < N, rothNumberNat m ≤ Rf RC (t + 1) m)
    (h : go N RC (t + 1) (N + 1) 0 0 0 0 = true) : rothNumberNat N ≤ t := by
  obtain ⟨A, hA, hc, h3⟩ := rothNumberNat_spec N
  have := go_sound N RC (t + 1) hR (N + 1) 0 0 0 0 h ∅ (by simp) (by simp)
    (by intro j hj; simp at hj) (by intro k hk; simp at hk) A
    (fun a ha => mem_range.mp (hA ha)) h3 (empty_subset _) (fun a _ _ => Nat.zero_le _)
  omega

/-! ### The table, level by level -/

def RC : ℕ :=
  1973504906386219293325867535830715940791252653370644690686645885263033788613333098560

/-- last index of each value `0 … 16` in `T`. -/
def Ev : List ℕ := [0, 1, 3, 4, 8, 10, 12, 13, 19, 23, 25, 29, 31, 35, 39, 40, 46]

def levelOK (v : ℕ) : Bool :=
  let e := Ev.getD v 0
  e == 0 || T.getD e 0 == T.getD (e - 1) 0 + 1 || go e RC (v + 1) (e + 1) 0 0 0 0

theorem hE1 : ∀ v < 17, T.getD (Ev.getD v 0) 0 = v := by decide +kernel
theorem hE2 : ∀ v < 17, ∀ n < T.length, T.getD n 0 = v → n ≤ Ev.getD v 0 := by decide +kernel
theorem hE3 : ∀ v < 17, Ev.getD v 0 < T.length := by decide +kernel
theorem hT16 : ∀ n < T.length, T.getD n 0 ≤ 16 := by decide +kernel
theorem hRC : ∀ m < T.length, Rn RC m = T.getD m 0 := by decide +kernel
theorem hLev : ∀ v < 17, levelOK v = true := by decide +kernel

theorem r3_mono {n e : ℕ} (h : n ≤ e) : rothNumberNat n ≤ rothNumberNat e := by
  obtain ⟨s, hs, hc, h3⟩ := rothNumberNat_spec n
  exact ThreeAPFree.le_rothNumberNat s h3 (fun x hx => lt_of_lt_of_le (mem_range.mp (hs hx)) h) hc

theorem level_ok (v : ℕ) (hv : v < 17)
    (IH : ∀ n < T.length, T.getD n 0 < v → rothNumberNat n ≤ T.getD n 0) :
    ∀ n < T.length, T.getD n 0 = v → rothNumberNat n ≤ v := by
  intro n hn hTn
  have he := hE1 v hv
  have hne := hE2 v hv n hn hTn
  have helen := hE3 v hv
  refine (r3_mono hne).trans ?_
  have hl := hLev v hv
  unfold levelOK at hl
  simp only [Bool.or_eq_true, beq_iff_eq] at hl
  rcases hl with (h0 | hinc) | hgo
  · rw [h0]; exact (rothNumberNat_le 0).trans (Nat.zero_le _)
  · have h1 := rothNumberNat_add_le (Ev.getD v 0 - 1) 1
    have hpos : Ev.getD v 0 ≠ 0 := by
      intro h0; rw [h0] at he hinc; simp at hinc
    have h2 := IH (Ev.getD v 0 - 1) (by omega) (by omega)
    have h3 := rothNumberNat_le 1
    have : Ev.getD v 0 - 1 + 1 = Ev.getD v 0 := by omega
    rw [this] at h1
    omega
  · refine step_sound _ RC v ?_ hgo
    intro m hm
    unfold Rf
    split_ifs with hc
    · rw [hRC m (by omega)] at hc ⊢
      exact IH m (by omega) (by omega)
    · exact rothNumberNat_le m

theorem table_aux : ∀ v, v ≤ 16 → ∀ n < T.length, T.getD n 0 ≤ v → rothNumberNat n ≤ T.getD n 0 := by
  intro v
  induction v with
  | zero =>
    intro hv n hn hT
    have := level_ok 0 (by omega) (fun n _ h => by omega) n hn (by omega)
    omega
  | succ v ih =>
    intro hv n hn hT
    by_cases hlt : T.getD n 0 ≤ v
    · exact ih (by omega) n hn hlt
    · have := level_ok (v + 1) (by omega) (fun m hm hmv => ih (by omega) m hm (by omega)) n hn
        (by omega)
      omega

theorem table (n : ℕ) (hn : n < T.length) : rothNumberNat n ≤ T.getD n 0 :=
  table_aux 16 le_rfl n hn (hT16 n hn)

theorem T_len : T.length = 47 := by decide +kernel

theorem w_valid : SqueezeBench.UpperBoundHolds SqueezeBench.Roth.f w := by
  intro n
  refine le_trans (SqueezeBench.Roth.Upper.V003.f_le_roth n) ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 46
    · have h1 := table n (by rw [T_len]; omega)
      have : w n = T.getD n 0 := by
        simp only [w]; rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; omega
      omega
    · have h45 : rothNumberNat 46 ≤ 16 := by
        have := table 46 (by rw [T_len]; omega)
        have e : T.getD 46 0 = 16 := by decide +kernel
        omega
      have h2 := rothNumberNat_add_le 46 (n - 46)
      have h3 := ih (n - 46) (by omega)
      have e : 46 + (n - 46) = n := by omega
      rw [e] at h2
      have : w n = 16 + w (n - 46) := by
        simp only [w]
        have : n / 46 = (n - 46) / 46 + 1 := by omega
        have h5 : n % 46 = (n - 46) % 46 := by omega
        rw [this, h5]; ring
      omega

/-! ### The obligations -/

theorem valid : SqueezeBench.UpperBoundHolds SqueezeBench.Roth.f record :=
  SqueezeBench.minWith_valid SqueezeBench.Roth.Upper.V007.valid w_valid

theorem improves : SqueezeBench.ImprovesUpper SqueezeBench.Roth.Upper.V007.record record :=
  SqueezeBench.minWith_improves

theorem strict :
    SqueezeBench.StrictlyImprovesUpper SqueezeBench.Roth.nMin
      SqueezeBench.Roth.Upper.V007.record record :=
  SqueezeBench.minWith_strict (nMin := SqueezeBench.Roth.nMin) (n₀ := 92) (by decide)
    (by decide)

end SqueezeBench.Roth.Upper.V008
