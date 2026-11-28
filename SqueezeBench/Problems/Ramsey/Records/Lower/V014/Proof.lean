import SqueezeBench.Problems.Ramsey.Records.Lower.V014.Def
import SqueezeBench.Problems.Ramsey.Records.Lower.V013.Proof

namespace SqueezeBench.Ramsey.Lower.V014

open SqueezeBench SimpleGraph

/-! ## The Paley graph on 109 vertices, with Euler's criterion as the residue test -/

-- `z` is a nonzero square mod 109 iff `z^54 ≡ 1 (mod 109)`.
def qr (z : ℕ) : Bool := z ^ 54 % 109 == 1

def pal (x y : ℕ) : Bool := qr ((y % 109 + 109 - x % 109) % 109)

def palc (x y : ℕ) : Bool := !(x % 109 == y % 109) && !(pal x y)

-- The common neighbourhood of `0` and `1`.
def tList : List ℕ :=
  [4, 5, 16, 21, 22, 26, 27, 28, 29, 35, 36, 46, 49, 61, 64, 74, 75, 81, 82, 83, 84, 88, 89, 94, 105, 106]

theorem qr_zero : qr 0 = false := by decide

-- `−1` is a residue: the residues are closed under negation.
theorem qr_neg_fin : ∀ d : Fin 109, qr ((109 - (d : ℕ)) % 109) = qr d := by decide +kernel

-- `2` is a non-residue: multiplying by it swaps residues and non-residues.
theorem qr_two_fin : ∀ d : Fin 109, (d : ℕ) ≠ 0 → qr (2 * (d : ℕ) % 109) = !(qr d) := by
  decide +kernel

-- A residue has a residue inverse (Fermat: `p^107` inverts `p`).
theorem inv_fin : ∀ p : Fin 109, qr p = true →
    (p : ℕ) * ((p : ℕ) ^ 107 % 109) % 109 = 1 ∧ qr ((p : ℕ) ^ 107 % 109) = true := by
  decide +kernel

theorem tmem_fin : ∀ z : Fin 109, qr z = true → qr (((z : ℕ) + 109 - 1) % 109) = true →
    (z : ℕ) ∈ tList := by
  decide +kernel

-- The common neighbourhood of `0` and `1` carries no `K₅`.
theorem t_k5_free : V008.cliqueFree pal 30 5 tList = true := by decide +kernel

-- Multiplying by a residue preserves residues: Euler's criterion is multiplicative.
theorem qr_mul {u : ℕ} (hu : qr u = true) (z : ℕ) : qr (u * z % 109) = qr z := by
  have hu' : u ^ 54 % 109 = 1 := by simpa [qr] using hu
  have h : (u * z % 109) ^ 54 % 109 = z ^ 54 % 109 := by
    rw [← Nat.pow_mod, Nat.mul_pow, Nat.mul_mod, hu', Nat.one_mul, Nat.mod_mod]
  simp only [qr, h]

-- `u·y − u·x ≡ u·(y − x)` mod 109, with natural subtraction.
theorem mul_diff {u x y : ℕ} (hx : x < 109) (hy : y < 109) :
    (u * y % 109 + 109 - u * x % 109) % 109 = u * ((y + 109 - x) % 109) % 109 := by
  have h1 : u * x % 109 ≤ u * y % 109 + 109 := by
    have := Nat.mod_lt (u * x) (by norm_num : 109 > 0); omega
  have h2 : x ≤ y + 109 := by omega
  have key : (((u * y % 109 + 109 - u * x % 109) % 109 : ℕ) : ZMod 109) =
      ((u * ((y + 109 - x) % 109) % 109 : ℕ) : ZMod 109) := by
    simp only [ZMod.natCast_mod, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self]
    ring
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp key
  rwa [Nat.mod_mod, Nat.mod_mod] at this

theorem pal_irrefl : ∀ a, pal a a = false := by
  intro a
  simp only [pal]
  rw [show (a % 109 + 109 - a % 109) % 109 = 0 from by omega]
  exact qr_zero

theorem pal_symm : ∀ p q, pal p q = true → pal q p = true := by
  intro p q h
  simp only [pal] at h ⊢
  rw [show (p % 109 + 109 - q % 109) % 109 = (109 - (q % 109 + 109 - p % 109) % 109) % 109 from
    by omega]
  have := qr_neg_fin ⟨(q % 109 + 109 - p % 109) % 109, Nat.mod_lt _ (by norm_num)⟩
  simp only at this
  rw [this]
  exact h

-- Translation is an automorphism.
theorem pal_translate {a x y : ℕ} (ha : a < 109) (hx : x < 109) (hy : y < 109) :
    pal ((x + 109 - a) % 109) ((y + 109 - a) % 109) = pal x y := by
  simp only [pal, Nat.mod_mod]
  congr 1
  omega

-- Multiplication by a residue is an automorphism.
theorem pal_mul {u x y : ℕ} (hu : qr u = true) (hx : x < 109) (hy : y < 109) :
    pal (u * x % 109) (u * y % 109) = pal x y := by
  simp only [pal, Nat.mod_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  rw [mul_diff hx hy, qr_mul hu]

theorem qr_of_pal {a x : ℕ} (ha : a < 109) (hx : x < 109) (h : pal a x = true) :
    qr ((x + 109 - a) % 109) = true := by
  simpa only [pal, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hx] using h

-- No `K₇` in the Paley graph: through `a`, translate to `0`, then multiply the resulting
-- `K₆` inside the residues so that one of its vertices becomes `1`; the remaining `K₅` lies
-- in the common neighbourhood of `0` and `1`, which the checker rules out.
theorem pal_key : ∀ T : Finset ℕ, (∀ x ∈ T, x < 109) →
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → pal x y = true) → T.card ≤ 6 := by
  intro T hT hadj
  by_contra hc
  obtain ⟨a, ha⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  have haL : a < 109 := hT a ha
  have hinj1 : Set.InjOn (fun x => (x + 109 - a) % 109) ↑(T.erase a) := by
    intro x hx y hy hxy
    have hxL := hT x (Finset.mem_of_mem_erase hx)
    have hyL := hT y (Finset.mem_of_mem_erase hy)
    simp only at hxy
    omega
  have hT1card : ((T.erase a).image (fun x => (x + 109 - a) % 109)).card = T.card - 1 := by
    rw [Finset.card_image_of_injOn hinj1, Finset.card_erase_of_mem ha]
  have hT1L : ∀ z ∈ (T.erase a).image (fun x => (x + 109 - a) % 109), z < 109 := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    exact Nat.mod_lt _ (by norm_num)
  have hT1qr : ∀ z ∈ (T.erase a).image (fun x => (x + 109 - a) % 109), qr z = true := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact qr_of_pal haL (hT x (Finset.mem_of_mem_erase hx))
      (hadj a ha x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm)
  have hT1adj : ∀ z ∈ (T.erase a).image (fun x => (x + 109 - a) % 109),
      ∀ w ∈ (T.erase a).image (fun x => (x + 109 - a) % 109), z ≠ w → pal z w = true := by
    intro z hz w hw hzw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    have hxy : x ≠ y := by rintro rfl; exact hzw rfl
    rw [pal_translate haL (hT x (Finset.mem_of_mem_erase hx)) (hT y (Finset.mem_of_mem_erase hy))]
    exact hadj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
  obtain ⟨p, hp⟩ : ((T.erase a).image (fun x => (x + 109 - a) % 109)).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hpL := hT1L p hp
  obtain ⟨hpu, hu⟩ := inv_fin ⟨p, hpL⟩ (hT1qr p hp)
  simp only at hpu hu
  have hinj2 : Set.InjOn (fun x => p ^ 107 % 109 * x % 109)
      ↑(((T.erase a).image (fun x => (x + 109 - a) % 109)).erase p) := by
    intro x hx y hy hxy
    have hxL := hT1L x (Finset.mem_of_mem_erase hx)
    have hyL := hT1L y (Finset.mem_of_mem_erase hy)
    simp only at hxy
    have key : ∀ z, (p * (p ^ 107 % 109) * z) % 109 = z % 109 := by
      intro z
      rw [Nat.mul_mod, hpu, Nat.one_mul, Nat.mod_mod]
    have h1 : (p * (p ^ 107 % 109) * x) % 109 = (p * (p ^ 107 % 109) * y) % 109 := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_mod, hxy, ← Nat.mul_mod]
    rw [key, key, Nat.mod_eq_of_lt hxL, Nat.mod_eq_of_lt hyL] at h1
    exact h1
  have hT2card : ((((T.erase a).image (fun x => (x + 109 - a) % 109)).erase p).image
      (fun x => p ^ 107 % 109 * x % 109)).card = T.card - 2 := by
    rw [Finset.card_image_of_injOn hinj2, Finset.card_erase_of_mem hp, hT1card]
    omega
  have hcard := V008.cliqueFree_sound pal 30 5 tList t_k5_free
    ((((T.erase a).image (fun x => (x + 109 - a) % 109)).erase p).image
      (fun x => p ^ 107 % 109 * x % 109)) ?_ ?_
  · omega
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hxL := hT1L x (Finset.mem_of_mem_erase hx)
    refine tmem_fin ⟨p ^ 107 % 109 * x % 109, Nat.mod_lt _ (by norm_num)⟩ ?_ ?_
    · simp only
      rw [qr_mul hu]
      exact hT1qr x (Finset.mem_of_mem_erase hx)
    · simp only
      have hpx := hT1adj p hp x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm
      rw [show p ^ 107 % 109 * x % 109 + 109 - 1 = p ^ 107 % 109 * x % 109 + 109 -
        p ^ 107 % 109 * p % 109 from by rw [Nat.mul_comm (p ^ 107 % 109) p, hpu],
        mul_diff hpL hxL, qr_mul hu]
      exact qr_of_pal hpL hxL hpx
  · intro z hz w hw hzw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    have hxy : x ≠ y := by rintro rfl; exact hzw rfl
    rw [pal_mul hu (hT1L x (Finset.mem_of_mem_erase hx)) (hT1L y (Finset.mem_of_mem_erase hy))]
    exact hT1adj x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy

-- The complement: multiplying by the non-residue `2` turns its cliques into cliques of `pal`.
theorem palc_key : ∀ T : Finset ℕ, (∀ x ∈ T, x < 109) →
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → palc x y = true) → T.card ≤ 6 := by
  intro T hT hadj
  have hinj : Set.InjOn (fun x => 2 * x % 109) ↑T := by
    intro x hx y hy hxy
    have := hT x hx
    have := hT y hy
    simp only at hxy
    omega
  have := pal_key (T.image (fun x => 2 * x % 109)) ?_ ?_
  · rwa [Finset.card_image_of_injOn hinj] at this
  · intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    exact Nat.mod_lt _ (by norm_num)
  · intro z hz w hw hzw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    have hxy : x ≠ y := by rintro rfl; exact hzw rfl
    have hxL := hT x hx
    have hyL := hT y hy
    have h := hadj x hx y hy hxy
    simp only [palc, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
    have hfalse : qr ((y + 109 - x) % 109) = false := by
      simpa only [pal, Nat.mod_eq_of_lt hxL, Nat.mod_eq_of_lt hyL] using h.2
    have hne : (y + 109 - x) % 109 ≠ 0 := by omega
    simp only [pal, Nat.mod_mod]
    rw [show (2 * y % 109 + 109 - 2 * x % 109) % 109 = 2 * ((y + 109 - x) % 109) % 109 from
      by omega]
    have := qr_two_fin ⟨(y + 109 - x) % 109, Nat.mod_lt _ (by norm_num)⟩ hne
    simp only at this
    rw [this, hfalse]
    rfl

private def G (N : ℕ) : SimpleGraph (Fin N) where
  Adj x y := pal x.val y.val = true
  symm := ⟨fun _ _ h => pal_symm _ _ h⟩
  loopless := ⟨fun x h => by rw [pal_irrefl] at h; exact Bool.noConfusion h⟩

private theorem witness_bound : 110 ≤ f 7 := by
  refine le_f (by decide) ?_
  intro N hN
  by_contra hcon
  have hN109 : N ≤ 109 := by omega
  rcases hN (G N) with ⟨S, hS⟩ | ⟨T, hT⟩
  · have hcard := pal_key (S.image (fun z : Fin N => z.val)) ?_ ?_
    · rw [Finset.card_image_of_injective _ Fin.val_injective, hS.card_eq] at hcard
      omega
    · intro x hx
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
      exact lt_of_lt_of_le z.isLt hN109
    · intro x hx y hy hxy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      have hzw : z ≠ w := by rintro rfl; exact hxy rfl
      exact hS.isClique hz hw hzw
  · have hcard := palc_key (T.image (fun z : Fin N => z.val)) ?_ ?_
    · rw [Finset.card_image_of_injective _ Fin.val_injective, hT.card_eq] at hcard
      omega
    · intro x hx
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
      exact lt_of_lt_of_le z.isLt hN109
    · intro x hx y hy hxy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      have hzw : z ≠ w := by rintro rfl; exact hxy rfl
      have hzl : z.val < 109 := lt_of_lt_of_le z.isLt hN109
      have hwl : w.val < 109 := lt_of_lt_of_le w.isLt hN109
      have hadj := hT.isClique hz hw hzw
      rw [compl_adj] at hadj
      simp only [palc, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
      exact ⟨by omega, (Bool.not_eq_true _).mp hadj.2⟩

theorem valid : SqueezeBench.LowerBoundHolds SqueezeBench.Ramsey.f record :=
  SqueezeBench.patch_valid SqueezeBench.Ramsey.Lower.V013.valid witness_bound

theorem improves : SqueezeBench.ImprovesLower SqueezeBench.Ramsey.Lower.V013.record record :=
  SqueezeBench.patch_improves (by decide +kernel)

theorem strict :
    SqueezeBench.StrictlyImprovesLower SqueezeBench.Ramsey.nMin SqueezeBench.Ramsey.Lower.V013.record record :=
  SqueezeBench.patch_strict (by decide) (by decide +kernel)

end SqueezeBench.Ramsey.Lower.V014
