import SqueezeBench.Problems.Ramsey3.Records.Lower.V008.Def
import SqueezeBench.Problems.Ramsey3.Records.Lower.V007.Proof

-- Record V008 for Ramsey3, lower direction.
--
-- New ingredients, in V005's language of `Good N m` (a triangle-free graph on `Fin N` whose
-- independent sets have at most `m` vertices):
--
-- * `noK`: a checker that walks a fixed list of vertices and certifies that no `k` of them are
--   pairwise related. It stops as soon as fewer than `k` candidates are left.
-- * three graphs found by satisfiability solvers, given by their adjacency matrices written as
--   one number (bit `n * x + y` says that `x` and `y` are joined): `good_17`, `good_22`, `good_27`.
-- * two circulant graphs, `Z_38(1,3,5,12,19)` and `Z_45(1,3,5,12,19)`. A translation moves a
--   vertex of an independent set to `0`, so only the non-neighbours of `0` have to be walked.
--
-- The rest is V006's: disjoint unions for the base, the fibration for the recursion.

namespace SqueezeBench.Ramsey3.Lower.V008

open SqueezeBench SimpleGraph Finset
open SqueezeBench.Ramsey3.Lower.V005 (GoodOn Good good_mono good_mono_m good_max good_c13 good_c5
  good_fib)
open SqueezeBench.Ramsey3.Lower.V006 (good_union good_wagner good_k35 good_k35_mul)

/-! ## The checker -/

-- `noK r fuel k L = true` certifies that no `k` distinct elements of `L` are pairwise related.
def noK (r : ℕ → ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | _ + 1, 0, _ => false
  | _ + 1, _ + 1, [] => true
  | fuel + 1, k + 1, x :: xs =>
      Nat.blt xs.length k || (noK r fuel k (xs.filter (r x)) && noK r fuel (k + 1) xs)

theorem noK_sound (r : ℕ → ℕ → Bool) : ∀ fuel k (L : List ℕ), noK r fuel k L = true →
    ∀ S : Finset ℕ, (∀ x ∈ S, x ∈ L) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → r x y = true) →
    S.card < k := by
  intro fuel
  induction fuel with
  | zero => intro k L h; simp [noK] at h
  | succ fuel ih =>
    intro k L h S hSL hS
    match k, L with
    | 0, _ => simp [noK] at h
    | k + 1, [] =>
      have : S = ∅ := Finset.eq_empty_of_forall_notMem fun y hy => by simpa using hSL y hy
      simp [this]
    | k + 1, x :: xs =>
      simp only [noK, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
      rcases h with h | ⟨h1, h2⟩
      · have hsub : S ⊆ (x :: xs).toFinset := fun y hy => List.mem_toFinset.mpr (hSL y hy)
        have hc := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
        rw [List.length_cons] at hc
        omega
      · by_cases hx : x ∈ S
        · have hcard := ih k _ h1 (S.erase x) (fun y hy => by
              have hyS := Finset.mem_of_mem_erase hy
              have hyx := Finset.ne_of_mem_erase hy
              exact List.mem_filter.mpr ⟨(List.mem_cons.mp (hSL y hyS)).resolve_left hyx,
                hS x hx y hyS (Ne.symm hyx)⟩)
            (fun y hy z hz => hS y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz))
          rw [Finset.card_erase_of_mem hx] at hcard
          omega
        · exact ih (k + 1) xs h2 S (fun y hy =>
            (List.mem_cons.mp (hSL y hy)).resolve_left fun h => hx (h ▸ hy)) hS

/-! ## From a checked relation to a good graph -/

-- The graph on `Fin n` of a Boolean relation on `ℕ`.
def bg (n : ℕ) (b : ℕ → ℕ → Bool) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun x y : Fin n => b x y = true)

theorem bg_cliqueFree {n : ℕ} {b : ℕ → ℕ → Bool} {F : ℕ}
    (h : noK (fun x y => b x y || b y x) F 3 (List.range n) = true) : (bg n b).CliqueFree 3 := by
  intro S hS
  have hc := noK_sound _ F 3 _ h (S.map Fin.valEmbedding) (fun x hx => by
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact List.mem_range.mpr y.isLt) (fun x hx y hy hxy => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
      have ha := hS.isClique hu hw (fun h => hxy (h ▸ rfl))
      exact Bool.or_eq_true _ _ ▸ ((SimpleGraph.fromRel_adj _ _ _).mp ha).2)
  rw [Finset.card_map, hS.card_eq] at hc
  omega

-- Distinct members of an independent set are unrelated.
theorem bg_indep {n : ℕ} {b : ℕ → ℕ → Bool} {T : Finset (Fin n)}
    (hT : ∀ x ∈ T, ∀ y ∈ T, ¬ (bg n b).Adj x y) {x y : Fin n} (hx : x ∈ T) (hy : y ∈ T)
    (hxy : x ≠ y) : (!(b x y)) = true := by
  have h := hT x hx y hy
  rw [bg, SimpleGraph.fromRel_adj] at h
  cases hb : b x y
  · rfl
  · exact absurd ⟨hxy, Or.inl hb⟩ h

theorem good_of_check (n m : ℕ) (b : ℕ → ℕ → Bool) (F : ℕ)
    (h3 : noK (fun x y => b x y || b y x) F 3 (List.range n) = true)
    (hi : noK (fun x y => !(b x y)) F (m + 1) (List.range n) = true) : Good n m := by
  refine ⟨bg n b, bg_cliqueFree h3, fun T hT => ?_⟩
  have hc := noK_sound _ F (m + 1) _ hi (T.map Fin.valEmbedding) (fun x hx => by
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact List.mem_range.mpr y.isLt) (fun x hx y hy hxy => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
      exact bg_indep hT hu hw (fun h => hxy (h ▸ rfl)))
  rw [Finset.card_map] at hc
  omega

/-! ## The three graphs found by solvers -/

-- The relation whose matrix is the number `A`.
def mat (n A : ℕ) (x y : ℕ) : Bool := A.testBit (n * x + y)

-- 17 vertices, independence number 5: `R(3,6) > 17`.
theorem good_17 : Good 17 5 :=
  good_of_check 17 5 (mat 17 0x1b204ac0017404d204d14051844a8402d84058c063c00a5809d200724010e821c807900) 40
    (by decide +kernel) (by decide +kernel)

-- 22 vertices, independence number 6: `R(3,7) > 22`.
theorem good_22 : Good 22 6 :=
  good_of_check 22 6 (mat 22
    0x11a30013340031e0001a702238402aa808087a001710451510208b2c041a82103c6010544c089c4040a62027d00018e080a644034a80012710065600) 40
    (by decide +kernel) (by decide +kernel)

-- 27 vertices, independence number 7: `R(3,8) > 27`.
theorem good_27 : Good 27 7 :=
  good_of_check 27 7 (mat 27
    0x1981404801f0022528000116e00570440202bc00091494003302082821c80212aa4003c00281c61108068a82082805822241910091582020a01c805139400411a88100cca009d068002e2a0006601501a1844014223204de0000) 40
    (by decide +kernel) (by decide +kernel)

/-! ## Circulant graphs -/

-- `x` and `y` are related when bit `y - x` (mod `n`) of `C` is set.
def cir (n C : ℕ) (x y : ℕ) : Bool := C.testBit ((y + n - x) % n)

theorem shift_eq {n a x : ℕ} (ha : a < n) (hx : x < n) :
    (x + n - a) % n = if a ≤ x then x - a else x + n - a := by
  split_ifs with h
  · rw [show x + n - a = (x - a) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

-- Translating both ends by `-a` keeps their difference.
theorem shift_diff {n a x y : ℕ} (ha : a < n) (hx : x < n) (hy : y < n) :
    ((y + n - a) % n + n - (x + n - a) % n) % n = (y + n - x) % n := by
  have h1 : (x + n - a) % n < n := Nat.mod_lt _ (by omega)
  have h2 : (y + n - a) % n < n := Nat.mod_lt _ (by omega)
  rw [shift_eq h1 h2, shift_eq hx hy, shift_eq ha hx, shift_eq ha hy]
  split_ifs <;> omega

theorem good_of_circulant (n m C : ℕ) (F : ℕ) (L : List ℕ)
    (h3 : noK (fun x y => cir n C x y || cir n C y x) F 3 (List.range n) = true)
    (hL : ∀ d < n, d ≠ 0 → C.testBit d = false → d ∈ L)
    (hi : noK (fun x y => !(cir n C x y)) F m L = true) : Good n m := by
  refine ⟨bg n (cir n C), bg_cliqueFree h3, fun T hT => ?_⟩
  rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  let s : Fin n → ℕ := fun x => ((x : ℕ) + n - a) % n
  have hinj : Set.InjOn s ↑(T.erase a) := by
    intro x _ y _ hxy
    simp only [s, shift_eq a.isLt x.isLt, shift_eq a.isLt y.isLt] at hxy
    have hx := x.isLt
    have hy := y.isLt
    exact Fin.ext (by split_ifs at hxy <;> omega)
  have hc := noK_sound _ F m L hi ((T.erase a).image s) (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      have hne := Finset.ne_of_mem_erase hx
      have hb := bg_indep hT ha (Finset.mem_of_mem_erase hx) hne.symm
      refine hL _ (Nat.mod_lt _ (by have := a.isLt; omega)) ?_ (by simpa [cir] using hb)
      have hv : (x : ℕ) ≠ a := fun h => hne (Fin.ext h)
      have hx := x.isLt
      simp only [s, shift_eq a.isLt x.isLt]
      split_ifs <;> omega) (fun z hz w hw hzw => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      have hb := bg_indep hT (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy)
        (fun h => hzw (h ▸ rfl))
      simpa only [cir, s, shift_diff a.isLt x.isLt y.isLt] using hb)
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem ha] at hc
  omega

-- `Z_38(1,3,5,12,19)`, independence number 9.
theorem good_38 : Good 38 9 :=
  good_of_circulant 38 9 0x2a0408102a 60
    [2, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 34, 36]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- `Z_45(1,3,5,12,19)`, independence number 10.
theorem good_45 : Good 45 10 :=
  good_of_circulant 45 10 0x15020408102a 60
    [2, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 41, 43]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## The base and the recursion -/

theorem good_45_mul (q : ℕ) : Good (45 * q) (10 * q) := by
  induction q with
  | zero => simpa using good_c5 0
  | succ q ih => exact good_union ih good_45

theorem good_tab (r : ℕ) (hr : r < 10) : Good (tab r) r := by
  interval_cases r
  · exact good_c5 0
  · exact good_c5 1
  · exact good_c5 2
  · exact good_wagner
  · exact good_c13 4
  · exact good_17
  · exact good_22
  · exact good_27
  · exact good_k35
  · exact good_38

theorem good_big (m : ℕ) : Good (big m) m := by
  have h := good_union (good_45_mul (m / 10)) (good_tab (m % 10) (Nat.mod_lt _ (by norm_num)))
  rwa [Nat.div_add_mod] at h

theorem good_mix (j m : ℕ) : Good (mix j m) m := by
  induction j with
  | zero => exact good_big m
  | succ j ih =>
    refine good_max ih ?_
    split_ifs with h
    · have h2 := good_union (good_k35_mul (j + 1)) (good_big (m - 8 * (j + 1)))
      rwa [Nat.add_sub_cancel' h] at h2
    · exact good_mono (Nat.zero_le _) ih

theorem good_base (m : ℕ) : Good (base m) m := good_mix 4 m

theorem good_gAux (fuel : ℕ) : ∀ m, Good (gAux fuel m) m := by
  induction fuel with
  | zero => intro m; exact good_base m
  | succ f ih =>
    intro m
    simp only [gAux]
    split_ifs with hm
    · exact good_base m
    · exact good_max (good_base m)
        (good_mono_m (Nat.mul_div_le m 4) (good_fib (ih (m / 4))))

theorem good_g (m : ℕ) : Good (g m) m := good_gAux m m

theorem le_of_forces {k N : ℕ} (hk : nMin ≤ k) (h : Ramsey.Forces N 3 k) :
    g (k - 1) + 1 ≤ N := by
  have hk2 : (2 : ℕ) ≤ k := hk
  by_contra hcon
  obtain ⟨G, hG3, hGi⟩ := good_mono (show N ≤ g (k - 1) by omega) (good_g (k - 1))
  rcases h G with ⟨S, hS⟩ | ⟨T, hT⟩
  · exact hG3 S hS
  · have hc := hGi T (SqueezeBench.Ramsey3.Lower.V005.indep_of_isClique_compl hT.isClique)
    rw [hT.card_eq] at hc
    omega

theorem v_valid : SqueezeBench.LowerBoundHolds SqueezeBench.Ramsey3.f v :=
  pin_lowerBoundHolds fun _ hk => le_f hk fun _ h => le_of_forces hk h

theorem valid : SqueezeBench.LowerBoundHolds SqueezeBench.Ramsey3.f record :=
  SqueezeBench.maxWith_valid SqueezeBench.Ramsey3.Lower.V007.valid v_valid

theorem improves : SqueezeBench.ImprovesLower SqueezeBench.Ramsey3.Lower.V007.record record :=
  SqueezeBench.maxWith_improves

theorem strict :
    SqueezeBench.StrictlyImprovesLower SqueezeBench.Ramsey3.nMin SqueezeBench.Ramsey3.Lower.V007.record record :=
  SqueezeBench.maxWith_strict (nMin := SqueezeBench.Ramsey3.nMin) (n₀ := 6) (by decide) (by decide)

end SqueezeBench.Ramsey3.Lower.V008
