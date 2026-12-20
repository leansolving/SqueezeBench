import SqueezeBench.Problems.Ramsey.Records.Upper.V003.Def
import SqueezeBench.Problems.Ramsey.Records.Upper.V002.Proof
import SqueezeBench.Problems.Ramsey3.Records.Upper.V003.Proof

/-! Record V003 for Ramsey, upper direction: the three obligations.
Keep the statements as written; they are copied from `Challenges/Ramsey/Upper/V003.lean`.

Contents:
1. `forcesOn_walkerBnd`: degree-bounded counting inequality reusing `V002`'s
   `codeg_adj_lt`, `commonNon_lt`, `codeg_nonadj_eq`, and `sum_codeg`.
2. `forcesOn_5_5_57`: no `srg(57, 28, 13, 14)` exists (Seidel matrix `S² = 57 I_{58}`,
   4-square block reduction from `58` linear forms to `2` forms over `ℚ`, mod `19` descent).
3. `r3Bound_forces`: off-diagonal `R(3, k)` cap reusing `Ramsey3.Upper.V002` and `V003`.
4. `rows_forces` and obligations `valid`, `improves`, `strict` (witness `n₀ = 5: 58 → 57`). -/

namespace SqueezeBench.Ramsey.Upper.V003

open SqueezeBench SimpleGraph Finset

/-! ## Section 1: Degree bounds and `forcesOn_walkerBnd` -/

theorem forcesOn_induce {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {s t x : ℕ} (hx : ForcesOn x s t) (hle : x ≤ Fintype.card V)
    (hG : ∀ S : Finset V, ¬ G.IsNClique s S) (hG' : ∀ T : Finset V, ¬ Gᶜ.IsNClique t T) :
    False := by
  obtain ⟨U, -, hUcard⟩ := Finset.exists_subset_card_eq (show x ≤ (Finset.univ : Finset V).card by
    rw [Finset.card_univ]; exact hle)
  have hcardU : x ≤ Fintype.card ((U : Finset V) : Set V) := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact hUcard.ge
  rcases hx (G.induce ((U : Finset V) : Set V)) hcardU with ⟨S, hS⟩ | ⟨T, hT⟩
  · rw [isNClique_induce_iff] at hS; exact hG _ hS
  · rw [← induce_compl, isNClique_induce_iff] at hT; exact hG' _ hT

theorem degree_lt_of_forcesOn {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {R1 s t : ℕ} (hR1 : ForcesOn R1 (s + 1) (t + 2))
    (hG : ∀ S : Finset V, ¬ G.IsNClique (s + 2) S) (hG' : ∀ T : Finset V, ¬ Gᶜ.IsNClique (t + 2) T)
    (u : V) : G.degree u < R1 := by
  by_contra h; push Not at h
  set X : Finset V := G.neighborFinset u with hX
  have hc : R1 ≤ Fintype.card ((X : Finset V) : Set V) := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe, hX, card_neighborFinset_eq_degree]; exact h
  rcases hR1 (G.induce ((X : Finset V) : Set V)) hc with ⟨S, hS⟩ | ⟨T, hT⟩
  · rw [isNClique_induce_iff] at hS
    have h1 : G.IsNClique (s + 2) (insert u (S.map (Function.Embedding.subtype _))) := by
      refine hS.insert ?_
      intro b hb
      simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hb
      obtain ⟨w, _, rfl⟩ := hb
      exact (mem_neighborFinset G u w.1).mp w.2
    exact hG _ h1
  · rw [← induce_compl, isNClique_induce_iff] at hT
    exact hG' _ hT

theorem degree_ge_of_forcesOn {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {R2 s t : ℕ} (hR2 : ForcesOn R2 (s + 2) (t + 1))
    (hG : ∀ S : Finset V, ¬ G.IsNClique (s + 2) S) (hG' : ∀ T : Finset V, ¬ Gᶜ.IsNClique (t + 2) T)
    (u : V) : Fintype.card V - R2 ≤ G.degree u := by
  have hlt : Gᶜ.degree u < R2 :=
    degree_lt_of_forcesOn Gᶜ (V002.forcesOn_symm hR2) hG' (by rwa [compl_compl]) u
  have hsum : G.degree u + Gᶜ.degree u + 1 = Fintype.card V := by
    have h1 := G.degree_compl u
    have h2 : G.degree u < Fintype.card V := G.degree_lt_card_verts u
    omega
  omega

/-- The quadratic identity from `V002` written for `3·(V·S - D²)`. -/
theorem walker_quad_le {A C V D S N Xa Xb Sdn : ℕ}
    (hC1 : C + 1 < V)
    (h1 : S = Xa + Xb + D)
    (h2 : Xa + D ≤ A * D)
    (h3 : Xb + V * N ≤ 2 * Sdn + (C + 1) * N)
    (h4 : Sdn + S + D = V * D)
    (h5 : N + D + V = V * V)
    (h6 : D * D ≤ V * S) :
    3 * (D : ℤ) * D + ((V - C - 1 : ℕ) : ℤ) * ((V - 1 : ℕ) : ℤ) * V * V
      ≤ ((A + 3 * V - C - 3 : ℕ) : ℤ) * V * D := by
  have hsub1 : ((V - C - 1 : ℕ) : ℤ) = (V : ℤ) - C - 1 := by omega
  have hsub2 : ((V - 1 : ℕ) : ℤ) = (V : ℤ) - 1 := by omega
  have hsub3 : ((A + 3 * V - C - 3 : ℕ) : ℤ) = (A : ℤ) + 3 * V - C - 3 := by omega
  rw [hsub1, hsub2, hsub3]
  zify at h1 h2 h3 h4 h5 h6
  have hN : (N : ℤ) = V * V - D - V := by linarith
  have hSdn : (Sdn : ℤ) = V * D - S - D := by linarith
  rw [hN, hSdn] at h3
  have k1 : 3 * (S : ℤ) ≤ ((A : ℤ) + 3 * V - C - 3) * D - ((V : ℤ) - C - 1) * (V - 1) * V := by
    linarith
  have k2 : (V : ℤ) * (3 * S) ≤ (V : ℤ) * (((A : ℤ) + 3 * V - C - 3) * D - ((V : ℤ) - C - 1) * (V - 1) * V) :=
    mul_le_mul_of_nonneg_left k1 (by positivity)
  linarith [k2, h6]

theorem critBnd_arith {A C R1 R2 V D : ℕ}
    (hcrit : critBnd A C R1 R2 V = true)
    (hhi : D ≤ V * (R1 - 1))
    (hDlo : V * (V - R2) ≤ D)
    (hquad : C + 1 < V →
      3 * (D : ℤ) * D + ((V - C - 1 : ℕ) : ℤ) * ((V - 1 : ℕ) : ℤ) * V * V
        ≤ ((A + 3 * V - C - 3 : ℕ) : ℤ) * V * D) : False := by
  unfold critBnd at hcrit
  dsimp only at hcrit
  by_cases h0 : R1 = 0
  · simp [h0] at hcrit
  · have hbne : (R1 == 0) = false := by simp [h0]
    simp only [hbne, Bool.false_eq_true, ↓reduceIte] at hcrit
    by_cases hV1 : V ≤ 1
    · have hble : Nat.ble V 1 = true := Nat.ble_eq.mpr hV1
      simp [hble] at hcrit
    · have hble : Nat.ble V 1 = false := by
        cases h : V.ble 1
        · rfl
        · exfalso; have := Nat.ble_eq.mp h; omega
      simp only [hble, Bool.false_eq_true, ↓reduceIte] at hcrit
      by_cases h1 : R1 - 1 < V - R2
      · have hVpos : 0 < V := by omega
        have hlt : V * (R1 - 1) < V * (V - R2) := Nat.mul_lt_mul_of_pos_left h1 hVpos
        omega
      · have hblt1 : Nat.blt (R1 - 1) (V - R2) = false := by
          cases h : (R1 - 1).blt (V - R2)
          · rfl
          · exfalso; have := Nat.blt_eq.mp h; omega
        simp only [hblt1, Bool.false_eq_true, ↓reduceIte] at hcrit
        by_cases h2 : V ≤ C + 1
        · have hble2 : Nat.ble V (C + 1) = true := Nat.ble_eq.mpr h2
          simp [hble2] at hcrit
        · have hble2 : Nat.ble V (C + 1) = false := by
            cases h : V.ble (C + 1)
            · rfl
            · exfalso; have := Nat.ble_eq.mp h; omega
          simp only [hble2, Bool.false_eq_true, ↓reduceIte] at hcrit
          have hC1 : C + 1 < V := by omega
          have hVpos : (0 : ℤ) < V := by omega
          have hq := hquad hC1
          set b : ℤ := ((A + 3 * V - C - 3 : ℕ) : ℤ)
          set vc : ℤ := ((V - C - 1 : ℕ) : ℤ) * ((V - 1 : ℕ) : ℤ)
          set hi : ℤ := ((R1 - 1 : ℕ) : ℤ)
          have hq' : 3 * (D : ℤ) * D + vc * (V * V) ≤ b * V * D := by linarith
          split_ifs at hcrit with hd hb2
          · have hd' : (A + 3 * V - C - 3) * (A + 3 * V - C - 3) < 12 * ((V - C - 1) * (V - 1)) := by
              exact Nat.blt_eq.mp hd
            have hdz : b * b < 12 * vc := by dsimp only [b, vc]; exact_mod_cast hd'
            have hsq : 0 ≤ (6 * (D : ℤ) - b * V) ^ 2 := sq_nonneg _
            have hpos : 0 < (V : ℤ) ^ 2 * (12 * vc - b * b) := mul_pos (by positivity) (by linarith only [hdz])
            have hkey : (6 * (D : ℤ) - b * V) ^ 2 + (V : ℤ) ^ 2 * (12 * vc - b * b)
                = 12 * (3 * (D : ℤ) * D + vc * (V * V) - b * V * D) := by ring
            linarith only [hkey, hsq, hpos, hq']
          · have hb2' : 6 * (R1 - 1) ≤ A + 3 * V - C - 3 := Nat.ble_eq.mp hb2
            have hf2' : (A + 3 * V - C - 3) * (R1 - 1) < 3 * (R1 - 1) * (R1 - 1) + (V - C - 1) * (V - 1) :=
              Nat.blt_eq.mp hcrit
            have hb2z : 6 * hi ≤ b := by dsimp only [b, hi]; exact_mod_cast hb2'
            have hf2z : b * hi < 3 * hi * hi + vc := by dsimp only [b, hi, vc]; exact_mod_cast hf2'
            have hDz : (D : ℤ) ≤ V * hi := by dsimp only [hi]; exact_mod_cast hhi
            have hVb : 6 * ((V : ℤ) * hi) ≤ (V : ℤ) * b := by
              have := mul_le_mul_of_nonneg_left hb2z hVpos.le; linarith only [this]
            have hd2 : 0 ≤ ((V : ℤ) * hi - D) * (b * V - 3 * D - 3 * V * hi) :=
              mul_nonneg (by linarith only [hDz]) (by linarith only [hDz, hVb])
            have hpos : 0 < (V : ℤ) * V * (3 * hi * hi + vc - b * hi) :=
              mul_pos (mul_pos hVpos hVpos) (by linarith only [hf2z])
            have hkey : ((V : ℤ) * hi - D) * (b * V - 3 * D - 3 * V * hi)
                + (V : ℤ) * V * (3 * hi * hi + vc - b * hi)
                = 3 * (D : ℤ) * D + vc * (V * V) - b * V * D := by ring
            linarith only [hkey, hd2, hpos, hq']

/-- Shared counting bookkeeping for a graph on `n` vertices avoiding `K_{s+2}` and `I_{t+2}`. -/
theorem ramsey_stats {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {A C s t : ℕ}
    (hA : ForcesOn A s (t + 2)) (hC : ForcesOn C (s + 2) t)
    (hG : ∀ S : Finset V, ¬ G.IsNClique (s + 2) S) (hG' : ∀ T : Finset V, ¬ Gᶜ.IsNClique (t + 2) T) :
    ∃ (Xa Xb Sdn N : ℕ),
      let D := ∑ u, G.degree u
      let S := ∑ u, G.degree u * G.degree u
      let n := Fintype.card V
      S = Xa + Xb + D ∧
      Xa + D ≤ A * D ∧
      Xb + n * N ≤ 2 * Sdn + (C + 1) * N ∧
      Sdn + S + D = n * D ∧
      N + D + n = n * n ∧
      D * D ≤ n * S ∧
      (Xa + D = A * D → ∀ u v, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card + 1 = A) ∧
      (Xb + n * N = 2 * Sdn + (C + 1) * N →
        ∀ u v, u ≠ v → ¬ G.Adj u v →
          (G.neighborFinset u ∩ G.neighborFinset v).card + n = G.degree u + G.degree v + C + 1) := by
  classical
  set n := Fintype.card V with hn
  let a : V → V → ℕ := fun u v => if G.Adj u v then 1 else 0
  let b : V → V → ℕ := fun u v => if v ≠ u ∧ ¬ G.Adj u v then 1 else 0
  let e : V → V → ℕ := fun u v => if v = u then 1 else 0
  let cd : V → V → ℕ := fun u v => (G.neighborFinset u ∩ G.neighborFinset v).card
  have hsplit : ∀ u v, e u v + a u v + b u v = 1 := by
    intro u v; simp only [a, b, e]
    by_cases h1 : v = u
    · subst h1; simp
    · by_cases h2 : G.Adj u v <;> simp [h1, h2]
  have hb_symm : ∀ u v, b u v = b v u := by
    intro u v; simp only [b, G.adj_comm u v, ne_comm]
  have hsum_e : ∀ u, ∑ v, e u v = 1 := fun u => by simp [e]
  have hsum_a : ∀ u, ∑ v, a u v = G.degree u := fun u => (V002.degree_eq_sum G u).symm
  have hadj : ∀ u v, a u v * (cd u v + 1) ≤ a u v * A := by
    intro u v; simp only [a]
    split_ifs with h
    · have := V002.codeg_adj_lt G hA hG hG' h; simp only [cd]; omega
    · simp
  have hnon : ∀ u v, b u v * (cd u v + n) ≤ b u v * (G.degree u + G.degree v + C + 1) := by
    intro u v; simp only [b]
    split_ifs with h
    · have h1 := V002.commonNon_lt G hC hG hG' (Ne.symm h.1) h.2
      have h2 := V002.codeg_nonadj_eq G (Ne.symm h.1) h.2
      simp only [cd, one_mul]; omega
    · simp
  let D := ∑ u, G.degree u
  let S := ∑ u, G.degree u * G.degree u
  let N := ∑ u, ∑ v, b u v
  let Xa := ∑ u, ∑ v, a u v * cd u v
  let Xb := ∑ u, ∑ v, b u v * cd u v
  let Sdn := ∑ u, G.degree u * ∑ v, b u v
  have h1 : S = Xa + Xb + D := by
    have := V002.sum_codeg G
    show S = Xa + Xb + D
    dsimp only [S, Xa, Xb, D]
    rw [← this, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    have hs : ∑ v, cd u v = ∑ v, (e u v + a u v + b u v) * cd u v :=
      Finset.sum_congr rfl fun v _ => by rw [hsplit, one_mul]
    rw [hs]
    have he : ∑ v, e u v * cd u v = G.degree u := by
      simp [e, cd, card_neighborFinset_eq_degree]
    calc ∑ v, (e u v + a u v + b u v) * cd u v
        = ∑ v, (e u v * cd u v + (a u v * cd u v + b u v * cd u v)) :=
          Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ v, e u v * cd u v + ∑ v, (a u v * cd u v + b u v * cd u v) := Finset.sum_add_distrib
      _ = ∑ v, (a u v * cd u v + b u v * cd u v) + G.degree u := by rw [he, add_comm]
  have h2u : ∀ u, ∑ v, a u v * cd u v + G.degree u ≤ A * G.degree u := by
    intro u
    rw [← hsum_a, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := hadj u v; rw [mul_add, mul_one, mul_comm (a u v) A] at this; exact this
  have h2 : Xa + D ≤ A * D := by
    dsimp only [Xa, D]; rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => h2u u
  have h3u : ∀ u, ∑ v, b u v * cd u v + n * ∑ v, b u v
      ≤ G.degree u * ∑ v, b u v + ∑ v, b u v * G.degree v + (C + 1) * ∑ v, b u v := by
    intro u
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := hnon u v; linear_combination this
  have hswap : ∑ u, ∑ v, b u v * G.degree v = Sdn := by
    dsimp only [Sdn]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [hb_symm, mul_comm]
  have h3 : Xb + n * N ≤ 2 * Sdn + (C + 1) * N := by
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => h3u u
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hswap,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    change Xb + n * N ≤ Sdn + Sdn + (C + 1) * N at hsum
    linarith
  have hcount : ∀ u, ∑ v, b u v + G.degree u + 1 = n := by
    intro u
    have hs : ∑ v, (e u v + a u v + b u v) = n := by simp only [hsplit]; simp [hn]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_e, hsum_a] at hs; omega
  have h4 : Sdn + S + D = n * D := by
    dsimp only [Sdn, S, D]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_; rw [← hcount u]; ring
  have h5 : N + D + n = n * n := by
    have hs : ∑ u : V, (∑ v, b u v + G.degree u + 1) = ∑ u : V, n :=
      Finset.sum_congr rfl fun u _ => hcount u
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hs
    dsimp only [N, D]; rw [← hn] at hs; linarith
  have h6 : D * D ≤ n * S := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun u => G.degree u)
    simp only [Finset.card_univ, sq] at this
    dsimp only [D, S]; rw [hn]; exact this
  have hEqA : Xa + D = A * D → ∀ u v, G.Adj u v → cd u v + 1 = A := by
    intro heq u v huv
    have hsum1 : ∑ x : V, (∑ y, a x y * cd x y + G.degree x) = ∑ x : V, A * G.degree x := by
      dsimp only [Xa, D] at heq
      rwa [← Finset.sum_add_distrib, Finset.mul_sum] at heq
    have hu := (Finset.sum_eq_sum_iff_of_le (fun x _ => h2u x)).mp hsum1 u (Finset.mem_univ u)
    rw [← hsum_a, Finset.mul_sum, ← Finset.sum_add_distrib] at hu
    have hv := (Finset.sum_eq_sum_iff_of_le (fun y _ => by
      have := hadj u y; rw [mul_add, mul_one, mul_comm (a u y) A] at this; exact this)).mp hu v (Finset.mem_univ v)
    simp only [a, huv, ↓reduceIte, one_mul, mul_one] at hv
    exact hv
  have hEqB : Xb + n * N = 2 * Sdn + (C + 1) * N →
      ∀ u v, u ≠ v → ¬ G.Adj u v → cd u v + n = G.degree u + G.degree v + C + 1 := by
    intro heq u v hne huv
    have hsum1 : ∑ x : V, (∑ y, b x y * cd x y + n * ∑ y, b x y)
        = ∑ x : V, (G.degree x * ∑ y, b x y + ∑ y, b x y * G.degree y + (C + 1) * ∑ y, b x y) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hswap,
        ← Finset.mul_sum, ← Finset.mul_sum]
      change Xb + n * N = Sdn + Sdn + (C + 1) * N
      linarith
    have hu := (Finset.sum_eq_sum_iff_of_le (fun x _ => h3u x)).mp hsum1 u (Finset.mem_univ u)
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hu
    have hv := (Finset.sum_eq_sum_iff_of_le (fun y _ => by
      have := hnon u y; linear_combination this)).mp hu v (Finset.mem_univ v)
    have hbuv : b u v = 1 := by simp [b, Ne.symm hne, huv]
    simp only [hbuv, one_mul, mul_one] at hv
    linarith
  exact ⟨Xa, Xb, Sdn, N, h1, h2, h3, h4, h5, h6, hEqA, hEqB⟩

theorem forcesOn_critBnd {A C R1 R2 s t x : ℕ}
    (hA : ForcesOn A s (t + 2)) (hC : ForcesOn C (s + 2) t)
    (hR1 : ForcesOn R1 (s + 1) (t + 2)) (hR2 : ForcesOn R2 (s + 2) (t + 1))
    (hcrit : critBnd A C R1 R2 x = true) : ForcesOn x (s + 2) (t + 2) := by
  intro V _ _ G hcard
  classical
  by_contra hcon; push Not at hcon
  obtain ⟨hG, hG'⟩ := hcon
  obtain ⟨U, -, hUcard⟩ := Finset.exists_subset_card_eq (show x ≤ (Finset.univ : Finset V).card by
    rw [Finset.card_univ]; exact hcard)
  let G' := G.induce ((U : Finset V) : Set V)
  have hcardU : Fintype.card ((U : Finset V) : Set V) = x := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact hUcard
  have hG1 : ∀ S, ¬ G'.IsNClique (s + 2) S := fun S hS => by
    rw [isNClique_induce_iff] at hS; exact hG _ hS
  have hG2 : ∀ T, ¬ G'ᶜ.IsNClique (t + 2) T := fun T hT => by
    rw [← induce_compl, isNClique_induce_iff] at hT; exact hG' _ hT
  obtain ⟨Xa, Xb, Sdn, N, h1, h2, h3, h4, h5, h6, _, _⟩ := ramsey_stats G' hA hC hG1 hG2
  rw [hcardU] at h3 h4 h5 h6
  have hptLo : ∀ u : ((U : Finset V) : Set V), x - R2 ≤ G'.degree u := fun u => by
    have := degree_ge_of_forcesOn G' hR2 hG1 hG2 u; rwa [hcardU] at this
  have hDlo : x * (x - R2) ≤ ∑ u, G'.degree u := by
    have hs := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset ((U : Finset V) : Set V))) => hptLo u
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardU] at hs
    exact hs
  have hptHi : ∀ u : ((U : Finset V) : Set V), G'.degree u ≤ R1 - 1 := fun u => by
    have := degree_lt_of_forcesOn G' hR1 hG1 hG2 u; omega
  have hDhi : ∑ u, G'.degree u ≤ x * (R1 - 1) := by
    have hs := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset ((U : Finset V) : Set V))) => hptHi u
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardU] at hs
    exact hs
  exact critBnd_arith hcrit hDhi hDlo
    (fun hC1 => walker_quad_le hC1 h1 h2 h3 h4 h5 h6)

private theorem fmin {a b s t : ℕ} (ha : ForcesOn a s t) (hb : ForcesOn b s t) :
    ForcesOn (min a b) s t := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact ha
  · rw [min_eq_right h]; exact hb

theorem walkerBnd_forces {A C R1 R2 es s t : ℕ}
    (hA : ForcesOn A s (t + 2)) (hC : ForcesOn C (s + 2) t)
    (hR1 : ForcesOn R1 (s + 1) (t + 2)) (hR2 : ForcesOn R2 (s + 2) (t + 1))
    (hes : ForcesOn es (s + 2) (t + 2)) :
    ForcesOn (walkerBnd A C R1 R2 es) (s + 2) (t + 2) := by
  intro V _ _ G hcard
  have hb0 : ForcesOn (V002.walker A C es) (s + 2) (t + 2) := by
    rcases V002.walker_cases A C es with h | ⟨y, hy, h⟩
    · rw [h]; exact hes
    · rw [h]; exact fmin hes (V002.forcesOn_walker hA hC (V002.crit_iff.mp hy))
  unfold walkerBnd at hcard; dsimp only at hcard
  split_ifs at hcard with h0 hskip hok
  · exact hb0 G hcard
  · exact hb0 G hcard
  · simp only [Bool.and_eq_true] at hok
    exact forcesOn_critBnd hA hC hR1 hR2 hok.2 G hcard
  · exact hb0 G hcard

/-! ## Section 2: `R(5, 5) ≤ 57` via Seidel matrix and 4-square reduction -/

private def H4 : Fin 4 → Fin 4 → ℚ
  | 0, 0 => 7 | 0, 1 => 2 | 0, 2 => 2 | 0, 3 => 0
  | 1, 0 => -2 | 1, 1 => 7 | 1, 2 => 0 | 1, 3 => -2
  | 2, 0 => -2 | 2, 1 => 0 | 2, 2 => 7 | 2, 3 => 2
  | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => -2 | 3, 3 => 7

private theorem H4_sum_sq (a : Fin 4 → ℚ) :
    ∑ i : Fin 4, (∑ j : Fin 4, H4 j i * a j) ^ 2 = 57 * ∑ j : Fin 4, a j ^ 2 := by
  simp only [Fin.sum_univ_four]
  dsimp only [H4]
  ring

private def linEval {m : ℕ} (L : (Fin m → ℚ) × ℚ × ℚ) (x : Fin m → ℚ) (u v : ℚ) : ℚ :=
  (∑ j : Fin m, L.1 j * x j) + L.2.1 * u + L.2.2 * v

/-- Eliminate `m` variables one at a time from `∑_{i<m+2} L_i² = ∑_{j<m} x_j² + 57(u² + v²)`. -/
private theorem elim_forms : ∀ (m : ℕ) (L : Fin (m + 2) → (Fin m → ℚ) × ℚ × ℚ),
    (∀ (x : Fin m → ℚ) (u v : ℚ),
      ∑ i : Fin (m + 2), linEval (L i) x u v ^ 2 = (∑ j : Fin m, x j ^ 2) + 57 * (u ^ 2 + v ^ 2)) →
    ∃ q1 q2 : ℚ, q1 ^ 2 + q2 ^ 2 = 57 := by
  intro m
  induction m with
  | zero =>
    intro L h
    have h0 : ∑ i : Fin 2, linEval (L i) Fin.elim0 1 0 ^ 2 = 57 := by
      have hh := h Fin.elim0 1 0
      simp only [Fin.sum_univ_zero, zero_add] at hh
      norm_num at hh
      exact hh
    rw [Fin.sum_univ_two] at h0
    exact ⟨linEval (L 0) Fin.elim0 1 0, linEval (L 1) Fin.elim0 1 0, h0⟩
  | succ m ih =>
    intro L h
    let Lk := L (Fin.last (m + 2))
    let α : ℚ := Lk.1 (Fin.last m)
    let ε : ℚ := if α = 1 then -1 else 1
    have hεsq : ε ^ 2 = 1 := by dsimp only [ε]; split_ifs <;> norm_num
    have hden : α - ε ≠ 0 := by
      dsimp only [ε]; split_ifs with hα
      · rw [hα]; norm_num
      · exact sub_ne_zero.mpr hα
    let gf : Fin m → ℚ := fun j => -(Lk.1 j.castSucc) / (α - ε)
    let gb : ℚ := -Lk.2.1 / (α - ε)
    let gc : ℚ := -Lk.2.2 / (α - ε)
    let g : (Fin m → ℚ) → ℚ → ℚ → ℚ := fun x u v => (∑ j : Fin m, gf j * x j) + gb * u + gc * v
    have hLk : ∀ x u v, linEval Lk (Fin.snoc x (g x u v)) u v = ε * g x u v := by
      intro x u v
      simp only [linEval, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      change (∑ j : Fin m, Lk.1 j.castSucc * x j) + α * g x u v + Lk.2.1 * u + Lk.2.2 * v = ε * g x u v
      have hg : (α - ε) * g x u v = -((∑ j : Fin m, Lk.1 j.castSucc * x j) + Lk.2.1 * u + Lk.2.2 * v) := by
        dsimp only [g, gf, gb, gc]
        rw [mul_add, mul_add, Finset.mul_sum]
        have : ∀ j : Fin m, (α - ε) * (-(Lk.1 j.castSucc) / (α - ε) * x j) = -(Lk.1 j.castSucc * x j) := by
          intro j; field_simp
        simp only [this, Finset.sum_neg_distrib]
        field_simp
        ring
      linarith
    let L' : Fin (m + 2) → (Fin m → ℚ) × ℚ × ℚ := fun i =>
      let Li := L i.castSucc
      let c := Li.1 (Fin.last m)
      (fun j => Li.1 j.castSucc + c * gf j, Li.2.1 + c * gb, Li.2.2 + c * gc)
    have hL' : ∀ i x u v, linEval (L' i) x u v = linEval (L i.castSucc) (Fin.snoc x (g x u v)) u v := by
      intro i x u v
      simp only [linEval, L', Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, g]
      have : ∑ j : Fin m, ((L i.castSucc).1 j.castSucc + (L i.castSucc).1 (Fin.last m) * gf j) * x j
          = (∑ j : Fin m, (L i.castSucc).1 j.castSucc * x j)
            + (L i.castSucc).1 (Fin.last m) * ∑ j : Fin m, gf j * x j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]; ring
    apply ih L'
    intro x u v
    have hs := h (Fin.snoc x (g x u v)) u v
    rw [Fin.sum_univ_castSucc (n := m + 2), Fin.sum_univ_castSucc (n := m)] at hs
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hs
    have hlast : linEval (L (Fin.last (m + 2))) (Fin.snoc x (g x u v)) u v ^ 2 = g x u v ^ 2 := by
      change linEval Lk _ _ _ ^ 2 = _; rw [hLk, mul_pow, hεsq, one_mul]
    rw [hlast] at hs
    have hsumL' : ∑ i : Fin (m + 2), linEval (L' i) x u v ^ 2
        = ∑ i : Fin (m + 2), linEval (L i.castSucc) (Fin.snoc x (g x u v)) u v ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hL']
    rw [hsumL']
    change (∑ i : Fin (m + 2), linEval (L i.castSucc) (Fin.snoc x (g x u v)) u v ^ 2) = _
    linarith

private theorem zmod19_sq_add_sq : ∀ a b : ZMod 19, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide

private theorem no_nat_two_sq_57 : ∀ c : ℕ, 0 < c → ∀ a b : ℕ, a ^ 2 + b ^ 2 ≠ 57 * c ^ 2 := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro hc a b heq
    have hm : ((a : ZMod 19) ^ 2 + (b : ZMod 19) ^ 2) = 0 := by
      have : ((a ^ 2 + b ^ 2 : ℕ) : ZMod 19) = ((57 * c ^ 2 : ℕ) : ZMod 19) := by rw [heq]
      push_cast at this
      have h57 : (57 : ZMod 19) = 0 := by decide
      rw [h57, zero_mul] at this
      exact this
    obtain ⟨ha0, hb0⟩ := zmod19_sq_add_sq _ _ hm
    obtain ⟨a', rfl⟩ : 19 ∣ a := (ZMod.natCast_eq_zero_iff a 19).mp ha0
    obtain ⟨b', rfl⟩ : 19 ∣ b := (ZMod.natCast_eq_zero_iff b 19).mp hb0
    have hdiv : 19 * (a' ^ 2 + b' ^ 2) = 3 * c ^ 2 := by
      have : 19 * (19 * (a' ^ 2 + b' ^ 2)) = 19 * (3 * c ^ 2) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by decide) this
    have hp : Nat.Prime 19 := by decide
    have h19c2 : 19 ∣ c ^ 2 :=
      ((hp.dvd_mul).mp ⟨a' ^ 2 + b' ^ 2, hdiv.symm⟩).resolve_left (by decide)
    obtain ⟨c', rfl⟩ : 19 ∣ c := hp.dvd_of_dvd_pow h19c2
    have hred : a' ^ 2 + b' ^ 2 = 57 * c' ^ 2 := by
      have : 19 * (a' ^ 2 + b' ^ 2) = 19 * (57 * c' ^ 2) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by decide) this
    exact ih c' (by omega) (by omega) a' b' hred

private theorem no_rat_two_sq_57 : ¬ ∃ q1 q2 : ℚ, q1 ^ 2 + q2 ^ 2 = 57 := by
  rintro ⟨q1, q2, h⟩
  set d : ℕ := q1.den * q2.den with hd
  have hdpos : 0 < d := Nat.mul_pos q1.den_pos q2.den_pos
  have ha : (d : ℚ) * q1 = (q1.num * q2.den : ℤ) := by
    push_cast; rw [hd]; push_cast
    have := Rat.mul_den_eq_num q1
    calc ((q1.den : ℚ) * q2.den) * q1 = (q1 * q1.den) * q2.den := by ring
      _ = q1.num * q2.den := by rw [this]
  have hb : (d : ℚ) * q2 = (q2.num * q1.den : ℤ) := by
    push_cast; rw [hd]; push_cast
    have := Rat.mul_den_eq_num q2
    calc ((q1.den : ℚ) * q2.den) * q2 = (q2 * q2.den) * q1.den := by ring
      _ = q2.num * q1.den := by rw [this]
  have heqQ : (((q1.num * q2.den : ℤ) : ℚ)) ^ 2 + (((q2.num * q1.den : ℤ) : ℚ)) ^ 2 = 57 * (d : ℚ) ^ 2 := by
    rw [← ha, ← hb]; linear_combination (d : ℚ) ^ 2 * h
  have heqZ : (q1.num * q2.den) ^ 2 + (q2.num * q1.den) ^ 2 = 57 * (d : ℤ) ^ 2 := by
    exact_mod_cast heqQ
  have heqN : (q1.num * q2.den).natAbs ^ 2 + (q2.num * q1.den).natAbs ^ 2 = 57 * d ^ 2 := by
    have hz : (((q1.num * q2.den).natAbs : ℤ) ^ 2) + (((q2.num * q1.den).natAbs : ℤ) ^ 2)
        = 57 * (d : ℤ) ^ 2 := by
      rw [Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, sq_abs]; exact heqZ
    exact_mod_cast hz
  exact no_nat_two_sq_57 d hdpos _ _ heqN

private theorem sum_fin56 (f : Fin 56 → ℚ) :
    ∑ j : Fin 56, f j = ∑ b : Fin 14, ∑ c : Fin 4, f ⟨4 * b.1 + c.1, by omega⟩ := by
  let heq : Fin 56 ≃ Fin 14 × Fin 4 :=
    { toFun := fun j => (⟨j.1 / 4, Nat.div_lt_of_lt_mul j.isLt⟩, ⟨j.1 % 4, Nat.mod_lt _ (by decide)⟩)
      invFun := fun bc => ⟨4 * bc.1.1 + bc.2.1, by have := bc.1.isLt; have := bc.2.isLt; omega⟩
      left_inv := fun j => Fin.ext (Nat.div_add_mod j.1 4)
      right_inv := fun bc => Prod.ext
        (Fin.ext (by
          change (4 * bc.1.1 + bc.2.1) / 4 = bc.1.1
          rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt bc.2.isLt, add_zero]))
        (Fin.ext (by
          change (4 * bc.1.1 + bc.2.1) % 4 = bc.2.1
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt bc.2.isLt])) }
  rw [← Fintype.sum_prod_type (fun bc : Fin 14 × Fin 4 => f ⟨4 * bc.1.1 + bc.2.1, by omega⟩)]
  exact Fintype.sum_equiv heq f (fun bc => f ⟨4 * bc.1.1 + bc.2.1, by omega⟩)
    (fun j => by
      dsimp only [heq, Equiv.coe_fn_mk]
      exact congrArg f (Fin.ext (Nat.div_add_mod j.1 4).symm))

/-- No symmetric `58 × 58` rational matrix satisfies `∑_i (∑_j S_{ij} w_j)² = 57 ∑_j w_j²`. -/
private theorem no_orth_58 (S : Fin 58 → Fin 58 → ℚ)
    (hS : ∀ w : Fin 58 → ℚ, ∑ i : Fin 58, (∑ j : Fin 58, S i j * w j) ^ 2 = 57 * ∑ j : Fin 58, w j ^ 2) :
    False := by
  let wfn : (Fin 56 → ℚ) → ℚ → ℚ → Fin 58 → ℚ := fun x u v j =>
    if h : j.1 < 56 then
      (1 / 57 : ℚ) * ∑ r : Fin 4, H4 r ⟨j.1 % 4, Nat.mod_lt _ (by decide)⟩ *
        x ⟨4 * (j.1 / 4) + r.1, by omega⟩
    else if j.1 = 56 then u else v
  have hnorm : ∀ x u v, 57 * ∑ j : Fin 58, wfn x u v j ^ 2 = (∑ k : Fin 56, x k ^ 2) + 57 * (u ^ 2 + v ^ 2) := by
    intro x u v
    have hsplit58 : ∑ j : Fin 58, wfn x u v j ^ 2
        = (∑ b : Fin 14, ∑ c : Fin 4, wfn x u v ⟨4 * b.1 + c.1, by omega⟩ ^ 2) + (u ^ 2 + v ^ 2) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have h57 : wfn x u v (Fin.last 57) = v := by simp [wfn]
      have h56 : wfn x u v (Fin.last 56).castSucc = u := by simp [wfn]
      rw [h57, h56, add_assoc]
      congr 1
      exact sum_fin56 (fun j => wfn x u v j.castSucc.castSucc ^ 2)
    rw [hsplit58, mul_add, Finset.mul_sum]
    congr 1
    have hblk : ∀ b : Fin 14, 57 * ∑ c : Fin 4, wfn x u v ⟨4 * b.1 + c.1, by omega⟩ ^ 2
        = ∑ r : Fin 4, x ⟨4 * b.1 + r.1, by omega⟩ ^ 2 := by
      intro b
      have hw : ∀ c : Fin 4, wfn x u v ⟨4 * b.1 + c.1, by omega⟩
          = (1 / 57 : ℚ) * ∑ r : Fin 4, H4 r c * x ⟨4 * b.1 + r.1, by omega⟩ := by
        intro c
        have hlt : 4 * b.1 + c.1 < 56 := by omega
        have hd : (4 * b.1 + c.1) / 4 = b.1 := by omega
        have hm : (4 * b.1 + c.1) % 4 = c.1 := by omega
        simp only [wfn, hlt, ↓reduceDIte, hd, hm]
      simp only [hw, mul_pow, ← Finset.mul_sum]
      rw [H4_sum_sq (fun r => x ⟨4 * b.1 + r.1, by omega⟩)]
      ring
    simp only [hblk]
    exact (sum_fin56 (fun k => x k ^ 2)).symm
  let L : Fin 58 → (Fin 56 → ℚ) × ℚ × ℚ := fun i =>
    (fun k => (1 / 57 : ℚ) * ∑ c : Fin 4,
        S i ⟨4 * (k.1 / 4) + c.1, by omega⟩ * H4 ⟨k.1 % 4, Nat.mod_lt _ (by decide)⟩ c,
      S i ⟨56, by decide⟩, S i ⟨57, by decide⟩)
  have hLeval : ∀ i x u v, linEval (L i) x u v = ∑ j : Fin 58, S i j * wfn x u v j := by
    intro i x u v
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have h57 : wfn x u v (Fin.last 57) = v := by simp [wfn]
    have h56 : wfn x u v (Fin.last 56).castSucc = u := by simp [wfn]
    rw [h57, h56]
    simp only [linEval, L, add_assoc]
    congr 1
    have hl : ∑ j : Fin 56, S i j.castSucc.castSucc * wfn x u v j.castSucc.castSucc
        = ∑ b : Fin 14, ∑ c : Fin 4,
            S i ⟨4 * b.1 + c.1, by omega⟩ * ((1 / 57 : ℚ) *
              ∑ r : Fin 4, H4 r c * x ⟨4 * b.1 + r.1, by omega⟩) := by
      rw [sum_fin56]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      have hlt : 4 * b.1 + c.1 < 56 := by omega
      have hd : (4 * b.1 + c.1) / 4 = b.1 := by omega
      have hm : (4 * b.1 + c.1) % 4 = c.1 := by omega
      simp only [wfn, Fin.val_castSucc, hlt, ↓reduceDIte, hd, hm]
      rfl
    have hr : ∑ k : Fin 56, ((1 / 57 : ℚ) * ∑ c : Fin 4,
            S i ⟨4 * (k.1 / 4) + c.1, by omega⟩ * H4 ⟨k.1 % 4, Nat.mod_lt _ (by decide)⟩ c) * x k
        = ∑ b : Fin 14, ∑ r : Fin 4, ((1 / 57 : ℚ) * ∑ c : Fin 4,
            S i ⟨4 * b.1 + c.1, by omega⟩ * H4 r c) * x ⟨4 * b.1 + r.1, by omega⟩ := by
      rw [sum_fin56]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => ?_
      have hd : (4 * b.1 + r.1) / 4 = b.1 := by omega
      have hm : (4 * b.1 + r.1) % 4 = r.1 := by omega
      simp only [hd, hm]
    rw [hl, hr]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by ring
  apply no_rat_two_sq_57
  apply elim_forms 56 L
  intro x u v
  have h1 := hS (wfn x u v)
  have h2 := hnorm x u v
  have h3 : ∑ i : Fin 58, linEval (L i) x u v ^ 2
      = ∑ i : Fin 58, (∑ j : Fin 58, S i j * wfn x u v j) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [hLeval]
  rw [h3, h1, h2]

/-- No `srg(57, 28, 13, 14)` exists. -/
private theorem no_srg57 {G : SimpleGraph (Fin 57)} [DecidableRel G.Adj]
    (hdeg : ∀ u : Fin 57, G.degree u = 28)
    (hadj : ∀ u v : Fin 57, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card = 13)
    (hnon : ∀ u v : Fin 57, u ≠ v → ¬ G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card = 14) :
    False := by
  let S : Fin 58 → Fin 58 → ℚ := fun i j =>
    if hi : i.1 = 0 then
      if j.1 = 0 then 0 else 1
    else if hj : j.1 = 0 then 1
    else
      let u : Fin 57 := ⟨i.1 - 1, by omega⟩
      let v : Fin 57 := ⟨j.1 - 1, by omega⟩
      if u = v then 0 else if G.Adj u v then -1 else 1
  have hSsym : ∀ i j, S i j = S j i := by
    intro i j; dsimp only [S]
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceDIte, eq_comm, G.adj_comm]
  have hSdot : ∀ i j : Fin 58, ∑ k : Fin 58, S i k * S j k = if i = j then 57 else 0 := by
    intro i j
    have hsum58 : ∀ f : Fin 58 → ℚ, ∑ k : Fin 58, f k = f ⟨0, by decide⟩ + ∑ w : Fin 57, f ⟨w.1 + 1, by omega⟩ := by
      intro f
      rw [Fin.sum_univ_succ]
      rfl
    have hcnt : ∀ u : Fin 57, (∑ w : Fin 57, (if u = w then (0 : ℚ) else if G.Adj u w then -1 else 1)) = 0 := by
      intro u
      have h1 : ∀ w : Fin 57, (if u = w then (0 : ℚ) else if G.Adj u w then -1 else 1)
          = 1 - (if w = u then 1 else 0) - 2 * (if G.Adj u w then 1 else 0) := by
        intro w
        by_cases h1 : w = u
        · subst h1; simp only [↓reduceIte, G.irrefl]; norm_num
        · have hne : u ≠ w := Ne.symm h1
          by_cases h2 : G.Adj u w <;> simp only [hne, h1, h2, ↓reduceIte] <;> norm_num
      simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hd : (∑ w : Fin 57, (if G.Adj u w then (1 : ℚ) else 0)) = 28 := by
        have := V002.degree_eq_sum G u; rw [hdeg u] at this; exact_mod_cast this.symm
      rw [hd]; norm_num
    have hdot2 : ∀ u v : Fin 57,
        (∑ w : Fin 57, (if u = w then (0 : ℚ) else if G.Adj u w then -1 else 1) *
                       (if v = w then (0 : ℚ) else if G.Adj v w then -1 else 1))
        = if u = v then 56 else -1 := by
      intro u v
      by_cases huv : u = v
      · subst huv; simp only [↓reduceIte]
        have h1 : ∀ w : Fin 57, (if u = w then (0 : ℚ) else if G.Adj u w then -1 else 1) *
                                (if u = w then (0 : ℚ) else if G.Adj u w then -1 else 1)
            = 1 - (if w = u then 1 else 0) := by
          intro w
          by_cases h1 : w = u
          · subst h1; simp only [↓reduceIte, mul_zero, sub_self]
          · have hne : u ≠ w := Ne.symm h1
            by_cases h2 : G.Adj u w <;> simp only [hne, h1, h2, ↓reduceIte] <;> norm_num
        simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num
      · simp only [huv, ↓reduceIte]
        let fu : Fin 57 → ℚ := fun w => if G.Adj u w then 1 else 0
        let fv : Fin 57 → ℚ := fun w => if G.Adj v w then 1 else 0
        let eu : Fin 57 → ℚ := fun w => if w = u then 1 else 0
        let ev : Fin 57 → ℚ := fun w => if w = v then 1 else 0
        have hw : ∀ (z w : Fin 57), (if z = w then (0 : ℚ) else if G.Adj z w then -1 else 1)
            = 1 - (if w = z then 1 else 0) - 2 * (if G.Adj z w then 1 else 0) := by
          intro z w
          by_cases hz : w = z
          · subst hz; simp only [↓reduceIte, G.irrefl]; norm_num
          · have hne : z ≠ w := Ne.symm hz
            by_cases ha : G.Adj z w <;> simp only [hne, hz, ha, ↓reduceIte] <;> norm_num
        have hexp : ∀ w : Fin 57,
            (if u = w then (0 : ℚ) else if G.Adj u w then -1 else 1) *
            (if v = w then (0 : ℚ) else if G.Adj v w then -1 else 1)
            = 1 - eu w - ev w + eu w * ev w - 2 * fu w - 2 * fv w
              + 2 * (eu w * fv w) + 2 * (ev w * fu w) + 4 * (fu w * fv w) := fun w => by
          rw [hw u w, hw v w]; dsimp only [eu, ev, fu, fv]; ring
        simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
        have hdu : ∑ w, fu w = 28 := by
          have h := congrArg (fun m : ℕ => (m : ℚ)) (V002.degree_eq_sum G u)
          rw [hdeg u, Nat.cast_sum] at h
          have hcon : ∑ w, fu w = ∑ w : Fin 57, ((if G.Adj u w then 1 else 0 : ℕ) : ℚ) :=
            Finset.sum_congr rfl fun w _ => by dsimp only [fu]; split_ifs <;> rfl
          exact hcon.trans (by simpa using h.symm)
        have hdv : ∑ w, fv w = 28 := by
          have h := congrArg (fun m : ℕ => (m : ℚ)) (V002.degree_eq_sum G v)
          rw [hdeg v, Nat.cast_sum] at h
          have hcon : ∑ w, fv w = ∑ w : Fin 57, ((if G.Adj v w then 1 else 0 : ℕ) : ℚ) :=
            Finset.sum_congr rfl fun w _ => by dsimp only [fv]; split_ifs <;> rfl
          exact hcon.trans (by simpa using h.symm)
        have heu : ∑ w, eu w = 1 := by simp [eu]
        have hev : ∑ w, ev w = 1 := by simp [ev]
        have heuev : ∑ w, eu w * ev w = 0 := by
          refine Finset.sum_eq_zero fun w _ => ?_; dsimp only [eu, ev]
          by_cases h : w = u <;> simp [h, huv]
        have heufv : ∑ w, eu w * fv w = if G.Adj u v then 1 else 0 := by
          have : ∑ w, eu w * fv w = fv u := by simp [eu]
          rw [this]; dsimp only [fv]; simp [G.adj_comm]
        have hevfu : ∑ w, ev w * fu w = if G.Adj u v then 1 else 0 := by
          have : ∑ w, ev w * fu w = fu v := by simp [ev]
          rw [this]
        have hcd : ∑ w, fu w * fv w = if G.Adj u v then 13 else 14 := by
          have h0 := congrArg (fun m : ℕ => (m : ℚ)) (V002.codeg_eq_sum G u v)
          rw [Nat.cast_sum] at h0
          have h1 : ∑ w, fu w * fv w = ∑ w : Fin 57, (((if G.Adj u w then 1 else 0) * (if G.Adj v w then 1 else 0) : ℕ) : ℚ) :=
            Finset.sum_congr rfl fun w _ => by
              dsimp only [fu, fv]; by_cases ha1 : G.Adj u w <;> by_cases ha2 : G.Adj v w <;>
                simp only [ha1, ha2, ↓reduceIte] <;> norm_num
          rw [h1, ← h0]
          split_ifs with ha
          · exact_mod_cast hadj u v ha
          · exact_mod_cast hnon u v huv ha
        rw [heu, hev, heuev, hdu, hdv, heufv, hevfu, hcd]
        by_cases ha : G.Adj u v <;> simp only [ha, ↓reduceIte] <;> norm_num
    rw [hsum58]
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · have hij : i = j := Fin.ext (by omega)
      simp only [hij, ↓reduceIte, S, hj, ↓reduceDIte, mul_zero, zero_add]
      have : ∑ w : Fin 57, (if w.1 + 1 = 0 then (0 : ℚ) else 1) * (if w.1 + 1 = 0 then (0 : ℚ) else 1) = 57 := by
        simp
      exact this
    · have hij : i ≠ j := fun h => hj (by rw [← h, hi])
      simp only [hij, ↓reduceIte, S, hi, hj, ↓reduceDIte, Nat.succ_ne_zero, zero_mul, zero_add,
        one_mul, Nat.add_sub_cancel]
      exact hcnt ⟨j.1 - 1, by omega⟩
    · have hij : i ≠ j := fun h => hi (by rw [h, hj])
      simp only [hij, ↓reduceIte, S, hi, hj, ↓reduceDIte, Nat.succ_ne_zero, mul_zero, zero_add,
        mul_one, Nat.add_sub_cancel]
      exact hcnt ⟨i.1 - 1, by omega⟩
    · simp only [S, hi, hj, ↓reduceDIte, Nat.succ_ne_zero, one_mul, Nat.add_sub_cancel]
      have h := hdot2 ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
      by_cases hij : i = j
      · have h' : (⟨i.1 - 1, by omega⟩ : Fin 57) = ⟨j.1 - 1, by omega⟩ :=
          Fin.ext (congrArg (fun z : Fin 58 => z.1 - 1) hij)
        simp only [hij, ↓reduceIte] at h ⊢; linarith
      · have h' : (⟨i.1 - 1, by omega⟩ : Fin 57) ≠ ⟨j.1 - 1, by omega⟩ :=
          fun he => hij (Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega))
        simp [hij, h'] at h ⊢; linarith
  apply no_orth_58 S
  intro w
  calc ∑ i : Fin 58, (∑ j : Fin 58, S i j * w j) ^ 2
      = ∑ i : Fin 58, ∑ j : Fin 58, ∑ k : Fin 58, (S i j * S i k) * (w j * w k) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ j : Fin 58, ∑ k : Fin 58, (∑ i : Fin 58, S j i * S k i) * (w j * w k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [hSsym i j, hSsym i k]
    _ = ∑ j : Fin 58, 57 * w j ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hSdot, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
    _ = 57 * ∑ j : Fin 58, w j ^ 2 := by rw [← Finset.mul_sum]

/-- `R(5, 5) ≤ 57`: any counterexample on `57` vertices must be `srg(57, 28, 13, 14)`. -/
theorem forcesOn_5_5_57 : ForcesOn 57 5 5 := by
  have h14 : ForcesOn 14 3 5 := by
    have h : ForcesOn (SqueezeBench.Ramsey3.Upper.V002.v 5) 3 5 :=
      SqueezeBench.Ramsey3.Upper.V002.forcesOn_v 5 (by decide)
    rwa [show SqueezeBench.Ramsey3.Upper.V002.v 5 = 14 from by decide] at h
  have h14' : ForcesOn 14 5 3 := V002.forcesOn_symm h14
  intro V _ _ G hcard
  classical
  by_contra hcon; push Not at hcon
  obtain ⟨hG, hG'⟩ := hcon
  obtain ⟨U, -, hUcard⟩ := Finset.exists_subset_card_eq (show 57 ≤ (Finset.univ : Finset V).card by
    rw [Finset.card_univ]; exact hcard)
  let e : Fin 57 ≃ ((U : Finset V) : Set V) :=
    (Fintype.equivFinOfCardEq (by simp only [Finset.coe_sort_coe, Fintype.card_coe]; exact hUcard)).symm
  let G' : SimpleGraph (Fin 57) := (G.induce ((U : Finset V) : Set V)).comap e
  have hG1 : ∀ S, ¬ G'.IsNClique 5 S := by
    intro S hS
    have hS' : (G.induce ((U : Finset V) : Set V)).IsNClique 5 (S.map e.toEmbedding) := by
      refine ⟨?_, by simp [hS.card_eq]⟩
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_map, Equiv.toEmbedding_apply] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
      exact hS.isClique hx hy (fun h => hab (by rw [h]))
    exact hG _ (by rw [isNClique_induce_iff] at hS'; exact hS')
  have hG2 : ∀ T, ¬ G'ᶜ.IsNClique 5 T := by
    intro T hT
    have hT' : (Gᶜ.induce ((U : Finset V) : Set V)).IsNClique 5 (T.map e.toEmbedding) := by
      rw [induce_compl]
      refine ⟨?_, by simp [hT.card_eq]⟩
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_map, Equiv.toEmbedding_apply] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
      have := hT.isClique hx hy (fun h => hab (by rw [h]))
      rw [compl_adj] at this ⊢
      exact ⟨fun h => hab (by rw [h]), this.2⟩
    exact hG' _ (by rw [isNClique_induce_iff] at hT'; exact hT')
  obtain ⟨Xa, Xb, Sdn, N, h1, h2, h3, h4, h5, h6, hEqA, hEqB⟩ := ramsey_stats G' h14 h14' hG1 hG2
  have hc57 : Fintype.card (Fin 57) = 57 := Fintype.card_fin 57
  rw [hc57] at h3 h4 h5 h6
  set D := ∑ u : Fin 57, G'.degree u
  set S := ∑ u : Fin 57, G'.degree u * G'.degree u
  have ⟨hSD, hDval, hXaEq, hXbEq⟩ :
      57 * S = D * D ∧ D = 1596 ∧ Xa + D = 14 * D ∧ Xb + 57 * N = 2 * Sdn + 15 * N := by
    have h1z : (S : ℤ) = Xa + Xb + D := by exact_mod_cast h1
    have h2z : (Xa : ℤ) + D ≤ 14 * D := by exact_mod_cast h2
    have h3z : (Xb : ℤ) + 57 * N ≤ 2 * Sdn + 15 * N := by exact_mod_cast h3
    have h4z : (Sdn : ℤ) + S + D = 57 * D := by exact_mod_cast h4
    have h5z : (N : ℤ) + D + 57 = 57 * 57 := by exact_mod_cast h5
    have h6z : (D : ℤ) * D ≤ 57 * S := by exact_mod_cast h6
    have hsum_le : 3 * (S : ℤ) - 168 * D + 134064 ≤ 0 := by
      linarith only [h1z, h2z, h3z, h4z, h5z]
    have hcomb : 3 * (57 * (S : ℤ) - D * D) + 3 * ((D : ℤ) - 1596) ^ 2
        = 57 * (3 * (S : ℤ) - 168 * D + 134064) := by ring
    have hpos1 : 0 ≤ 57 * (S : ℤ) - D * D := sub_nonneg.mpr h6z
    have hpos2 : 0 ≤ ((D : ℤ) - 1596) ^ 2 := sq_nonneg _
    have hrhs_le : 57 * (3 * (S : ℤ) - 168 * D + 134064) ≤ 0 := by linarith only [hsum_le]
    have hSDz : 57 * (S : ℤ) = D * D := by linarith only [hcomb, hpos1, hpos2, hrhs_le]
    have hDz0 : ((D : ℤ) - 1596) ^ 2 = 0 := by linarith only [hcomb, hpos1, hpos2, hrhs_le]
    have hDvalz : (D : ℤ) = 1596 := by linarith only [sq_eq_zero_iff.mp hDz0]
    have hsum_eq : 3 * (S : ℤ) - 168 * D + 134064 = 0 := by linarith only [hcomb, hSDz, hDz0]
    have hXaEqZ : (Xa : ℤ) + D = 14 * D := by linarith only [h1z, h2z, h3z, h4z, h5z, hsum_eq]
    have hXbEqZ : (Xb : ℤ) + 57 * N = 2 * Sdn + 15 * N := by linarith only [h1z, h2z, h3z, h4z, h5z, hsum_eq]
    exact ⟨by exact_mod_cast hSDz, by exact_mod_cast hDvalz, by exact_mod_cast hXaEqZ, by exact_mod_cast hXbEqZ⟩
  have hdeg : ∀ u : Fin 57, G'.degree u = 28 := by
    have hvar : ∑ u : Fin 57, ((G'.degree u : ℤ) - 28) ^ 2 = 0 := by
      have hexp : ∑ u : Fin 57, ((G'.degree u : ℤ) - 28) ^ 2
          = (S : ℤ) - 56 * D + 57 * 784 := by
        have : ∀ u : Fin 57, ((G'.degree u : ℤ) - 28) ^ 2
            = (G'.degree u : ℤ) * G'.degree u - 56 * G'.degree u + 784 := fun u => by ring
        simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        dsimp only [S, D]; push_cast; ring
      rw [hexp]; zify at hSD hDval; linarith
    intro u
    have hu := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg ((G'.degree x : ℤ) - 28))).mp
      hvar u (Finset.mem_univ u)
    have : (G'.degree u : ℤ) - 28 = 0 := sq_eq_zero_iff.mp hu
    omega
  have hadj : ∀ u v : Fin 57, G'.Adj u v → (G'.neighborFinset u ∩ G'.neighborFinset v).card = 13 := by
    intro u v huv; have := hEqA hXaEq u v huv; omega
  have hnon : ∀ u v : Fin 57, u ≠ v → ¬ G'.Adj u v → (G'.neighborFinset u ∩ G'.neighborFinset v).card = 14 := by
    intro u v hne huv
    have := hEqB hXbEq u v hne huv
    rw [hc57, hdeg u, hdeg v] at this; omega
  exact no_srg57 hdeg hadj hnon

/-! ## Section 3: Rolling Shearer `R(3, k)` cap -/

theorem candFrom_eq (D r fb : ℕ) :
    candFrom D r (SqueezeBench.Ramsey3.Upper.V002.shearer r).1
      (SqueezeBench.Ramsey3.Upper.V002.shearer (r + 1)).1
      (SqueezeBench.Ramsey3.Upper.V002.shearer (r + 1)).2 fb
    = SqueezeBench.Ramsey3.Upper.V003.cand D r fb := rfl

theorem tryOff_forces {k o fb : ℕ} {w : List (ℕ × ℕ)} (hk : 1 ≤ k)
    (hw : ∀ j, j < w.length → w[j]? = some (SqueezeBench.Ramsey3.Upper.V002.shearer (k - j)))
    (hfb : ForcesOn fb 3 (k + 1)) : ForcesOn (tryOff k o fb w) 3 (k + 1) := by
  unfold tryOff
  split_ifs with hok
  · cases ho1 : w[o]? with
    | none => exact hfb
    | some pq =>
      cases ho2 : w[o - 1]? with
      | none => exact hfb
      | some pq' =>
        have hlt1 : o < w.length := (List.getElem?_eq_some_iff.mp ho1).1
        have hlt2 : o - 1 < w.length := (List.getElem?_eq_some_iff.mp ho2).1
        have hpq : pq = SqueezeBench.Ramsey3.Upper.V002.shearer (k - o) := by
          have := hw o hlt1; rw [ho1] at this; exact Option.some.inj this
        have hpq' : pq' = SqueezeBench.Ramsey3.Upper.V002.shearer (k - o + 1) := by
          have := hw (o - 1) hlt2; rw [ho2] at this
          have heq : k - (o - 1) = k - o + 1 := by omega
          rw [← heq]; exact Option.some.inj this
        rw [hpq, hpq']; dsimp only; rw [candFrom_eq]
        have hc : ForcesOn (SqueezeBench.Ramsey3.Upper.V003.cand k (k - o) fb) 3 (k + 1) :=
          SqueezeBench.Ramsey3.Upper.V003.forcesOn_cand k (k - o) fb hk hfb
        exact V002.forcesOn_min hfb hc
  · exact hfb

theorem r3Bound_forces {k fb : ℕ} {w : List (ℕ × ℕ)}
    (hw : ∀ j, j < w.length → w[j]? = some (SqueezeBench.Ramsey3.Upper.V002.shearer (k - j)))
    (hfb : ForcesOn fb 3 (k + 1)) : ForcesOn (r3Bound k w fb) 3 (k + 1) := by
  unfold r3Bound
  split_ifs with hk
  · exact hfb
  · have hk1 : 1 ≤ k := by omega
    have hv2 : ForcesOn (match w[0]? with
        | some pq => min fb (k * pq.2 / pq.1 + 1)
        | none => fb) 3 (k + 1) := by
      cases h0 : w[0]? with
      | none => exact hfb
      | some pq =>
        have hlt : 0 < w.length := (List.getElem?_eq_some_iff.mp h0).1
        have hpq : pq = SqueezeBench.Ramsey3.Upper.V002.shearer k := by
          have := hw 0 hlt; rw [h0, Nat.sub_zero] at this; exact Option.some.inj this
        rw [hpq]
        have hv : ForcesOn (SqueezeBench.Ramsey3.Upper.V002.v (k + 1)) 3 (k + 1) :=
          SqueezeBench.Ramsey3.Upper.V002.forcesOn_v (k + 1) (by omega)
        have hmin : ForcesOn (min fb (SqueezeBench.Ramsey3.Upper.V002.v (k + 1))) 3 (k + 1) :=
          fmin hfb hv
        have heqv : SqueezeBench.Ramsey3.Upper.V002.v (k + 1)
            = k * (SqueezeBench.Ramsey3.Upper.V002.shearer k).2 / (SqueezeBench.Ramsey3.Upper.V002.shearer k).1 + 1 := rfl
        rwa [heqv] at hmin
    have h3 : ForcesOn (tryOff k 3 _ w) 3 (k + 1) := tryOff_forces hk1 hw hv2
    have h4 : ForcesOn (tryOff k 4 _ w) 3 (k + 1) := tryOff_forces hk1 hw h3
    exact tryOff_forces hk1 hw h4

/-! ## Section 4: Table validity and obligations -/

private theorem tryOff_pos {k o fb : ℕ} {w : List (ℕ × ℕ)} (h : 1 ≤ fb) : 1 ≤ tryOff k o fb w := by
  unfold tryOff; split_ifs
  · cases w[o]? with
    | none => exact h
    | some pq =>
      cases w[o - 1]? with
      | none => exact h
      | some pq' =>
        dsimp only; unfold candFrom; dsimp only; split_ifs
        · exact le_min h h
        · exact le_min h (le_max_of_le_right (Nat.succ_le_succ (Nat.zero_le _)))
  · exact h

private theorem r3Bound_pos {k fb : ℕ} {w : List (ℕ × ℕ)} (h : 1 ≤ fb) : 1 ≤ r3Bound k w fb := by
  unfold r3Bound; split_ifs
  · exact h
  · apply tryOff_pos; apply tryOff_pos; apply tryOff_pos
    cases w[0]? with
    | none => exact h
    | some _ => exact le_min h (Nat.succ_le_succ (Nat.zero_le _))

private theorem walkerBnd_pos {A C R1 R2 es : ℕ} (h : 1 ≤ es) : 1 ≤ walkerBnd A C R1 R2 es := by
  unfold walkerBnd; dsimp only
  have hb0 := V002.walker_pos (A := A) (C := C) h
  split_ifs with h0 hskip hok
  · exact hb0
  · exact hb0
  · simp only [Bool.and_eq_true] at hok
    have := Nat.blt_eq.mp hok.1.1; omega
  · exact hb0

private theorem slide_len (k : ℕ) (evenK : Bool) (w : List (ℕ × ℕ)) :
    ∀ (i rem : ℕ) (p1 p2 acc : List ℕ), rem ≤ p1.length → rem ≤ p2.length →
      (slide k evenK w i rem p1 p2 acc).length = acc.length + rem := by
  intro i rem
  induction rem generalizing i with
  | zero => intro p1 p2 acc _ _; simp [slide]
  | succ rem ih =>
    intro p1 p2 acc h1 h2
    cases p1 with
    | nil => simp at h1
    | cons r1 p1t =>
      cases p2 with
      | nil => simp at h2
      | cons a p2t =>
        simp only [slide]
        rw [ih (i + 1) p1t p2t _ (by simp at h1; omega) (by simp at h2; omega)]
        simp; omega

private theorem nextL_len {k : ℕ} {p1 p2 : List ℕ} (w : List (ℕ × ℕ))
    (h1 : (k + 3) / 2 + 1 ≤ p1.length) (h2 : (k + 2) / 2 + 1 ≤ p2.length) :
    (nextL k p1 p2 w).length = (k + 4) / 2 + 1 := by
  unfold nextL
  simp only [List.length_cons, List.length_reverse]
  rw [slide_len k (k % 2 == 0) w 0 ((k + 4) / 2 - 1) p1.tail p2 []
    (by simp only [List.length_tail]; omega) (by omega)]
  simp; omega

theorem rows_len_ge : ∀ k, (k + 3) / 2 + 1 ≤ (rows k).1.length ∧
    (k + 2) / 2 + 1 ≤ (rows k).2.1.length := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    refine ⟨?_, ih.1⟩
    show (k + 1 + 3) / 2 + 1 ≤ (nextL k (rows k).1 (rows k).2.1 (rows k).2.2).length
    rw [nextL_len _ ih.1 ih.2]

theorem rows_len_eq : ∀ k, 2 ≤ k → (rows k).1.length = (k + 3) / 2 + 1 ∧
    (rows k).2.1.length = (k + 2) / 2 + 1 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        refine ⟨?_, ?_⟩
        · show (nextL 1 (rows 1).1 (rows 1).2.1 (rows 1).2.2).length = (2 + 3) / 2 + 1
          rw [nextL_len _ (rows_len_ge 1).1 (rows_len_ge 1).2]
        · show (nextL 0 (rows 0).1 (rows 0).2.1 (rows 0).2.2).length = (2 + 2) / 2 + 1
          rw [nextL_len _ (rows_len_ge 0).1 (rows_len_ge 0).2]
      | succ k'' =>
        have hprev := ih (by omega)
        refine ⟨?_, hprev.1⟩
        show (nextL (k'' + 2) (rows (k'' + 2)).1 (rows (k'' + 2)).2.1 (rows (k'' + 2)).2.2).length
          = (k'' + 3 + 3) / 2 + 1
        rw [nextL_len _ (le_of_eq hprev.1.symm) (le_of_eq hprev.2.symm)]

private theorem slide_pos (k : ℕ) (evenK : Bool) (w : List (ℕ × ℕ)) :
    ∀ (i rem : ℕ) (p1 p2 acc : List ℕ),
      rem ≤ p1.length → rem ≤ p2.length →
      (∀ t, t < p1.length → 1 ≤ p1[t]?.getD 0) →
      (∀ x ∈ acc, 1 ≤ x) →
      ∀ x ∈ slide k evenK w i rem p1 p2 acc, 1 ≤ x := by
  intro i rem
  induction rem generalizing i with
  | zero => intro p1 p2 acc _ _ _ hacc; exact hacc
  | succ rem ih =>
    intro p1 p2 acc h1 h2 hp1 hacc
    cases p1 with
    | nil => cases h1
    | cons r1 p1t =>
      cases p2 with
      | nil => cases h2
      | cons a p2t =>
        dsimp only [slide]
        have hr1 : 1 ≤ r1 := hp1 0 (Nat.zero_lt_succ _)
        let r2 := match p1t with | x :: _ => x | [] => r1
        let c := match p2t with | _ :: x :: _ => x | [x] => if evenK then a else x | [] => a
        let es0 := V001.stepVal r1 r2
        have hes0 : 1 ≤ es0 := V001.stepVal_pos (Nat.le_add_right_of_le hr1)
        let es := if (i == 1) = true then r3Bound k w es0 else es0
        have hes : 1 ≤ es := by dsimp only [es]; split_ifs; exact r3Bound_pos hes0; exact hes0
        let b := walkerBnd a c r1 r2 es
        have hb : 1 ≤ b := walkerBnd_pos hes
        have hb' : 1 ≤ if (k == 6 && i == 3) = true then min b 57 else b := by
          split_ifs; exact le_min hb (by decide); exact hb
        exact ih (i + 1) p1t p2t _ (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2)
          (fun t ht => hp1 (t + 1) (Nat.succ_lt_succ ht))
          (fun y hy => by
            cases List.mem_cons.mp hy with
            | inl h => rw [h]; exact hb'
            | inr h => exact hacc y h)

theorem nextL_pos {k : ℕ} {p1 p2 : List ℕ} {w : List (ℕ × ℕ)}
    (hlen1 : (k + 3) / 2 + 1 ≤ p1.length) (hlen2 : (k + 2) / 2 + 1 ≤ p2.length)
    (h1 : ∀ t, 1 ≤ t → t < p1.length → 1 ≤ p1[t]?.getD 0) :
    ∀ j, 1 ≤ j → j < (nextL k p1 p2 w).length → 1 ≤ (nextL k p1 p2 w)[j]?.getD 0 := by
  intro j hj1 hj2
  unfold nextL at hj2 ⊢
  cases j with
  | zero => omega
  | succ j1 =>
    cases j1 with
    | zero => simp
    | succ i =>
      simp only [List.getElem?_cons_succ, List.length_cons] at hj2 ⊢
      have hmem : ∀ x ∈ (slide k (k % 2 == 0) w 0 ((k + 4) / 2 - 1) p1.tail p2 []).reverse, 1 ≤ x := by
        intro x hx
        rw [List.mem_reverse] at hx
        exact slide_pos k (k % 2 == 0) w 0 ((k + 4) / 2 - 1) p1.tail p2 []
          (by simp only [List.length_tail]; omega) (by omega)
          (fun t ht => by
            cases p1 with
            | nil => simp at hlen1
            | cons p0 p1t =>
              simp only [List.tail_cons] at ht ⊢
              exact h1 (t + 1) (by omega) (by simp at ht ⊢; omega))
          (by simp) x hx
      have hlt : i < (slide k (k % 2 == 0) w 0 ((k + 4) / 2 - 1) p1.tail p2 []).reverse.length := by
        omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some]
      exact hmem _ (List.getElem_mem hlt)

theorem rows_pos : ∀ k,
    (∀ j, 1 ≤ j → j < (rows k).1.length → 1 ≤ (rows k).1[j]?.getD 0) ∧
    (∀ j, 1 ≤ j → j < (rows k).2.1.length → 1 ≤ (rows k).2.1[j]?.getD 0) := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro j h1 h2; simp [rows] at h2; interval_cases j <;> decide
    · intro j h1 h2; simp [rows] at h2; interval_cases j; decide
  | succ k ih =>
    refine ⟨nextL_pos (rows_len_ge k).1 (rows_len_ge k).2 ih.1, ih.1⟩

theorem rows_shWin : ∀ k, (rows k).2.2 ≠ [] ∧
    ∀ j, j < (rows k).2.2.length →
      (rows k).2.2[j]? = some (SqueezeBench.Ramsey3.Upper.V002.shearer (k - j)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp [rows], ?_⟩
    intro j hj
    have hj0 : j = 0 := by simp [rows] at hj; omega
    subst hj0; rfl
  | succ k ih =>
    obtain ⟨hne, hw⟩ := ih
    cases hw_eq : (rows k).2.2 with
    | nil => exact absurd hw_eq hne
    | cons pq rest =>
      have hpq : pq = SqueezeBench.Ramsey3.Upper.V002.shearer k := by
        have := hw 0 (by simp [hw_eq]); simp [hw_eq] at this; exact this
      have hrows : (rows (k + 1)).2.2 = (shStep k pq :: (pq :: rest)).take 7 := by
        simp [rows, hw_eq]
      refine ⟨by rw [hrows]; simp, ?_⟩
      intro j hj
      rw [hrows] at hj ⊢
      have hj7 : j < 7 := by rw [List.length_take] at hj; omega
      rw [List.getElem?_take, if_pos hj7]
      cases j with
      | zero => simp [hpq, shStep, SqueezeBench.Ramsey3.Upper.V002.shearer]
      | succ j' =>
        simp only [List.getElem?_cons_succ]
        have hj' : j' < (rows k).2.2.length := by
          rw [hw_eq]; rw [List.length_take] at hj
          have h1 : j' + 1 < (shStep k pq :: pq :: rest).length := by omega
          simp only [List.length_cons] at h1 ⊢; omega
        rw [← hw_eq, hw j' hj']
        congr 2; omega

private def pickR2 (r1 : ℕ) : List ℕ → ℕ
  | x :: _ => x
  | [] => r1

private def pickC (evenK : Bool) (a : ℕ) : List ℕ → ℕ
  | _ :: x :: _ => x
  | [x] => if evenK then a else x
  | [] => a

private theorem slide_r2_forces {k i r1 : ℕ} {p1t : List ℕ}
    (hlen1 : i + (r1 :: p1t).length = (k + 3) / 2)
    (hbound : i + 1 ≤ (k + 4) / 2 - 1)
    (hfp1 : ∀ t, t < (r1 :: p1t).length → ForcesOn ((r1 :: p1t)[t]?.getD 0) (i + 1 + t) (k + 3 - (i + 1 + t)))
    (hR1 : ForcesOn r1 (i + 1) (k - i + 2)) :
    ForcesOn (pickR2 r1 p1t) (i + 2) (k - i + 1) := by
  cases p1t with
  | cons x xs =>
    intro V _ _ G hG
    have h : ForcesOn ((r1 :: x :: xs)[1]?.getD 0) (i + 1 + 1) (k + 3 - (i + 1 + 1)) :=
      hfp1 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))
    rw [show k + 3 - (i + 1 + 1) = k - i + 1 from by omega] at h
    exact h G hG
  | nil =>
    change i + 1 = (k + 3) / 2 at hlen1
    have hk : k = 2 * i := by omega
    subst hk
    intro V _ _ G hG
    have hs : ForcesOn r1 (2 * i - i + 2) (i + 1) := V002.forcesOn_symm hR1
    rw [show 2 * i - i + 2 = i + 2 from by omega, show i + 1 = 2 * i - i + 1 from by omega] at hs
    exact hs G hG

private theorem slide_c_forces {k i a : ℕ} {evenK : Bool} {p2t : List ℕ}
    (heven : evenK = (k % 2 == 0))
    (hlen2 : i + (a :: p2t).length = (k + 2) / 2 + 1)
    (hbound : i + 1 ≤ (k + 4) / 2 - 1)
    (hfp2 : ∀ t, t < (a :: p2t).length → ForcesOn ((a :: p2t)[t]?.getD 0) (i + t) (k + 2 - (i + t)))
    (hA : ForcesOn a i (k - i + 2)) :
    ForcesOn (pickC evenK a p2t) (i + 2) (k - i) := by
  intro V _ _ G hG
  cases p2t with
  | nil => change i + 1 = (k + 2) / 2 + 1 at hlen2; omega
  | cons x xs =>
    cases xs with
    | cons y ys =>
      have h : ForcesOn ((a :: x :: y :: ys)[2]?.getD 0) (i + 2) (k + 2 - (i + 2)) :=
        hfp2 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))
      rw [show k + 2 - (i + 2) = k - i from by omega] at h
      exact h G hG
    | nil =>
      change i + 2 = (k + 2) / 2 + 1 at hlen2
      by_cases he : k % 2 = 0
      · have hev : evenK = true := by rw [heven, he]; rfl
        have hpc : pickC evenK a [x] = a := by dsimp only [pickC]; rw [if_pos hev]
        rw [hpc] at hG
        have hs : ForcesOn a (k - i + 2) i := V002.forcesOn_symm hA
        have hres := hs G hG
        have hke : k - i = i := by omega
        rw [hke] at hres ⊢
        exact hres
      · have hev : evenK = false := by rw [heven]; exact beq_false_of_ne he
        have hpc : pickC evenK a [x] = x := by dsimp only [pickC]; rw [hev]; rfl
        rw [hpc] at hG
        have hx : ForcesOn ((a :: [x])[1]?.getD 0) (i + 1) (k + 2 - (i + 1)) :=
          hfp2 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))
        have hs : ForcesOn x (k + 2 - (i + 1)) (i + 1) := V002.forcesOn_symm hx
        rw [show k + 2 - (i + 1) = i + 2 from by omega, show i + 1 = k - i from by omega] at hs
        exact hs G hG

private theorem slide_step_forces {k i r1 r2 a c : ℕ} {w : List (ℕ × ℕ)}
    (hw : ∀ j, j < w.length → w[j]? = some (SqueezeBench.Ramsey3.Upper.V002.shearer (k - j)))
    (hik : i ≤ k) (hR1pos : 1 ≤ r1)
    (hR1 : ForcesOn r1 (i + 1) (k - i + 2))
    (hR2 : ForcesOn r2 (i + 2) (k - i + 1))
    (hA : ForcesOn a i (k - i + 2))
    (hC : ForcesOn c (i + 2) (k - i)) :
    let es0 := V001.stepVal r1 r2
    let es := if (i == 1) = true then r3Bound k w es0 else es0
    let b := walkerBnd a c r1 r2 es
    ForcesOn (if (k == 6 && i == 3) = true then min b 57 else b) (i + 2) (k - i + 2) := by
  dsimp only
  have hes0 : ForcesOn (V001.stepVal r1 r2) (i + 2) (k - i + 2) :=
    V002.stepVal_forces hR1 hR2 (by omega)
  have hes : ForcesOn (if (i == 1) = true then r3Bound k w (V001.stepVal r1 r2) else V001.stepVal r1 r2)
      (i + 2) (k - i + 2) := by
    split_ifs with hi1
    · have he : i = 1 := by simpa using hi1
      subst he
      have heq : k - 1 + 2 = k + 1 := by omega
      rw [heq] at hes0 ⊢
      exact r3Bound_forces hw hes0
    · exact hes0
  have hb : ForcesOn (walkerBnd a c r1 r2 (if (i == 1) = true then r3Bound k w (V001.stepVal r1 r2) else V001.stepVal r1 r2))
      (i + 2) (k - i + 2) := walkerBnd_forces hA hC hR1 hR2 hes
  intro V _ _ G hG
  by_cases h57 : (k == 6 && i == 3) = true
  · rw [if_pos h57] at hG
    simp only [Bool.and_eq_true, beq_iff_eq] at h57
    obtain ⟨rfl, rfl⟩ := h57
    exact fmin hb forcesOn_5_5_57 G hG
  · rw [if_neg h57] at hG
    exact hb G hG

private theorem slide_forces (k : ℕ) (evenK : Bool) (w : List (ℕ × ℕ))
    (heven : evenK = (k % 2 == 0))
    (hw : ∀ j, j < w.length → w[j]? = some (SqueezeBench.Ramsey3.Upper.V002.shearer (k - j))) :
    ∀ (i rem : ℕ) (p1 p2 acc : List ℕ),
      rem ≤ p1.length → rem ≤ p2.length →
      i + p1.length = (k + 3) / 2 →
      i + p2.length = (k + 2) / 2 + 1 →
      i + rem = (k + 4) / 2 - 1 →
      acc.length = i →
      (∀ t, t < p1.length → ForcesOn (p1[t]?.getD 0) (i + 1 + t) (k + 3 - (i + 1 + t))) →
      (∀ t, t < p1.length → 1 ≤ p1[t]?.getD 0) →
      (∀ t, t < p2.length → ForcesOn (p2[t]?.getD 0) (i + t) (k + 2 - (i + t))) →
      (∀ t, t < acc.length → ForcesOn (acc[t]?.getD 0) (i + 1 - t) (k + 4 - (i + 1 - t))) →
      ∀ t, t < (slide k evenK w i rem p1 p2 acc).length →
        ForcesOn ((slide k evenK w i rem p1 p2 acc)[t]?.getD 0)
          (i + rem + 1 - t) (k + 4 - (i + rem + 1 - t)) := by
  intro i rem
  induction rem generalizing i with
  | zero =>
    intro p1 p2 acc _ _ _ _ _ _ _ _ _ hacc
    exact hacc
  | succ rem ih =>
    intro p1 p2 acc h1 h2 hlen1 hlen2 hbound hlen_acc hfp1 hp1 hfp2 hacc
    cases p1 with
    | nil => cases h1
    | cons r1 p1t =>
      cases p2 with
      | nil => cases h2
      | cons a p2t =>
        have hik : i ≤ k := by omega
        have hR1 : ForcesOn r1 (i + 1) (k - i + 2) := by
          intro V _ _ G hG
          have h : ForcesOn ((r1 :: p1t)[0]?.getD 0) (i + 1 + 0) (k + 3 - (i + 1 + 0)) :=
            hfp1 0 (Nat.zero_lt_succ _)
          rw [show k + 3 - (i + 1 + 0) = k - i + 2 from by omega] at h
          exact h G hG
        have hR1pos : 1 ≤ r1 := hp1 0 (Nat.zero_lt_succ _)
        let r2 := pickR2 r1 p1t
        let c := pickC evenK a p2t
        have hR2 : ForcesOn r2 (i + 2) (k - i + 1) := slide_r2_forces hlen1 (by omega) hfp1 hR1
        have hA : ForcesOn a i (k - i + 2) := by
          intro V _ _ G hG
          have h : ForcesOn ((a :: p2t)[0]?.getD 0) (i + 0) (k + 2 - (i + 0)) :=
            hfp2 0 (Nat.zero_lt_succ _)
          rw [show k + 2 - (i + 0) = k - i + 2 from by omega] at h
          exact h G hG
        have hC : ForcesOn c (i + 2) (k - i) := slide_c_forces heven hlen2 (by omega) hfp2 hA
        let es0 := V001.stepVal r1 r2
        let es := if (i == 1) = true then r3Bound k w es0 else es0
        let b := walkerBnd a c r1 r2 es
        let b' := if (k == 6 && i == 3) = true then min b 57 else b
        have hb' : ForcesOn b' (i + 2) (k - i + 2) := slide_step_forces hw hik hR1pos hR1 hR2 hA hC
        have hstep := ih (i + 1) p1t p2t (b' :: acc)
          (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2)
          (by rw [List.length_cons] at hlen1; exact by rw [Nat.add_assoc, Nat.add_comm 1 p1t.length, ← Nat.add_assoc]; exact hlen1)
          (by rw [List.length_cons] at hlen2; exact by rw [Nat.add_assoc, Nat.add_comm 1 p2t.length, ← Nat.add_assoc]; exact hlen2)
          (by rw [Nat.add_assoc, Nat.add_comm 1 rem, ← Nat.add_assoc]; exact hbound)
          (by rw [List.length_cons, hlen_acc])
          (fun t ht V _ _ G hG => by
            have h : ForcesOn ((r1 :: p1t)[t + 1]?.getD 0) (i + 1 + (t + 1)) (k + 3 - (i + 1 + (t + 1))) :=
              hfp1 (t + 1) (Nat.succ_lt_succ ht)
            have hi : i + 1 + (t + 1) = i + 1 + 1 + t := Nat.add_right_comm (i + 1) t 1
            rw [hi] at h
            exact h G hG)
          (fun t ht => hp1 (t + 1) (Nat.succ_lt_succ ht))
          (fun t ht V _ _ G hG => by
            have h : ForcesOn ((a :: p2t)[t + 1]?.getD 0) (i + (t + 1)) (k + 2 - (i + (t + 1))) :=
              hfp2 (t + 1) (Nat.succ_lt_succ ht)
            have hi : i + (t + 1) = i + 1 + t := Nat.add_right_comm i t 1
            rw [hi] at h
            exact h G hG)
          (fun t ht => by
            cases t with
            | zero =>
              intro V _ _ G hG
              have hk' : k + 4 - (i + 1 + 1 - 0) = k - i + 2 := by omega
              rw [hk']
              exact hb' G hG
            | succ t' =>
              intro V _ _ G hG
              have h : ForcesOn (acc[t']?.getD 0) (i + 1 - t') (k + 4 - (i + 1 - t')) :=
                hacc t' (Nat.lt_of_succ_lt_succ ht)
              rw [Nat.succ_sub_succ]
              exact h G hG)
        have hidx : i + 1 + rem = i + (rem + 1) := Nat.add_right_comm i 1 rem
        intro t ht V _ _ G hG
        dsimp only [slide] at ht hG ⊢
        have hs : ForcesOn ((slide k evenK w (i + 1) rem p1t p2t (b' :: acc))[t]?.getD 0)
            (i + 1 + rem + 1 - t) (k + 4 - (i + 1 + rem + 1 - t)) := hstep t ht
        rw [hidx] at hs
        exact hs G hG

theorem nextL_forces (k : ℕ) (p1 p2 : List ℕ) (w : List (ℕ × ℕ))
    (hlen1 : p1.length = (k + 3) / 2 + 1) (hlen2 : p2.length = (k + 2) / 2 + 1)
    (h1 : ∀ t, t < p1.length → ForcesOn (p1[t]?.getD 0) t (k + 3 - t))
    (h2 : ∀ t, t < p2.length → ForcesOn (p2[t]?.getD 0) t (k + 2 - t))
    (hp : ∀ t, 1 ≤ t → t < p1.length → 1 ≤ p1[t]?.getD 0)
    (hw : ∀ j, j < w.length → w[j]? = some (SqueezeBench.Ramsey3.Upper.V002.shearer (k - j))) :
    ∀ j, j < (nextL k p1 p2 w).length → ForcesOn ((nextL k p1 p2 w)[j]?.getD 0) j (k + 4 - j) := by
  have hrev := slide_forces k (k % 2 == 0) w rfl hw 0 ((k + 4) / 2 - 1) p1.tail p2 []
    (by simp only [List.length_tail]; omega) (by omega)
    (by simp only [List.length_tail]; omega) (by omega)
    (by omega) rfl
    (fun t ht => by
      cases p1 with
      | nil => simp at hlen1
      | cons p0 p1t =>
        simp only [List.tail_cons] at ht ⊢
        intro V _ _ G hG
        have h : ForcesOn ((p0 :: p1t)[t + 1]?.getD 0) (t + 1) (k + 3 - (t + 1)) :=
          h1 (t + 1) (by simp at ht ⊢; omega)
        simp only [List.getElem?_cons_succ] at h
        rw [show t + 1 = 0 + 1 + t from by omega] at h
        exact h G hG)
    (fun t ht => by
      cases p1 with
      | nil => simp at hlen1
      | cons p0 p1t =>
        simp only [List.tail_cons] at ht ⊢
        exact hp (t + 1) (by omega) (by simp at ht ⊢; omega))
    (fun t ht => by
      have h : ForcesOn (p2[t]?.getD 0) t (k + 2 - t) := h2 t ht
      intro V _ _ G hG
      rw [show 0 + t = t from Nat.zero_add t]
      exact h G hG)
    (by simp)
  intro j hj
  unfold nextL at hj ⊢
  cases j with
  | zero => exact @forcesOn_zero_left 0 _
  | succ j1 =>
    cases j1 with
    | zero => exact @forcesOn_one_left _
    | succ i =>
      simp only [List.length_cons, List.getElem?_cons_succ] at hj ⊢
      have hlen_s : (slide k (k % 2 == 0) w 0 ((k + 4) / 2 - 1) p1.tail p2 []).length = (k + 4) / 2 - 1 := by
        rw [slide_len k (k % 2 == 0) w 0 ((k + 4) / 2 - 1) p1.tail p2 []
          (by simp only [List.length_tail]; omega) (by omega)]; simp
      rw [List.length_reverse] at hj
      have hi : i < (k + 4) / 2 - 1 := by omega
      have hget : (slide k (k % 2 == 0) w 0 ((k + 4) / 2 - 1) p1.tail p2 []).reverse[i]?
          = (slide k (k % 2 == 0) w 0 ((k + 4) / 2 - 1) p1.tail p2 [])[(k + 4) / 2 - 1 - 1 - i]? := by
        rw [List.getElem?_reverse (by omega)]
        congr 1; omega
      rw [hget]
      intro V _ _ G hG
      have hf : ForcesOn ((slide k (k % 2 == 0) w 0 ((k + 4) / 2 - 1) p1.tail p2 [])[(k + 4) / 2 - 1 - 1 - i]?.getD 0)
          (0 + ((k + 4) / 2 - 1) + 1 - ((k + 4) / 2 - 1 - 1 - i))
          (k + 4 - (0 + ((k + 4) / 2 - 1) + 1 - ((k + 4) / 2 - 1 - 1 - i))) :=
        hrev ((k + 4) / 2 - 1 - 1 - i) (by omega)
      have hidx : 0 + ((k + 4) / 2 - 1) + 1 - ((k + 4) / 2 - 1 - 1 - i) = i + 2 := by omega
      rw [hidx] at hf
      exact hf G hG

private theorem forcesOn_two_two : ForcesOn 2 2 2 := by
  intro V _ _ G hcard
  classical
  have hlt : 1 < Fintype.card V := by omega
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card hlt
  by_cases hadj : G.Adj u v
  · left; exact ⟨{u, v}, by
      refine ⟨?_, Finset.card_pair huv⟩
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hxy⟩
  · right; exact ⟨{u, v}, by
      refine ⟨?_, Finset.card_pair huv⟩
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact ⟨hxy, hadj⟩
      · exact ⟨hxy, fun h => hadj h.symm⟩
      · exact absurd rfl hxy⟩

theorem rows_forces : ∀ k,
    (∀ j, j < (rows k).1.length → ForcesOn ((rows k).1[j]?.getD 0) j (k + 3 - j)) ∧
    (∀ j, j < (rows k).2.1.length → ForcesOn ((rows k).2.1[j]?.getD 0) j (k + 2 - j)) := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro j hj; simp [rows] at hj; interval_cases j
      · exact @forcesOn_zero_left 0 _
      · exact @forcesOn_one_left _
      · exact @forcesOn_one_right _
    · intro j hj; simp [rows] at hj; interval_cases j
      · exact @forcesOn_zero_left 0 _
      · exact @forcesOn_one_left _
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨?_, ih.1⟩
      have heq : (rows 1).1 = [0, 1, 2] := by decide
      intro j hj; rw [heq] at hj ⊢; simp at hj; interval_cases j
      · exact @forcesOn_zero_left 0 _
      · exact @forcesOn_one_left _
      · exact forcesOn_two_two
    | succ k' =>
      refine ⟨?_, ?_⟩
      · intro j hj
        cases k' with
        | zero =>
          have heq : (rows 2).1 = [0, 1, 3] := by decide
          rw [heq] at hj ⊢; simp at hj; interval_cases j
          · exact @forcesOn_zero_left 0 _
          · exact @forcesOn_one_left _
          · intro V _ _ G hG
            have hs : ForcesOn (V001.stepVal 1 2) 2 3 :=
              V002.stepVal_forces (s := 1) (t := 2) (@forcesOn_one_left 3) forcesOn_two_two (show 1 ≤ 1 + 2 by decide)
            exact hs G hG
        | succ k'' =>
          intro V _ _ G hG
          have hf : ForcesOn ((nextL (k'' + 2) (rows (k'' + 2)).1 (rows (k'' + 2)).2.1 (rows (k'' + 2)).2.2)[j]?.getD 0) j (k'' + 2 + 4 - j) :=
            nextL_forces (k'' + 2) (rows (k'' + 2)).1 (rows (k'' + 2)).2.1 (rows (k'' + 2)).2.2
              (rows_len_eq (k'' + 2) (by omega)).1 (rows_len_eq (k'' + 2) (by omega)).2
              ih.1 ih.2 (rows_pos (k'' + 2)).1 (rows_shWin (k'' + 2)).2 j hj
          rw [show k'' + 2 + 4 - j = k'' + 1 + 1 + 1 + 3 - j from by omega] at hf
          exact hf G hG
      · intro j hj
        rw [show k' + 1 + 1 + 2 - j = k' + 1 + 3 - j from by omega]
        exact ih.1 j hj

theorem v_valid : SqueezeBench.UpperBoundHolds SqueezeBench.Ramsey.f v := by
  intro n
  rcases Nat.lt_or_ge n nMin with h | h
  · rw [SqueezeBench.Ramsey.f, if_pos h]; exact Nat.zero_le _
  · have h2 : 2 ≤ n := by rwa [nMin_eq] at h
    have hlt : n < (rows (2 * n - 3)).1.length := by
      have := (rows_len_ge (2 * n - 3)).1; omega
    have hf : ForcesOn ((rows (2 * n - 3)).1[n]?.getD 0) n (2 * n - 3 + 3 - n) :=
      (rows_forces (2 * n - 3)).1 n hlt
    rw [show 2 * n - 3 + 3 - n = n from by omega] at hf
    exact f_le_of_forces h (forces_of_forcesOn hf)

theorem valid : SqueezeBench.UpperBoundHolds SqueezeBench.Ramsey.f record :=
  SqueezeBench.minWith_valid V002.valid v_valid

theorem improves : SqueezeBench.ImprovesUpper SqueezeBench.Ramsey.Upper.V002.record record :=
  SqueezeBench.minWith_improves

theorem strict :
    SqueezeBench.StrictlyImprovesUpper SqueezeBench.Ramsey.nMin SqueezeBench.Ramsey.Upper.V002.record record :=
  SqueezeBench.minWith_strict (nMin := SqueezeBench.Ramsey.nMin) (n₀ := 5) (by decide) (by decide +kernel)

end SqueezeBench.Ramsey.Upper.V003
