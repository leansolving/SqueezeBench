import SqueezeBench.Problems.ExGirthFive.Records.Upper.V007.Def
import SqueezeBench.Problems.ExGirthFive.Records.Upper.V006.Proof

/-! Record V007 for ExGirthFive, upper direction, by Reid Ryo Kawane: the three obligations.
Keep the statements as written; they are copied from
`Challenges/ExGirthFive/Upper/V007.lean`.

General dual LP certificate `cert_gb` over `ℚ`: given `g b : ℕ → ℚ` and `L : ℚ` with
`0 ≤ b d`, `g d + g d' ≤ b d * d' + b d' * d` for all adjacent degree pairs
(`1 ≤ d, d' ≤ n - 1`, `d + d' ≤ n`), and `d + b d * (n - 1) ≤ d * g d + L` for all
`d ≤ n - 1`, every graph of girth `≥ 5` on `n` vertices satisfies `2m ≤ n L`.

Three closed-form `O(1)` families (no degree loop in `Def.lean`):
1. `boundR3`: `2 ≤ q`, `q ≤ r ≤ min(q + 4, 2q - 1)` (active degrees `{q, q + 1}`).
2. `boundSq`: `n = p²`, `p ≥ 3` (`2m ≤ p³ - p`).
3. `boundQm1`, `boundQm2`: `6 ≤ q`, `r ∈ {q - 1, q - 2}` (active degrees `{q - 1, q, q + 1}`).
-/

namespace SqueezeBench.ExGirthFive.Upper.V007

open Finset SimpleGraph

private lemma nat_sqrt_decomp (N : ℕ) :
    Nat.sqrt N * Nat.sqrt N + (N - Nat.sqrt N * Nat.sqrt N) = N := by
  have h1 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
  omega

private lemma adj_deg_bounds {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h3 : G.CliqueFree 3) {v u : Fin n} (huv : G.Adj v u) :
    1 ≤ G.degree v ∧ 1 ≤ G.degree u ∧ G.degree v + G.degree u ≤ n := by
  have hv : 1 ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨u, (mem_neighborFinset G v u).mpr huv⟩
  have hu : 1 ≤ G.degree u := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨v, (mem_neighborFinset G u v).mpr huv.symm⟩
  have hdisj : Disjoint (G.neighborFinset v) (G.neighborFinset u) := by
    rw [Finset.disjoint_left]
    intro w hwv hwu
    rw [mem_neighborFinset] at hwv hwu
    have hcl : G.IsNClique 3 {v, u, w} := by
      rw [SimpleGraph.is3Clique_triple_iff]
      exact ⟨huv, hwv, hwu⟩
    exact h3 {v, u, w} hcl
  have hsum : G.degree v + G.degree u ≤ n := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      ← Finset.card_union_of_disjoint hdisj]
    calc #(G.neighborFinset v ∪ G.neighborFinset u) ≤ #(univ : Finset (Fin n)) :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  exact ⟨hv, hu, hsum⟩

private lemma sum_nbr_flip {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (F : Fin n → Fin n → ℚ) :
    ∑ v : Fin n, ∑ u ∈ G.neighborFinset v, F v u =
      ∑ v : Fin n, ∑ u ∈ G.neighborFinset v, F u v := by
  have hrewrite : ∀ H : Fin n → Fin n → ℚ,
      ∑ v : Fin n, ∑ u ∈ G.neighborFinset v, H v u =
        ∑ v : Fin n, ∑ u : Fin n, if G.Adj v u then H v u else 0 := by
    intro H
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter]
    congr 1; ext u; simp [mem_neighborFinset]
  rw [hrewrite F, hrewrite (fun v u => F u v), Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h : G.Adj u v
  · simp [h, h.symm]
  · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
    simp [h, h']

/-- General dual LP certificate over `ℚ` for graphs of girth at least `5`. -/
theorem cert_gb {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h3 : G.CliqueFree 3) (h4 : SqueezeBench.ExGirthFive.NoTwoCommonNeighbours G)
    (g b : ℕ → ℚ) (L : ℚ)
    (hb : ∀ d, d ≤ n - 1 → 0 ≤ b d)
    (hpair : ∀ d d', 1 ≤ d → 1 ≤ d' → d ≤ n - 1 → d' ≤ n - 1 → d + d' ≤ n →
      g d + g d' ≤ b d * (d' : ℚ) + b d' * (d : ℚ))
    (hvert : ∀ d, d ≤ n - 1 → (d : ℚ) + b d * ((n - 1 : ℕ) : ℚ) ≤ (d : ℚ) * g d + L) :
    2 * (#G.edgeFinset : ℚ) ≤ (n : ℚ) * L := by
  have hdeg : ∀ v : Fin n, G.degree v ≤ n - 1 := by
    intro v
    have := G.degree_lt_card_verts v
    rw [Fintype.card_fin] at this
    omega
  have hle_edge : ∑ v : Fin n, ∑ u ∈ G.neighborFinset v, (g (G.degree v) + g (G.degree u)) ≤
      ∑ v : Fin n, ∑ u ∈ G.neighborFinset v,
        (b (G.degree v) * (G.degree u : ℚ) + b (G.degree u) * (G.degree v : ℚ)) := by
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u hu => ?_
    obtain ⟨h1, h2, hsum⟩ := adj_deg_bounds G h3 ((mem_neighborFinset G v u).mp hu)
    exact hpair _ _ h1 h2 (hdeg v) (hdeg u) hsum
  have hlhs : ∑ v : Fin n, ∑ u ∈ G.neighborFinset v, (g (G.degree v) + g (G.degree u)) =
      2 * ∑ v : Fin n, (G.degree v : ℚ) * g (G.degree v) := by
    calc ∑ v : Fin n, ∑ u ∈ G.neighborFinset v, (g (G.degree v) + g (G.degree u))
        = (∑ v : Fin n, ∑ u ∈ G.neighborFinset v, g (G.degree v)) +
          (∑ v : Fin n, ∑ u ∈ G.neighborFinset v, g (G.degree u)) := by
            simp_rw [Finset.sum_add_distrib]
      _ = (∑ v : Fin n, ∑ u ∈ G.neighborFinset v, g (G.degree v)) +
          (∑ v : Fin n, ∑ u ∈ G.neighborFinset v, g (G.degree v)) := by
            congr 1; exact sum_nbr_flip G (fun _ u => g (G.degree u))
      _ = 2 * ∑ v : Fin n, ∑ u ∈ G.neighborFinset v, g (G.degree v) := by ring
      _ = 2 * ∑ v : Fin n, (G.degree v : ℚ) * g (G.degree v) := by
            congr 1; refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
  have hrhs : ∑ v : Fin n, ∑ u ∈ G.neighborFinset v,
        (b (G.degree v) * (G.degree u : ℚ) + b (G.degree u) * (G.degree v : ℚ)) =
      2 * ∑ v : Fin n, b (G.degree v) * (∑ u ∈ G.neighborFinset v, (G.degree u : ℚ)) := by
    calc ∑ v : Fin n, ∑ u ∈ G.neighborFinset v,
            (b (G.degree v) * (G.degree u : ℚ) + b (G.degree u) * (G.degree v : ℚ))
        = (∑ v : Fin n, ∑ u ∈ G.neighborFinset v, b (G.degree v) * (G.degree u : ℚ)) +
          (∑ v : Fin n, ∑ u ∈ G.neighborFinset v, b (G.degree u) * (G.degree v : ℚ)) := by
            simp_rw [Finset.sum_add_distrib]
      _ = (∑ v : Fin n, ∑ u ∈ G.neighborFinset v, b (G.degree v) * (G.degree u : ℚ)) +
          (∑ v : Fin n, ∑ u ∈ G.neighborFinset v, b (G.degree v) * (G.degree u : ℚ)) := by
            congr 1; exact sum_nbr_flip G (fun v u => b (G.degree u) * (G.degree v : ℚ))
      _ = 2 * ∑ v : Fin n, ∑ u ∈ G.neighborFinset v, b (G.degree v) * (G.degree u : ℚ) := by ring
      _ = 2 * ∑ v : Fin n, b (G.degree v) * (∑ u ∈ G.neighborFinset v, (G.degree u : ℚ)) := by
            congr 1; refine Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum]
  rw [hlhs, hrhs] at hle_edge
  have hgb : ∑ v : Fin n, (G.degree v : ℚ) * g (G.degree v) ≤
      ∑ v : Fin n, b (G.degree v) * ((n - 1 : ℕ) : ℚ) := by
    have h1 : ∑ v : Fin n, (G.degree v : ℚ) * g (G.degree v) ≤
        ∑ v : Fin n, b (G.degree v) * (∑ u ∈ G.neighborFinset v, (G.degree u : ℚ)) := by
      linarith
    refine le_trans h1 (Finset.sum_le_sum fun v _ => ?_)
    have hnb : (∑ u ∈ G.neighborFinset v, (G.degree u : ℚ)) ≤ ((n - 1 : ℕ) : ℚ) := by
      exact_mod_cast V003.nbr_sum_le G h3 h4 v
    exact mul_le_mul_of_nonneg_left hnb (hb _ (hdeg v))
  have hvsum : ∑ v : Fin n, ((G.degree v : ℚ) + b (G.degree v) * ((n - 1 : ℕ) : ℚ)) ≤
      ∑ v : Fin n, ((G.degree v : ℚ) * g (G.degree v) + L) :=
    Finset.sum_le_sum fun v _ => hvert _ (hdeg v)
  simp_rw [Finset.sum_add_distrib] at hvsum
  have hconst : ∑ _v : Fin n, L = (n : ℚ) * L := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hE : ∑ v : Fin n, (G.degree v : ℚ) = 2 * (#G.edgeFinset : ℚ) := by
    exact_mod_cast SimpleGraph.sum_degrees_eq_twice_card_edges G
  rw [hconst, hE] at hvsum
  linarith

private lemma nat_bound_of_rat {n num den m : ℕ} (hden : 0 < den)
    (h : 2 * (m : ℚ) ≤ (n : ℚ) * ((num : ℚ) / (den : ℚ))) :
    m ≤ n * num / (2 * den) := by
  have hdq : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  have hmul : (m : ℚ) * (2 * (den : ℚ)) ≤ (n : ℚ) * (num : ℚ) := by
    have := mul_le_mul_of_nonneg_right h hdq.le
    field_simp [hdq.ne'] at this
    linarith
  have hnat : m * (2 * den) ≤ n * num := by exact_mod_cast hmul
  exact (Nat.le_div_iff_mul_le (by omega)).mpr hnat

-- ============================================================================
-- Family 1: boundR3 (`2 ≤ q`, `q ≤ r ≤ min(q + 4, 2q - 1)`)
-- ============================================================================

private def r3B (q r : ℕ) (d : ℕ) : ℚ :=
  let Q : ℚ := 3 * q + 1 - r
  let LN : ℚ := q * (Q + 1)
  let N : ℚ := (q : ℚ) * q + r
  if d ≤ q then 0
  else if d = q + 1 then 1 / Q
  else ((d : ℚ) * (Q - 1) - LN) / (Q * ((d : ℚ) * q - N))

private def r3G (q r : ℕ) (d : ℕ) : ℚ :=
  let Q : ℚ := 3 * q + 1 - r
  let L : ℚ := q * (Q + 1) / Q
  if d = 0 then 0
  else if d ≤ q - 1 then 1 - L / (d : ℚ)
  else if d = q then -1 / Q
  else if d = q + 1 then ((q : ℚ) + 1) / Q
  else (q : ℚ) * r3B q r d + 1 / Q

private lemma r3_b_bounds (q r d : ℕ) (hq : 2 ≤ q) (hqr : q ≤ r) (hr2 : r < 2 * q) (hd : q + 2 ≤ d) :
    let Q : ℚ := 3 * q + 1 - r
    (Q - 1) / (Q * q) ≤ r3B q r d ∧ r3B q r d ≤ 2 / Q ∧ 0 < (d : ℚ) * q - ((q : ℚ) * q + r) := by
  intro Q
  have hq_ge : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hq_pos : (0 : ℚ) < q := by linarith
  have hqr_q : (q : ℚ) ≤ r := by exact_mod_cast hqr
  have hr2_q : (r : ℚ) + 1 ≤ 2 * q := by exact_mod_cast hr2
  have hd_q : (q : ℚ) + 2 ≤ d := by exact_mod_cast hd
  have hQ_pos : 0 < Q := by simp only [Q]; linarith
  have hden : 0 < (d : ℚ) * q - ((q : ℚ) * q + r) := by
    have : 0 ≤ ((d : ℚ) - ((q : ℚ) + 2)) * q := mul_nonneg (by linarith) hq_pos.le
    linarith
  have hbd : r3B q r d = ((d : ℚ) * (Q - 1) - q * (Q + 1)) / (Q * ((d : ℚ) * q - ((q : ℚ) * q + r))) := by
    simp only [r3B, show ¬ d ≤ q by omega, show d ≠ q + 1 by omega, ↓reduceIte, Q]
  rw [hbd]
  refine ⟨?_, ?_, hden⟩
  · rw [div_le_div_iff₀ (mul_pos hQ_pos hq_pos) (mul_pos hQ_pos hden)]
    have h1 : (q : ℚ) * ((d : ℚ) * (Q - 1) - q * (Q + 1)) -
        (Q - 1) * ((d : ℚ) * q - ((q : ℚ) * q + r)) =
        (2 * q - r) * (r - q) := by simp only [Q]; ring
    have h2 : 0 ≤ (2 * (q : ℚ) - r) * (r - q) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ (Q : ℚ) * ((2 * (q : ℚ) - r) * (r - q)) := mul_nonneg hQ_pos.le h2
    linarith
  · rw [div_le_div_iff₀ (mul_pos hQ_pos hden) hQ_pos]
    have h1 : 2 * ((d : ℚ) * q - ((q : ℚ) * q + r)) - ((d : ℚ) * (Q - 1) - q * (Q + 1)) =
        ((d : ℚ) - q - 2) * (2 * q - (Q - 1)) := by simp only [Q]; ring
    have h2 : 0 ≤ ((d : ℚ) - q - 2) * (2 * (q : ℚ) - (Q - 1)) :=
      mul_nonneg (by linarith) (by simp only [Q]; linarith)
    have h3 : 0 ≤ Q * (((d : ℚ) - q - 2) * (2 * (q : ℚ) - (Q - 1))) := mul_nonneg hQ_pos.le h2
    linarith

private lemma r3_cert_aux (q r : ℕ) (hq : 2 ≤ q) (hqr : q ≤ r) (hr4 : r ≤ q + 4) (hr2 : r < 2 * q) :
    let Q : ℚ := 3 * q + 1 - r
    let L : ℚ := q * (Q + 1) / Q
    let N : ℚ := (q : ℚ) * q + r
    (∀ d : ℕ, 0 ≤ r3B q r d) ∧
    (∀ d : ℕ, (d : ℚ) + r3B q r d * N ≤ (d : ℚ) * r3G q r d + L) ∧
    (∀ d1 d2 : ℕ, 1 ≤ d1 → d1 ≤ d2 → r3G q r d1 + r3G q r d2 ≤ r3B q r d1 * d2 + r3B q r d2 * d1) := by
  intro Q L N
  have hq_ge : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hq_pos : (0 : ℚ) < q := by linarith
  have hqr_q : (q : ℚ) ≤ r := by exact_mod_cast hqr
  have hr4_q : (r : ℚ) ≤ q + 4 := by exact_mod_cast hr4
  have hr2_q : (r : ℚ) + 1 ≤ 2 * q := by exact_mod_cast hr2
  have hQ_ge1 : (1 : ℚ) ≤ Q := by simp only [Q]; linarith
  have hQ_pos : 0 < Q := by linarith
  have hL_gt_q : (q : ℚ) < L := by
    simp only [L]; rw [lt_div_iff₀ hQ_pos]; linarith
  have hb_nn : ∀ d : ℕ, 0 ≤ r3B q r d := by
    intro d
    by_cases h1 : d ≤ q
    · simp [r3B, h1]
    · by_cases h2 : d = q + 1
      · rw [h2]; simp only [r3B, show ¬ q + 1 ≤ q by omega, ↓reduceIte]
        exact div_nonneg (by norm_num) hQ_pos.le
      · exact le_trans (div_nonneg (by linarith) (mul_nonneg hQ_pos.le hq_pos.le))
          (r3_b_bounds q r d hq hqr hr2 (by omega)).1
  have hvert : ∀ d : ℕ, (d : ℚ) + r3B q r d * N ≤ (d : ℚ) * r3G q r d + L := by
    intro d
    by_cases h0 : d = 0
    · rw [h0]; simp [r3B, r3G]; linarith
    have hdp : (0 : ℚ) < d := by exact_mod_cast Nat.pos_of_ne_zero h0
    by_cases h1 : d ≤ q - 1
    · have hb1 : r3B q r d = 0 := by simp only [r3B, show d ≤ q by omega, ↓reduceIte]
      have hg1 : r3G q r d = 1 - L / d := by simp only [r3G, h0, h1, ↓reduceIte, L, Q]
      rw [hb1, hg1, zero_mul, add_zero, mul_sub, mul_div_cancel₀ _ hdp.ne']
      linarith
    by_cases h2 : d = q
    · rw [h2]
      have hb1 : r3B q r q = 0 := by simp only [r3B, le_refl, ↓reduceIte]
      have hg1 : r3G q r q = -1 / Q := by
        simp only [r3G, show q ≠ 0 by omega, show ¬ q ≤ q - 1 by omega, ↓reduceIte, Q]
      rw [hb1, hg1, zero_mul, add_zero]
      have hsum : (q : ℚ) * (-1 / Q) + L = (q : ℚ) := by
        change (q : ℚ) * (-1 / Q) + (q : ℚ) * (Q + 1) / Q = (q : ℚ)
        rw [show (q : ℚ) * (-1 / Q) + (q : ℚ) * (Q + 1) / Q = (q : ℚ) * (Q / Q) by ring,
          div_self hQ_pos.ne', mul_one]
      exact hsum.ge
    by_cases h3 : d = q + 1
    · rw [h3]
      have hb1 : r3B q r (q + 1) = 1 / Q := by simp only [r3B, show ¬ q + 1 ≤ q by omega, ↓reduceIte, Q]
      have hg1 : r3G q r (q + 1) = ((q : ℚ) + 1) / Q := by
        simp only [r3G, show q + 1 ≠ 0 by omega, show ¬ q + 1 ≤ q - 1 by omega,
          show q + 1 ≠ q by omega, ↓reduceIte, Q]
      rw [hb1, hg1, Nat.cast_add, Nat.cast_one]
      refine le_of_eq (mul_left_cancel₀ hQ_pos.ne' ?_)
      have h1' : Q * (1 / Q) = 1 := by rw [mul_one_div, div_self hQ_pos.ne']
      have h2' : Q * (((q : ℚ) + 1) / Q) = (q : ℚ) + 1 := mul_div_cancel₀ _ hQ_pos.ne'
      have h3' : Q * L = (q : ℚ) * (Q + 1) := mul_div_cancel₀ _ hQ_pos.ne'
      have hN' : N = (q : ℚ) * q + r := rfl
      have hQ' : Q = 3 * q + 1 - r := rfl
      calc Q * (((q : ℚ) + 1) + 1 / Q * N) = Q * ((q : ℚ) + 1) + (Q * (1 / Q)) * N := by ring
        _ = Q * ((q : ℚ) + 1) + N := by rw [h1', one_mul]
        _ = ((q : ℚ) + 1) * ((q : ℚ) + 1) + (q : ℚ) * (Q + 1) := by rw [hQ', hN']; ring
        _ = ((q : ℚ) + 1) * (Q * (((q : ℚ) + 1) / Q)) + Q * L := by rw [h2', h3']
        _ = Q * (((q : ℚ) + 1) * (((q : ℚ) + 1) / Q) + L) := by ring
    · have h4 : q + 2 ≤ d := by omega
      have hden := (r3_b_bounds q r d hq hqr hr2 h4).2.2
      have hg : r3G q r d = (q : ℚ) * r3B q r d + 1 / Q := by
        simp only [r3G, h0, h1, h2, h3, ↓reduceIte, Q]
      have hb : r3B q r d = ((d : ℚ) * (Q - 1) - q * (Q + 1)) / (Q * ((d : ℚ) * q - N)) := by
        simp only [r3B, show ¬ d ≤ q by omega, h3, ↓reduceIte, Q, N]
      rw [hg, hb]
      change (d : ℚ) + _ * N ≤ (d : ℚ) * (_ + 1 / Q) + (q : ℚ) * (Q + 1) / Q
      have hdenN : (d : ℚ) * q - N ≠ 0 := by dsimp only [N]; exact hden.ne'
      refine le_of_eq ?_
      field_simp [hQ_pos.ne', hdenN]; ring
  have hpair : ∀ d1 d2 : ℕ, 1 ≤ d1 → d1 ≤ d2 →
      r3G q r d1 + r3G q r d2 ≤ r3B q r d1 * d2 + r3B q r d2 * d1 := by
    intro d1 d2 h1 hle
    have hd1p : (0 : ℚ) < d1 := by exact_mod_cast h1
    have hd2p : (0 : ℚ) < d2 := by exact_mod_cast (by omega : 1 ≤ d2)
    have h1ne : d1 ≠ 0 := by omega
    have h2ne : d2 ≠ 0 := by omega
    by_cases a1 : d1 ≤ q - 1
    · have hd1_le : (d1 : ℚ) ≤ q - 1 := by
        have : (d1 : ℚ) + 1 ≤ q := by exact_mod_cast (by omega : d1 + 1 ≤ q)
        linarith
      have hb1 : r3B q r d1 = 0 := by simp [r3B, show d1 ≤ q by omega]
      have hg1 : r3G q r d1 = 1 - L / d1 := by simp only [r3G, h1ne, a1, ↓reduceIte, L, Q]
      rw [hb1, hg1, zero_mul, zero_add]
      by_cases a2 : d2 ≤ q - 1
      · have hd2_le : (d2 : ℚ) ≤ q - 1 := by
          have : (d2 : ℚ) + 1 ≤ q := by exact_mod_cast (by omega : d2 + 1 ≤ q)
          linarith
        have hb2 : r3B q r d2 = 0 := by simp [r3B, show d2 ≤ q by omega]
        have hg2 : r3G q r d2 = 1 - L / d2 := by simp only [r3G, h2ne, a2, ↓reduceIte, L, Q]
        rw [hb2, hg2, zero_mul]
        have t1 : 1 - L / d1 ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hd1p]; linarith
        have t2 : 1 - L / d2 ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hd2p]; linarith
        linarith
      by_cases a2q : d2 = q
      · rw [a2q]
        have hb2 : r3B q r q = 0 := by simp only [r3B, le_refl, ↓reduceIte]
        have hg2 : r3G q r q = -1 / Q := by
          simp only [r3G, show q ≠ 0 by omega, show ¬ q ≤ q - 1 by omega, ↓reduceIte, Q]
        rw [hb2, hg2, zero_mul]
        have hpos : 0 ≤ (q : ℚ) * (Q + 1) - (d1 : ℚ) * (Q - 1) := by
          have := mul_le_mul_of_nonneg_right (show (d1 : ℚ) ≤ q by linarith) (show 0 ≤ Q - 1 by linarith)
          linarith
        have heq : 1 - L / (d1 : ℚ) + -1 / Q = -((q : ℚ) * (Q + 1) - (d1 : ℚ) * (Q - 1)) / (Q * d1) := by
          change 1 - ((q : ℚ) * (Q + 1) / Q) / d1 + -1 / Q = _
          rw [div_div]
          refine mul_left_cancel₀ (mul_pos hQ_pos hd1p).ne' ?_
          have h1' : (Q * d1) * (((q : ℚ) * (Q + 1)) / (Q * d1)) = (q : ℚ) * (Q + 1) :=
            mul_div_cancel₀ _ (mul_pos hQ_pos hd1p).ne'
          have h2' : Q * ((-1 : ℚ) / Q) = -1 := mul_div_cancel₀ _ hQ_pos.ne'
          have h3' : (Q * d1) * (-((q : ℚ) * (Q + 1) - (d1 : ℚ) * (Q - 1)) / (Q * d1)) =
              -((q : ℚ) * (Q + 1) - (d1 : ℚ) * (Q - 1)) :=
            mul_div_cancel₀ _ (mul_pos hQ_pos hd1p).ne'
          calc (Q * d1) * (1 - (q : ℚ) * (Q + 1) / (Q * d1) + -1 / Q)
              = Q * d1 - (Q * d1) * ((q : ℚ) * (Q + 1) / (Q * d1)) + d1 * (Q * (-1 / Q)) := by ring
            _ = Q * d1 - (q : ℚ) * (Q + 1) + d1 * (-1) := by rw [h1', h2']
            _ = -((q : ℚ) * (Q + 1) - (d1 : ℚ) * (Q - 1)) := by ring
            _ = (Q * d1) * (-((q : ℚ) * (Q + 1) - (d1 : ℚ) * (Q - 1)) / (Q * d1)) := h3'.symm
        rw [heq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hQ_pos hd1p).le
      by_cases a2qp : d2 = q + 1
      · rw [a2qp]
        have hb2 : r3B q r (q + 1) = 1 / Q := by
          simp only [r3B, show ¬ q + 1 ≤ q by omega, ↓reduceIte, Q]
        have hg2 : r3G q r (q + 1) = ((q : ℚ) + 1) / Q := by
          simp only [r3G, show q + 1 ≠ 0 by omega, show ¬ q + 1 ≤ q - 1 by omega,
            show q + 1 ≠ q by omega, ↓reduceIte, Q]
        rw [hb2, hg2]
        have hpos : 0 ≤ ((q : ℚ) - d1) * (Q + 1 - d1) :=
          mul_nonneg (by linarith) (by simp only [Q]; linarith)
        rw [← sub_nonneg]
        have hrew : 1 / Q * (d1 : ℚ) - (1 - L / (d1 : ℚ) + ((q : ℚ) + 1) / Q) =
            ((q : ℚ) - d1) * (Q + 1 - d1) / (Q * d1) := by
          change 1 / Q * (d1 : ℚ) - (1 - ((q : ℚ) * (Q + 1) / Q) / d1 + ((q : ℚ) + 1) / Q) = _
          rw [div_div]
          refine mul_left_cancel₀ (mul_pos hQ_pos hd1p).ne' ?_
          have h1' : Q * (1 / Q) = 1 := by rw [mul_one_div, div_self hQ_pos.ne']
          have h2' : (Q * d1) * ((q : ℚ) * (Q + 1) / (Q * d1)) = (q : ℚ) * (Q + 1) :=
            mul_div_cancel₀ _ (mul_pos hQ_pos hd1p).ne'
          have h3' : Q * (((q : ℚ) + 1) / Q) = (q : ℚ) + 1 := mul_div_cancel₀ _ hQ_pos.ne'
          have h4' : (Q * d1) * (((q : ℚ) - d1) * (Q + 1 - d1) / (Q * d1)) =
              ((q : ℚ) - d1) * (Q + 1 - d1) := mul_div_cancel₀ _ (mul_pos hQ_pos hd1p).ne'
          calc (Q * d1) * (1 / Q * d1 - (1 - (q : ℚ) * (Q + 1) / (Q * d1) + ((q : ℚ) + 1) / Q))
              = d1 * d1 * (Q * (1 / Q)) - Q * d1 +
                  (Q * d1) * ((q : ℚ) * (Q + 1) / (Q * d1)) - d1 * (Q * (((q : ℚ) + 1) / Q)) := by ring
            _ = d1 * d1 * 1 - Q * d1 + (q : ℚ) * (Q + 1) - d1 * ((q : ℚ) + 1) := by rw [h1', h2', h3']
            _ = ((q : ℚ) - d1) * (Q + 1 - d1) := by ring
            _ = (Q * d1) * (((q : ℚ) - d1) * (Q + 1 - d1) / (Q * d1)) := h4'.symm
        rw [hrew]; exact div_nonneg hpos (mul_pos hQ_pos hd1p).le
      · have hbb := (r3_b_bounds q r d2 hq hqr hr2 (by omega)).2.1
        have hg2 : r3G q r d2 = (q : ℚ) * r3B q r d2 + 1 / Q := by
          simp only [r3G, h2ne, a2, a2q, a2qp, ↓reduceIte, Q]
        rw [hg2]
        have h1' : r3B q r d2 * ((q : ℚ) - d1) ≤ (2 / Q) * (q - d1) :=
          mul_le_mul_of_nonneg_right hbb (by linarith)
        have hfac : (q : ℚ) * (Q + 1) - (d1 : ℚ) * (Q + 1 + 2 * q - 2 * d1) =
            (q - d1) * (Q + 1 - 2 * d1) := by ring
        have hpos : 0 ≤ ((q : ℚ) - d1) * (Q + 1 - 2 * d1) :=
          mul_nonneg (by linarith) (by simp only [Q]; linarith)
        have h2' : 1 - (q : ℚ) * (Q + 1) / Q / d1 + 1 / Q + (2 / Q) * (q - d1) ≤ 0 := by
          field_simp [hQ_pos.ne', hd1p.ne']; linarith
        change 1 - (q : ℚ) * (Q + 1) / Q / d1 + ((q : ℚ) * r3B q r d2 + 1 / Q) ≤ r3B q r d2 * d1
        linarith
    by_cases a1q : d1 = q
    · rw [a1q]
      have hb1 : r3B q r q = 0 := by simp [r3B]
      have hg1 : r3G q r q = -1 / Q := by
        simp only [r3G, show q ≠ 0 by omega, show ¬ q ≤ q - 1 by omega, ↓reduceIte, Q]
      rw [hb1, hg1, zero_mul, zero_add]
      by_cases a2q : d2 = q
      · rw [a2q, hb1, hg1, zero_mul]
        linarith [div_nonpos_of_nonpos_of_nonneg (show (-1 : ℚ) ≤ 0 by norm_num) hQ_pos.le]
      by_cases a2qp : d2 = q + 1
      · rw [a2qp]
        have hb2 : r3B q r (q + 1) = 1 / Q := by
          simp only [r3B, show ¬ q + 1 ≤ q by omega, ↓reduceIte, Q]
        have hg2 : r3G q r (q + 1) = ((q : ℚ) + 1) / Q := by
          simp only [r3G, show q + 1 ≠ 0 by omega, show ¬ q + 1 ≤ q - 1 by omega,
            show q + 1 ≠ q by omega, ↓reduceIte, Q]
        rw [hb2, hg2]
        exact le_of_eq (by ring)
      · have hg2 : r3G q r d2 = (q : ℚ) * r3B q r d2 + 1 / Q := by
          simp only [r3G, h2ne, show ¬ d2 ≤ q - 1 by omega, a2q, a2qp, ↓reduceIte, Q]
        rw [hg2]; have : -1 / Q + ((q : ℚ) * r3B q r d2 + 1 / Q) = r3B q r d2 * q := by ring
        linarith
    by_cases a1qp : d1 = q + 1
    · rw [a1qp]
      have hb1 : r3B q r (q + 1) = 1 / Q := by
        simp only [r3B, show ¬ q + 1 ≤ q by omega, ↓reduceIte, Q]
      have hg1 : r3G q r (q + 1) = ((q : ℚ) + 1) / Q := by
        simp only [r3G, show q + 1 ≠ 0 by omega, show ¬ q + 1 ≤ q - 1 by omega,
          show q + 1 ≠ q by omega, ↓reduceIte, Q]
      rw [hb1, hg1]
      by_cases a2qp : d2 = q + 1
      · rw [a2qp, hb1, hg1]; simp only [Nat.cast_add, Nat.cast_one]
        exact le_of_eq (by ring)
      · have hd2_ge : (q : ℚ) + 2 ≤ d2 := by exact_mod_cast (by omega : q + 2 ≤ d2)
        have hb2nn : 0 ≤ r3B q r d2 := hb_nn d2
        have hg2 : r3G q r d2 = (q : ℚ) * r3B q r d2 + 1 / Q := by
          simp only [r3G, h2ne, show ¬ d2 ≤ q - 1 by omega, show d2 ≠ q by omega, a2qp, ↓reduceIte, Q]
        rw [hg2]; simp only [Nat.cast_add, Nat.cast_one]
        have hstep : ((q : ℚ) + 2) / Q ≤ (d2 : ℚ) / Q := div_le_div_of_nonneg_right hd2_ge hQ_pos.le
        have : 1 / Q * (d2 : ℚ) = (d2 : ℚ) / Q := by ring
        have : ((q : ℚ) + 1) / Q + 1 / Q = ((q : ℚ) + 2) / Q := by ring
        linarith
    · have hd1_ge : (q : ℚ) + 2 ≤ d1 := by exact_mod_cast (by omega : q + 2 ≤ d1)
      have hd2_ge : (q : ℚ) + 2 ≤ d2 := by exact_mod_cast (by omega : q + 2 ≤ d2)
      have hb1lo := (r3_b_bounds q r d1 hq hqr hr2 (by omega)).1
      have hb2lo := (r3_b_bounds q r d2 hq hqr hr2 (by omega)).1
      have hg1 : r3G q r d1 = (q : ℚ) * r3B q r d1 + 1 / Q := by
        simp only [r3G, h1ne, a1, a1q, a1qp, ↓reduceIte, Q]
      have hg2 : r3G q r d2 = (q : ℚ) * r3B q r d2 + 1 / Q := by
        simp only [r3G, h2ne, show ¬ d2 ≤ q - 1 by omega, show d2 ≠ q by omega,
          show d2 ≠ q + 1 by omega, ↓reduceIte, Q]
      rw [hg1, hg2]
      have hbl_nn : 0 ≤ (Q - 1) / (Q * q) := div_nonneg (by linarith) (mul_nonneg hQ_pos.le hq_pos.le)
      have hb1_nn : 0 ≤ r3B q r d1 := le_trans hbl_nn hb1lo
      have hb2_nn : 0 ≤ r3B q r d2 := le_trans hbl_nn hb2lo
      have h2_d2 : (2 : ℚ) ≤ (d2 : ℚ) - q := by linarith
      have h2_d1 : (2 : ℚ) ≤ (d1 : ℚ) - q := by linarith
      have hp1 : ((Q - 1) / (Q * q)) * 2 ≤ r3B q r d1 * ((d2 : ℚ) - q) :=
        mul_le_mul hb1lo h2_d2 (by norm_num) hb1_nn
      have hp2 : ((Q - 1) / (Q * q)) * 2 ≤ r3B q r d2 * ((d1 : ℚ) - q) :=
        mul_le_mul hb2lo h2_d1 (by norm_num) hb2_nn
      have hkey : 2 / Q ≤ 4 * ((Q - 1) / (Q * q)) := by
        rw [show 4 * ((Q - 1) / (Q * q)) = 4 * (Q - 1) / (Q * q) by ring]
        rw [div_le_div_iff₀ hQ_pos (mul_pos hQ_pos hq_pos)]
        have : 2 * (q : ℚ) ≤ 4 * (Q - 1) := by simp only [Q]; linarith
        have := mul_le_mul_of_nonneg_left this hQ_pos.le
        linarith
      have e1 : r3B q r d1 * ((d2 : ℚ) - q) = r3B q r d1 * d2 - q * r3B q r d1 := by ring
      have e2 : r3B q r d2 * ((d1 : ℚ) - q) = r3B q r d2 * d1 - q * r3B q r d2 := by ring
      have h2Q : 1 / Q + 1 / Q = 2 / Q := by ring
      linarith
  exact ⟨hb_nn, hvert, hpair⟩

theorem boundR3_valid : SqueezeBench.UpperBoundHolds SqueezeBench.ExGirthFive.f boundR3 := by
  intro n
  simp only [boundR3]
  split_ifs with h
  · obtain ⟨hq, hqr, hr4, hr2⟩ := h
    set q := Nat.sqrt (n - 1)
    set r := n - 1 - q * q
    have hN : q * q + r = n - 1 := nat_sqrt_decomp (n - 1)
    have hn : SqueezeBench.ExGirthFive.nMin ≤ n := by
      rw [SqueezeBench.ExGirthFive.nMin_eq]
      have : 2 * 2 ≤ q * q := Nat.mul_le_mul hq hq
      omega
    refine SqueezeBench.ExGirthFive.f_le_of_forall_cliqueFree_noTwoCommonNeighbours hn fun G _ h3 h4 => ?_
    obtain ⟨hb_nn, hvert, hpair⟩ := r3_cert_aux q r hq hqr hr4 hr2
    have hN_q : ((n - 1 : ℕ) : ℚ) = (q : ℚ) * q + r := by exact_mod_cast hN.symm
    have hrat := cert_gb G h3 h4 (r3G q r) (r3B q r) (q * ((3 * q + 1 - r : ℚ) + 1) / (3 * q + 1 - r))
      (fun d _ => hb_nn d)
      (fun d1 d2 h1 h2 _ _ _ => by
        rcases le_total d1 d2 with hle | hle
        · exact hpair d1 d2 h1 hle
        · have := hpair d2 d1 h2 hle; linarith)
      (fun d _ => by rw [hN_q]; exact hvert d)
    have hnum_eq : ((q * (3 * q + 2 - r) : ℕ) : ℚ) = q * ((3 * q + 1 - r : ℚ) + 1) := by
      have : r ≤ 3 * q + 2 := by omega
      simp only [Nat.cast_mul, Nat.cast_sub this, Nat.cast_add, Nat.cast_ofNat]; ring
    have hden_eq : ((3 * q + 1 - r : ℕ) : ℚ) = 3 * q + 1 - r := by
      have : r ≤ 3 * q + 1 := by omega
      simp only [Nat.cast_sub this, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    exact nat_bound_of_rat (by omega : 0 < 3 * q + 1 - r) (by rwa [hnum_eq, hden_eq])
  · have := SqueezeBench.ExGirthFive.f_le_choose_two n
    rwa [Nat.choose_two_right] at this

-- ============================================================================
-- Family 2: boundSq (`n = p²`, `p ≥ 3`, `2m ≤ p³ - p`)
-- ============================================================================

theorem boundSq_valid : SqueezeBench.UpperBoundHolds SqueezeBench.ExGirthFive.f boundSq := by
  intro n
  simp only [boundSq]
  split_ifs with h
  · obtain ⟨hp, hsq⟩ := h
    set p := Nat.sqrt n
    have hn : SqueezeBench.ExGirthFive.nMin ≤ n := by
      rw [SqueezeBench.ExGirthFive.nMin_eq]
      have : 3 * 3 ≤ p * p := Nat.mul_le_mul hp hp
      omega
    refine SqueezeBench.ExGirthFive.f_le_of_forall_cliqueFree_noTwoCommonNeighbours hn fun G _ h3 h4 => ?_
    have hp_ge : (3 : ℚ) ≤ p := by exact_mod_cast hp
    have hp_pos : (0 : ℚ) < p := by linarith
    have hL_eq : (p : ℚ) - 1 / p = ((p : ℚ) * p - 1) / p := by field_simp [hp_pos.ne']
    have hN_eq : ((n - 1 : ℕ) : ℚ) = (p : ℚ) * p - 1 := by
      have h1 : 1 ≤ n := by have : 3 * 3 ≤ p * p := Nat.mul_le_mul hp hp; omega
      have : ((n - 1 : ℕ) : ℚ) + 1 = (p : ℚ) * p := by exact_mod_cast (by omega : n - 1 + 1 = p * p)
      linarith
    let L : ℚ := (p : ℚ) - 1 / p
    let b : ℕ → ℚ := fun d => if d < p then 0 else 1 / p
    let g : ℕ → ℚ := fun d => if d = 0 then 0 else if d < p then 1 - L / d else 1
    have hb : ∀ d, d ≤ n - 1 → 0 ≤ b d := fun d _ => by
      by_cases hd : d < p
      · simp [b, hd]
      · simp [b, hd]
    have hvert : ∀ d, d ≤ n - 1 → (d : ℚ) + b d * ((n - 1 : ℕ) : ℚ) ≤ (d : ℚ) * g d + L := by
      intro d _
      by_cases h0 : d = 0
      · rw [h0]
        simp only [b, g, L, Nat.cast_zero, zero_mul, zero_add, if_pos (by omega : 0 < p), ↓reduceIte]
        have : 1 / (p : ℚ) ≤ 1 := by rw [div_le_one hp_pos]; linarith
        linarith
      have hdp : (0 : ℚ) < d := by exact_mod_cast Nat.pos_of_ne_zero h0
      by_cases hd : d < p
      · simp only [b, g, h0, hd, ↓reduceIte]; field_simp [hdp.ne']; linarith
      · simp only [b, g, h0, hd, ↓reduceIte, hN_eq, L]; field_simp [hp_pos.ne']; linarith
    have hpair : ∀ d1 d2, 1 ≤ d1 → 1 ≤ d2 → d1 ≤ n - 1 → d2 ≤ n - 1 → d1 + d2 ≤ n →
        g d1 + g d2 ≤ b d1 * d2 + b d2 * d1 := by
      have hord : ∀ d1 d2, 1 ≤ d1 → d1 ≤ d2 → g d1 + g d2 ≤ b d1 * d2 + b d2 * d1 := by
        intro d1 d2 h1 hle
        have hd1p : (0 : ℚ) < d1 := by exact_mod_cast h1
        have hd2p : (0 : ℚ) < d2 := by exact_mod_cast (by omega : 1 ≤ d2)
        have h1ne : d1 ≠ 0 := by omega
        have h2ne : d2 ≠ 0 := by omega
        by_cases a1 : d1 < p
        · have hd1_lt : (d1 : ℚ) + 1 ≤ p := by exact_mod_cast a1
          have h1p : 1 / (p : ℚ) ≤ 1 := by rw [div_le_one hp_pos]; linarith
          have hd1L : (d1 : ℚ) ≤ L := by simp only [L]; linarith
          by_cases a2 : d2 < p
          · have hd2_lt : (d2 : ℚ) + 1 ≤ p := by exact_mod_cast a2
            have hd2L : (d2 : ℚ) ≤ L := by simp only [L]; linarith
            simp only [b, g, h1ne, h2ne, a1, a2, ↓reduceIte]
            have t1 : 1 - L / d1 ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hd1p]; linarith
            have t2 : 1 - L / d2 ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hd2p]; linarith
            linarith
          · simp only [b, g, h1ne, h2ne, a1, a2, ↓reduceIte, L]
            have hsq_nn : 0 ≤ ((p : ℚ) - d1) ^ 2 - 1 := by
              have : 1 ≤ (p : ℚ) - d1 := by linarith
              have : 0 ≤ ((p : ℚ) - d1 - 1) * ((p : ℚ) - d1 + 1) := mul_nonneg (by linarith) (by linarith)
              linarith
            field_simp [hp_pos.ne', hd1p.ne']; linarith
        · have hd1_ge : (p : ℚ) ≤ d1 := by exact_mod_cast (by omega : p ≤ d1)
          have hd2_ge : (p : ℚ) ≤ d2 := by exact_mod_cast (by omega : p ≤ d2)
          simp only [b, g, h1ne, h2ne, a1, show ¬ d2 < p by omega, ↓reduceIte]
          field_simp [hp_pos.ne']; linarith
      intro d1 d2 h1 h2 _ _ _
      rcases le_total d1 d2 with hle | hle
      · exact hord d1 d2 h1 hle
      · have := hord d2 d1 h2 hle; linarith
    have hrat := cert_gb G h3 h4 g b L hb hpair hvert
    have hnum_eq : (n : ℚ) * L = (p : ℚ) * ((p : ℚ) * p - 1) := by
      have hn_q : (n : ℚ) = (p : ℚ) * p := by exact_mod_cast hsq.symm
      rw [hn_q, show L = ((p : ℚ) * p - 1) / p from hL_eq]; field_simp [hp_pos.ne']
    rw [hnum_eq] at hrat
    have hnat : 2 * #G.edgeFinset ≤ p * (p * p - 1) := by
      have h1 : 1 ≤ p * p := by have : 3 * 3 ≤ p * p := Nat.mul_le_mul hp hp; omega
      have : (2 * (#G.edgeFinset : ℚ)) ≤ ((p * (p * p - 1) : ℕ) : ℚ) := by
        simpa [Nat.cast_sub h1] using hrat
      exact_mod_cast this
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
  · have := SqueezeBench.ExGirthFive.f_le_choose_two n
    rwa [Nat.choose_two_right] at this

theorem v_valid : SqueezeBench.UpperBoundHolds SqueezeBench.ExGirthFive.f v := by
  intro n
  exact le_min (boundR3_valid n) (boundSq_valid n)

theorem valid : SqueezeBench.UpperBoundHolds SqueezeBench.ExGirthFive.f record :=
  SqueezeBench.minWith_valid SqueezeBench.ExGirthFive.Upper.V006.valid v_valid

theorem improves : SqueezeBench.ImprovesUpper SqueezeBench.ExGirthFive.Upper.V006.record record :=
  SqueezeBench.minWith_improves

theorem strict :
    SqueezeBench.StrictlyImprovesUpper SqueezeBench.ExGirthFive.nMin
      SqueezeBench.ExGirthFive.Upper.V006.record record :=
  SqueezeBench.minWith_strict (nMin := SqueezeBench.ExGirthFive.nMin) (n₀ := 14)
    (by decide) (by decide +kernel)

end SqueezeBench.ExGirthFive.Upper.V007
