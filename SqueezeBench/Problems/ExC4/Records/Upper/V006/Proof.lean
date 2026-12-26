import SqueezeBench.Problems.ExC4.Records.Upper.V006.Def
import SqueezeBench.Problems.ExC4.Records.Upper.V005.Proof

/- Natsuki Yamaguchi (Copull) · https://copull.ai · https://github.com/copull-ai/proofs -/

namespace SqueezeBench.ExC4.Upper.V006
open Finset SimpleGraph V004

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Every neighbour of x that sees no other neighbour of x pays no loss at all. -/
theorem parity_cost (hG : NoTwoCommonNeighbours G) (x : Fin n) :
    2 * #G.edgeFinset + G.degree x % 2 ≤
      G.degree x + (∑ v ∈ univ.erase x, #(aset G x v)) + (n-1) := by
  let L := V005.lone G x
  have sub : L ⊆ univ.erase x := by
    intro v hv
    have e := (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hv).1
    exact mem_erase.mpr ⟨e.ne.symm, mem_univ _⟩
  have eq : ∑ v ∈ univ.erase x, (if v ∈ L then 1 else 0 : ℕ) = #L := by
    rw [← sum_filter]
    simp [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub]
  have pay : ∑ v ∈ univ.erase x, (G.degree v + (if v ∈ L then 1 else 0)) ≤
      ∑ v ∈ univ.erase x, (#(aset G x v) + 1) := by
    refine sum_le_sum fun v hv => ?_
    by_cases h : v ∈ L
    · have h' := mem_sdiff.mp h
      have inc : G.neighborFinset v ⊆ aset G x v := by
        intro z hz
        have ez := (G.mem_neighborFinset _ _).mp hz
        refine (mem_aset G).mpr ⟨ez, fun ex => h'.2 ?_⟩
        exact (V003.mem_mset G).mpr ⟨z, (G.mem_neighborFinset _ _).mp h'.1, ex, ez⟩
      rw [if_pos h, ← card_neighborFinset_eq_degree]
      exact Nat.add_le_add_right (card_le_card inc) _
    · rw [if_neg h, add_zero]
      exact degree_le_aset G hG (ne_of_mem_erase hv)
  rw [sum_add_distrib, eq, sum_add_distrib, sum_const, card_erase_of_mem (mem_univ x),
    card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at pay
  have hl : G.degree x % 2 ≤ #L := V005.card_lone G hG x
  have hs := add_sum_erase univ (fun v => G.degree v) (mem_univ x)
  rw [G.sum_degrees_eq_twice_card_edges] at hs
  omega

/-- After erasing x, the restricted neighbourhoods belonging to its neighbours
    are pairwise disjoint inside the n − d − 1 non-neighbours other than x. -/
theorem first_row (hG : NoTwoCommonNeighbours G) (x : Fin n) :
    (∑ v ∈ G.neighborFinset x, #(aset G x v)) ≤ n - 1 := by
  let N := G.neighborFinset x
  let A := fun v => (aset G x v).erase x
  have hsub : N.biUnion A ⊆ (sset G x).erase x := by
    intro z hz
    obtain ⟨v, _, h⟩ := mem_biUnion.mp hz
    exact mem_erase.mpr ⟨(mem_erase.mp h).1, aset_subset G x v (mem_erase.mp h).2⟩
  have dis : (N : Set (Fin n)).PairwiseDisjoint A := by
    intro v hv w hw hne
    refine Disjoint.mono ?_ ?_ (V005.nbr_erase_disjoint G hG
      ((G.mem_neighborFinset _ _).mp hv) ((G.mem_neighborFinset _ _).mp hw) hne)
    · exact erase_subset_erase _ (sdiff_subset)
    · exact erase_subset_erase _ (sdiff_subset)
  have hc := card_le_card hsub
  have hx : x ∈ sset G x := by simp [sset]
  rw [card_biUnion dis, card_erase_of_mem hx, card_sset] at hc
  have he : (∑ v ∈ N, #(aset G x v)) = (∑ v ∈ N, #(A v)) + G.degree x := by
    calc
      _ = ∑ v ∈ N, (#(A v) + 1) := by
        refine sum_congr rfl fun v hv => ?_
        have h : x ∈ aset G x v :=
          (mem_aset G).mpr ⟨((G.mem_neighborFinset _ _).mp hv).symm, by simp⟩
        exact (card_erase_add_one h).symm
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_neighborFinset_eq_degree]
  have hd : G.degree x < n := by simpa using G.degree_lt_card_verts x
  change (∑ v ∈ N, #(aset G x v)) ≤ _
  omega

theorem chord_row (X : Finset (Fin n)) (a : Fin n → ℕ) (q : ℕ) :
    2 * q * (∑ v ∈ X, a v) ≤
      (∑ v ∈ X, (a v * a v - a v)) + #X * (q * (q+1)) := by
  calc
    _ = ∑ v ∈ X, 2 * q * a v := Finset.mul_sum ..
    _ ≤ ∑ v ∈ X, (a v * a v - a v + q * (q+1)) :=
      sum_le_sum fun v _ => chord' (a v) q
    _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul]

/-- Apply the smaller chord to the neighbours of x only. -/
theorem split_cost (hG : NoTwoCommonNeighbours G) (x : Fin n) (p b : ℕ) (hb : b ≤ p) :
    2 * p * (∑ v ∈ univ.erase x, #(aset G x v)) ≤
      (n-G.degree x)*(n-G.degree x-1) +
      (n-G.degree x-1)*(p*(p+1)) + G.degree x*(b*(b+1)) + 2*(p-b)*(n-1) := by
  let P := univ.erase x
  let N := G.neighborFinset x
  let a := fun v => #(aset G x v)
  have incl : N ⊆ P := by
    intro v h
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp h).ne.symm, mem_univ _⟩
  have hn : #N = G.degree x := card_neighborFinset_eq_degree _ _
  have hp : #P = n-1 := by rw [show P = _ from rfl, card_erase_of_mem (mem_univ x),
    card_univ, Fintype.card_fin]
  have hc : #(P \ N) = n-G.degree x-1 := by
    rw [card_sdiff_of_subset incl, hp, hn]; omega
  have hpart : (∑ v ∈ P \ N, (a v * a v - a v)) +
      (∑ v ∈ N, (a v * a v - a v)) ≤ (n-G.degree x)*(n-G.degree x-1) := by
    rw [sum_sdiff incl, Nat.mul_sub_one]
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset x univ)
      (fun _ _ _ => Nat.zero_le _)).trans (sum_aset_le G hG x)
  have h1 := chord_row (P \ N) a p
  have h2 := chord_row N a b
  have h3 := Nat.mul_le_mul_left (2*(p-b)) (first_row G hG x)
  change 2*(p-b) * (∑ v ∈ N, a v) ≤ _ at h3
  have he : 2*p = 2*b + 2*(p-b) := by omega
  change 2*p * (∑ v ∈ P, a v) ≤ _
  rw [← sum_sdiff incl, mul_add, show 2*p * (∑ v ∈ N, a v) =
    2*b*(∑ v ∈ N, a v) + 2*(p-b)*(∑ v ∈ N, a v) by
      rw [← add_mul, ← he]]
  rw [hc] at h1
  rw [hn] at h2
  omega

theorem restricted (hG : NoTwoCommonNeighbours G) (x : Fin n) (p b : ℕ) (hb : b ≤ p) :
    4 * p * #G.edgeFinset ≤ cost n (G.degree x) p b := by
  have hp := parity_cost G hG x
  have hs := split_cost G hG x p b hb
  have h : 2 * #G.edgeFinset ≤ (∑ v ∈ univ.erase x, #(aset G x v)) +
      (G.degree x + (n-1) - G.degree x%2) := by omega
  have hf := Nat.mul_le_mul_left (2*p) h
  rw [mul_add, ← mul_assoc, show 2*p*2 = 4*p by omega] at hf
  exact hf.trans (Nat.add_le_add_right hs _)

/-- Uniformly bound the loss of the parity correction when the degree goes up. -/
theorem square_drop {a c p j : ℕ} (hj : 0 < j) (ha : a = c+j)
    (hlarge : 3*p ≤ a+1) :
    (c+1)*c + 2*p*(j+1) ≤ (a+1)*a := by
  have hgap : 2*p*(j+1) ≤ j*(a+c+1) := by
    by_cases h : j = 1
    · subst j
      omega
    · have h1 := Nat.mul_le_mul_left j (show 3*p ≤ a+c+1 by omega)
      have h2 := Nat.mul_le_mul_left p (show 2*(j+1) ≤ 3*j by omega)
      calc
        _ = p*(2*(j+1)) := by ring
        _ ≤ p*(3*j) := h2
        _ = j*(3*p) := by ring
        _ ≤ _ := h1
  calc
    _ ≤ (c+1)*c + j*(a+c+1) := by gcongr
    _ = _ := by rw [ha]; ring

theorem cost_le {n d D p b : ℕ} (hp : 0 < p) (hb : b ≤ p)
    (hbig : 3*p + d ≤ n) (hd : d ≤ D) (hD : D < n) :
    cost n D p b ≤ cost n d p b := by
  rcases hd.eq_or_lt with h | h
  · rw [h]
  let j := D-d
  let a := n-d-1
  let c := n-D-1
  have ha : a = c+j := by unfold a c j; omega
  have hs := square_drop (p := p) (show 0 < j by unfold j; omega) ha (by unfold a; omega)
  have he : D = d+j := by unfold j; omega
  have hc : c*(p*(p+1)) + D*(b*(b+1)) ≤ a*(p*(p+1)) + d*(b*(b+1)) := by
    rw [he, ha, add_mul, add_mul]
    have := Nat.mul_le_mul_left j (show b*(b+1) ≤ p*(p+1) by gcongr)
    omega
  have ht := Nat.mul_le_mul_left (2*p) (show D+(n-1)-D%2 ≤ j+1+(d+(n-1)-d%2) by omega)
  rw [mul_add] at ht
  unfold cost
  rw [show n-D = c+1 by unfold c; omega, show n-d = a+1 by unfold a; omega,
    Nat.add_sub_cancel, Nat.add_sub_cancel]
  omega

/-- If every degree is at most d, a full vertex must see at least t units of
    missing degree among its neighbours. Dropping below d pays at least t itself. -/
theorem row_short (hG : NoTwoCommonNeighbours G) (d : ℕ)
    (bound : ∀ v, G.degree v ≤ d) (x : Fin n) :
    need n d ≤ need n d * (d - G.degree x) +
      (∑ y ∈ G.neighborFinset x, (d - G.degree y)) := by
  by_cases h : G.degree x = d
  · have total : V005.sval G x + (∑ y ∈ G.neighborFinset x, (d - G.degree y)) = d*(d-1) := by
      unfold V005.sval
      rw [← sum_add_distrib]
      calc
        _ = ∑ _ ∈ G.neighborFinset x, (d-1) := by
          refine sum_congr rfl fun y hy => ?_
          have h1 := V005.degree_pos_of_adj G ((G.mem_neighborFinset _ _).mp hy).symm
          have h2 := bound y
          omega
        _ = _ := by rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree, h]
    have := V005.local_ineq G hG x
    rw [h] at this
    unfold need
    omega
  · have h1 := Nat.mul_le_mul_left (need n d) (show 1 ≤ d - G.degree x by have := bound x; omega)
    rw [mul_one] at h1
    exact h1.trans (Nat.le_add_right _ _)

/-- Double count the missing degrees. Each unit can be seen by at most d − 1 vertices. -/
theorem deficit_bound (hG : NoTwoCommonNeighbours G) (d : ℕ) (bound : ∀ v, G.degree v ≤ d) :
    n * need n d ≤ (need n d + (d-1)) * (n*d - 2 * #G.edgeFinset) := by
  let L := fun x => d - G.degree x
  have hd : (∑ v, L v) + 2 * #G.edgeFinset = n*d := by
    rw [← G.sum_degrees_eq_twice_card_edges, ← sum_add_distrib]
    calc
      _ = ∑ _ : Fin n, d := sum_congr rfl fun v _ => Nat.sub_add_cancel (bound v)
      _ = _ := by simp
  have total : ∑ v, L v = n*d - 2 * #G.edgeFinset := by omega
  have count : (∑ x, ∑ y ∈ G.neighborFinset x, L y) ≤ (d-1) * (∑ y, L y) := by
    rw [V005.sum_nbr G (fun _ y => L y), V005.sum_snd G L, mul_sum]
    refine sum_le_sum fun y _ => ?_
    by_cases h : G.degree y = d
    · simp [L, h]
    · exact Nat.mul_le_mul_right _ (by have := bound y; omega)
  calc
    _ = ∑ _ : Fin n, need n d := by simp
    _ ≤ ∑ x, (need n d * L x + (∑ y ∈ G.neighborFinset x, L y)) :=
        sum_le_sum fun x _ => row_short G hG d bound x
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← total, add_mul]
      exact Nat.add_le_add_left count _

theorem small_degree (hG : NoTwoCommonNeighbours G) (d : ℕ) (bound : ∀ v, G.degree v ≤ d) :
    #G.edgeFinset ≤ low n d := by
  have base : 2 * #G.edgeFinset ≤ n*d := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    exact (sum_le_sum (s := univ) (fun v _ => bound v)).trans (by simp)
  have he := deficit_bound G hG d bound
  let a := need n d + (d-1)
  have hs : (n * need n d + a - 1) / a ≤ n*d - 2 * #G.edgeFinset := by
    by_cases hz : a = 0
    · rw [hz]; simp
    · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul, mul_comm _ a]
      change _ ≤ a * _ at he
      omega
  unfold low
  change _ ≤ (n*d - (n*need n d + a - 1) / a) / 2
  omega

/-- If the regular degree fills all slots at distance two, every off-diagonal
    entry of the square of the adjacency matrix is one. -/
theorem full_rows (hG : NoTwoCommonNeighbours G) {d : ℕ} (reg : ∀ v, G.degree v = d)
    (size : n = d*(d-1)+1) {x z : Fin n} (hne : x ≠ z) :
    ∃! y, G.Adj x y ∧ G.Adj y z := by
  let S := (G.neighborFinset x).biUnion fun y => (G.neighborFinset y).erase x
  have eq : #S = n - 1 := by
    unfold S
    rw [card_biUnion (fun y hy y' hy' h => V005.nbr_erase_disjoint G hG
      ((G.mem_neighborFinset _ _).mp hy) ((G.mem_neighborFinset _ _).mp hy') h)]
    calc
      _ = ∑ _ ∈ G.neighborFinset x, (d-1) := by
        refine sum_congr rfl fun y hy => ?_
        have hxy := (G.mem_neighborFinset _ _).mp hy
        rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hxy.symm),
          card_neighborFinset_eq_degree, reg y]
      _ = _ := by rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree, reg x]; omega
  have sub : S ⊆ univ.erase x := by
    intro w h
    obtain ⟨_, _, ha⟩ := mem_biUnion.mp h
    exact mem_erase.mpr ⟨(mem_erase.mp ha).1, mem_univ _⟩
  have he : S = univ.erase x := eq_of_subset_of_card_le sub (by simp [eq])
  have hz : z ∈ S := he.symm ▸ (mem_erase.mpr ⟨hne.symm, mem_univ _⟩)
  obtain ⟨y, hy, hyz⟩ := mem_biUnion.mp hz
  have hxy := (G.mem_neighborFinset _ _).mp hy
  have hyz' := (G.mem_neighborFinset _ _).mp (mem_erase.mp hyz).2
  exact ⟨y, ⟨hxy, hyz'⟩, fun w hw => by
    by_contra hne'
    exact hG x z w y hne hne' hw.1 hw.2.symm hxy hyz'.symm⟩

theorem row_sum {p : ℕ} [Fact p.Prime] (x : Fin n) :
    (∑ y, G.adjMatrix (ZMod p) x y) = (G.degree x : ZMod p) := by
  simp only [adjMatrix_apply, sum_boole, ← card_neighborFinset_eq_degree]
  congr 2
  ext
  simp

/-- A prime dividing d−1 makes the square of the adjacency matrix all ones.
    Every higher power is then all ones too. The trace of its p-th power is
    both one by counting and zero by the finite-field trace identity. -/
theorem nonregular (hG : NoTwoCommonNeighbours G) {d : ℕ} (hd : 3 ≤ d)
    (size : n = d*(d-1)+1) (reg : ∀ v, G.degree v = d) : False := by
  obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd (show d-1 ≠ 1 by omega)
  letI : Fact p.Prime := ⟨hp⟩
  let A := G.adjMatrix (ZMod p)
  have he : ((d-1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  have hd' : (d : ZMod p) = 1 := by
    have := congrArg (Nat.cast : ℕ → ZMod p) (show (d-1)+1 = d by omega)
    rw [Nat.cast_add, he, Nat.cast_one, zero_add] at this
    exact this.symm
  have hn : (n : ZMod p) = 1 := by rw [size, Nat.cast_add, Nat.cast_mul, he]; simp
  have sq : ∀ x z, (A^2) x z = 1 := by
    intro x z
    rw [sq, Matrix.mul_apply]
    by_cases h : x = z
    · subst z
      calc
        _ = ∑ y, A x y := by
          refine sum_congr rfl fun y _ => ?_
          by_cases hxy : G.Adj x y
          · simp [A, adjMatrix_apply, hxy, hxy.symm]
          · simp [A, adjMatrix_apply, hxy]
        _ = 1 := by rw [show A = _ from rfl, row_sum, reg, hd']
    · obtain ⟨y, ⟨hxy, hyz⟩, uniq⟩ := full_rows G hG reg size h
      rw [sum_eq_single y]
      · simp [A, adjMatrix_apply, hxy, hyz]
      · intro w _ hw
        by_cases hxw : G.Adj x w
        · have hnw : ¬ G.Adj w z := fun hwz => hw (uniq w ⟨hxw, hwz⟩)
          simp [A, adjMatrix_apply, hnw]
        · simp [A, adjMatrix_apply, hxw]
      · simp
  have powers : ∀ k, 2 ≤ k → ∀ x z, (A^k) x z = 1 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact sq
    | succ k _ ih =>
      intro x z
      rw [pow_succ', Matrix.mul_apply]
      simp only [ih, mul_one]
      exact (row_sum G x).trans ((congrArg Nat.cast (reg x)).trans hd')
  have left : (A^p).trace = 1 := by
    simp [Matrix.trace, Matrix.diag_apply, powers p hp.two_le, hn]
  have right : A.trace = 0 := by simp [Matrix.trace, Matrix.diag_apply, A, adjMatrix_apply]
  rw [ZMod.trace_pow_card, right, zero_pow hp.ne_zero] at left
  exact zero_ne_one left

open V003 V005

/-- Keep the actual number of neighbours on edges outside triangles in V005. -/
theorem local_sharp (hG : SqueezeBench.ExC4.NoTwoCommonNeighbours G) (x : Fin n) :
    sval G x + #(lone G x) ≤ n - 1 := by
  set B := (G.neighborFinset x).biUnion (fun y => (G.neighborFinset y).erase x) with hB
  have hcardB : #B = sval G x := by
    rw [hB, Finset.card_biUnion (fun y hy y' hy' hne =>
      nbr_erase_disjoint G hG (by simpa using hy) (by simpa using hy') hne)]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [mem_neighborFinset] at hy
    rw [Finset.card_erase_of_mem (by simpa using hy.symm), card_neighborFinset_eq_degree]
  have hdisj : Disjoint B (lone G x) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    rw [hB, Finset.mem_biUnion] at hz
    obtain ⟨y, hy, hzy⟩ := hz
    rw [mem_neighborFinset] at hy
    rw [Finset.mem_erase, mem_neighborFinset] at hzy
    rw [lone, Finset.mem_sdiff, mem_neighborFinset] at hz'
    apply hz'.2
    rw [SqueezeBench.ExC4.Upper.V003.mem_mset]
    exact ⟨y, hz'.1, hy, hzy.2.symm⟩
  have hsub : B ∪ lone G x ⊆ univ.erase x := by
    intro z hz
    rw [Finset.mem_union] at hz
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    rcases hz with hz | hz
    · rw [hB, Finset.mem_biUnion] at hz
      obtain ⟨y, -, hzy⟩ := hz
      exact (Finset.mem_erase.mp hzy).1
    · rw [lone, Finset.mem_sdiff, mem_neighborFinset] at hz
      exact (G.ne_of_adj hz.1).symm
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ, Fintype.card_fin, hcardB] at h1
  exact h1

/-- Deleting any one vertex. The edge count adapts Lower V006. -/
theorem deletion {r : ℕ} (H : SimpleGraph (Fin (r + 1))) [DecidableRel H.Adj]
    (hH : NoTwoCommonNeighbours H) (hr : 1 ≤ r) (w : Fin (r + 1)) :
    #H.edgeFinset ≤ f r + H.degree w := by
  let e : Fin r ↪ Fin (r + 1) := Fin.succAboveEmb w
  let K : SimpleGraph (Fin r) := H.comap e
  have hfree : NoTwoCommonNeighbours K := by
    intro x y u z hxy huz hxu hyu hxz hyz
    rw [comap_adj] at hxu hyu hxz hyz
    exact hH _ _ _ _ (fun h => hxy (e.injective h)) (fun h => huz (e.injective h)) hxu hyu hxz hyz
  have hcount : #H.edgeFinset ≤ #K.edgeFinset + H.degree w := by
    have hsub : H.edgeFinset ⊆ K.edgeFinset.image (Sym2.map e) ∪ H.incidenceFinset w := by
      intro s hs
      rw [mem_union, mem_image, mem_incidenceFinset]
      revert hs
      refine Sym2.ind (fun x y hs => ?_) s
      rw [mem_edgeFinset, mem_edgeSet] at hs
      by_cases hxw : x = w
      · right; subst hxw; exact ⟨hs, Sym2.mem_mk_left _ _⟩
      by_cases hyw : y = w
      · right; subst hyw; exact ⟨hs, Sym2.mem_mk_right _ _⟩
      left
      obtain ⟨x', hx'⟩ := Fin.exists_succAbove_eq hxw
      obtain ⟨y', hy'⟩ := Fin.exists_succAbove_eq hyw
      refine ⟨s(x', y'), ?_, by simp [e, hx', hy']⟩
      rw [mem_edgeFinset, mem_edgeSet, comap_adj]
      simpa [e, hx', hy'] using hs
    calc #H.edgeFinset ≤ #(K.edgeFinset.image (Sym2.map e) ∪ H.incidenceFinset w) :=
          card_le_card hsub
      _ ≤ #(K.edgeFinset.image (Sym2.map e)) + #(H.incidenceFinset w) := card_union_le _ _
      _ ≤ #K.edgeFinset + H.degree w := by
          rw [card_incidenceFinset_eq_degree]; exact Nat.add_le_add_right card_image_le _
  have h3 := le_f_of_noTwoCommonNeighbours (G := K) hr hfree
  exact hcount.trans (Nat.add_le_add_right h3 _)

theorem num_paired (hG : NoTwoCommonNeighbours G) (x : Fin n) :
    #(mset G x) + #(lone G x) = G.degree x ∧ 2 ∣ #(mset G x) := by
  constructor
  · rw [add_comm, lone, card_sdiff_add_card_eq_card (mset_subset G x),
      card_neighborFinset_eq_degree]
  · rw [card_mset_eq G hG]
    exact card_zset_even G x

theorem min_row {a : ℕ} (low : ∀ v, a ≤ G.degree v) (x : Fin n) :
    G.degree x * (a-1) ≤ sval G x := by
  calc
    _ = ∑ _ ∈ G.neighborFinset x, (a-1) := by
      rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
    _ ≤ _ := sum_le_sum fun v _ => Nat.sub_le_sub_right (low v) 1

theorem min_count {a : ℕ} (low : ∀ v, a ≤ G.degree v) :
    n*a ≤ 2 * #G.edgeFinset := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  simpa using sum_le_sum (s := univ) (fun v _ => low v)

theorem max_count {a : ℕ} (high : ∀ v, G.degree v ≤ a) :
    2 * #G.edgeFinset ≤ n*a := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  simpa using sum_le_sum (s := univ) (fun v _ => high v)

/-- Over the field of three elements, the trace of the cube vanishes.
    The local contribution counts the neighbours paired off by triangles. -/
theorem triangle_trace (hG : NoTwoCommonNeighbours G) :
    3 ∣ ∑ v, #(mset G v) := by
  let A := G.adjMatrix (ZMod 3)
  have diag : ∀ v, (A^3) v v = (#(mset G v) : ZMod 3) := by
    intro v
    rw [card_mset_eq G hG, zset, show A^3 = A^2*A from pow_succ A 2, sq,
      Matrix.mul_apply, show (#((G.neighborFinset v ×ˢ G.neighborFinset v).filter
        fun p => G.Adj p.1 p.2) : ZMod 3) =
        ∑ p ∈ G.neighborFinset v ×ˢ G.neighborFinset v,
          if G.Adj p.1 p.2 then (1 : ZMod 3) else 0 by rw [sum_boole],
      sum_product]
    simp only [Matrix.mul_apply, Finset.sum_mul, neighborFinset_eq_filter, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : G.Adj v y
    · simp only [if_pos h]
      refine sum_congr rfl fun z _ => ?_
      have flip : G.Adj z y ↔ G.Adj y z := ⟨fun h => h.symm, fun h => h.symm⟩
      by_cases k : G.Adj v z <;> by_cases e : G.Adj y z <;>
        simp [A, adjMatrix_apply, h.symm, k, e, flip]
    · have h' : ¬ G.Adj y v := fun e => h e.symm
      simp [A, adjMatrix_apply, h, h']
  have zero : A.trace = 0 := by simp [A, Matrix.trace, Matrix.diag_apply, adjMatrix_apply]
  have sum : (A^3).trace = ((∑ v, #(mset G v) : ℕ) : ZMod 3) := by
    simp [Matrix.trace, Matrix.diag_apply, diag]
  rw [← ZMod.natCast_eq_zero_iff, ← sum, ZMod.trace_pow_card, zero, zero_pow (by decide : 3 ≠ 0)]

/-- At just one more vertex than the two-step count, parity fixes the
    triangle contribution at every vertex of a regular graph. -/
theorem one_spare (hG : NoTwoCommonNeighbours G) {d : ℕ}
    (size : n = d*(d-1)+2) (reg : ∀ v, G.degree v = d) : 3 ∣ n * (d - d%2) := by
  have eq : ∑ v, #(mset G v) = ∑ _ : Fin n, (d - d%2) := by
    refine sum_congr rfl fun v _ => ?_
    have m := min_row G (fun w => (reg w).ge) v
    have p := num_paired G hG v
    have s := local_sharp G hG v
    rw [reg] at m p
    omega
  have h := triangle_trace G hG
  simpa [eq] using h

theorem degree_case (hG : NoTwoCommonNeighbours G) (d : ℕ) (bound : ∀ v, G.degree v ≤ d) :
    #G.edgeFinset ≤ capped n d := by
  have sm := small_degree G hG d bound
  unfold capped
  split
  · rename_i h
    apply le_min sm
    have ne : 2 * #G.edgeFinset ≠ n*d := by
      intro he
      have total : ∑ v, G.degree v = ∑ _ : Fin n, d := by
        rw [G.sum_degrees_eq_twice_card_edges, he]; simp
      have reg : ∀ x, G.degree x = d :=
        fun x => (sum_eq_sum_iff_of_le (fun v _ => bound v)).mp total x (mem_univ _)
      rcases h with h | h
      · exact nonregular G hG h.1 h.2 reg
      · exact h.2 (one_spare G hG h.1 reg)
    have le : 2 * #G.edgeFinset ≤ n*d := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      exact (sum_le_sum (s := univ) (fun v _ => bound v)).trans (by simp)
    omega
  · exact sm

/-- Count a vertex's neighbours in a specified set. -/
def into (S : Finset (Fin n)) (v : Fin n) := #(G.neighborFinset v ∩ S)

theorem induced (hG : NoTwoCommonNeighbours G) (S : Finset (Fin n)) {s : ℕ} (size : #S = s) :
    ∃ (H : SimpleGraph (Fin s)) (_ : DecidableRel H.Adj), NoTwoCommonNeighbours H ∧
      (∀ i, ∃ v ∈ S, H.degree i = into G S v) ∧
      ∑ v ∈ S, into G S v = 2 * #H.edgeFinset := by
  let e := (Finset.equivFinOfCardEq size).symm
  let u := fun i => (e i).val
  have inj : Function.Injective u := fun _ _ he => e.injective (Subtype.ext he)
  let H := G.comap u
  have free : NoTwoCommonNeighbours H := fun _ _ _ _ ne ne' a b c d =>
    hG _ _ _ _ (fun h => ne (inj h)) (fun h => ne' (inj h)) a b c d
  have im : (univ.image u) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact (e i).property
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      exact mem_image.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩
  have deg : ∀ i, H.degree i = into G S (u i) := by
    intro i
    have eq : ((H.neighborFinset i).image u) = G.neighborFinset (u i) ∩ S := by
      ext x
      simp only [mem_inter, mem_image, mem_neighborFinset]
      constructor
      · rintro ⟨j, h, rfl⟩
        exact ⟨h, (e j).property⟩
      · rintro ⟨h1,h2⟩
        rw [← im] at h2
        obtain ⟨j, _, rfl⟩ := mem_image.mp h2
        exact ⟨j, h1, rfl⟩
    rw [into, ← eq, card_image_of_injective _ inj, card_neighborFinset_eq_degree]
  refine ⟨H, inferInstance, free, fun i => ⟨u i, (e i).property, deg i⟩, ?_⟩
  calc
    _ = ∑ v ∈ univ.image u, into G S v := by rw [im]
    _ = ∑ i, H.degree i := by
      rw [sum_image inj.injOn]
      exact sum_congr rfl fun i _ => (deg i).symm
    _ = _ := H.sum_degrees_eq_twice_card_edges

/-- The non-neighbours of x other than x itself. -/
def rest (x : Fin n) := (sset G x).erase x

theorem rest_size (x : Fin n) : #(rest G x) = n - G.degree x - 1 := by
  rw [rest, card_erase_of_mem (by simp [sset]), card_sset]

theorem rest_row (hG : NoTwoCommonNeighbours G) {x v : Fin n} (hv : v ∈ rest G x) :
    G.degree v ≤ into G (rest G x) v + 1 := by
  obtain ⟨ne, hs⟩ := mem_erase.mp hv
  have hnv : ¬ G.Adj x v := by simpa [sset] using hs
  have he : G.neighborFinset v ∩ rest G x = aset G x v := by
    ext y
    simp only [mem_inter, mem_neighborFinset, rest, mem_erase, sset, mem_sdiff, mem_univ,
      true_and, mem_aset]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1, fun e => hnv (e ▸ h.1.symm), h.2⟩⟩
  rw [into, he]
  exact degree_le_aset G hG ne

theorem rest_count (hG : NoTwoCommonNeighbours G) (x : Fin n) {s : ℕ}
    (size : n - G.degree x - 1 = s) (hs : 1 ≤ s) :
    2 * #G.edgeFinset ≤ 2 * G.degree x + sval G x + 2*f s + s := by
  let N := G.neighborFinset x
  let S := rest G x
  have size' : #S = s := (rest_size G x).trans size
  obtain ⟨H, _, hH, _, he⟩ := induced G hG S size'
  have ee := le_f_of_noTwoCommonNeighbours (G := H) hs hH
  have left : ∑ v ∈ S, G.degree v ≤ 2*f s + s := by
    have c := sum_le_sum (s := S) (fun _ hv => rest_row G hG hv)
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, he, size'] at c
    omega
  have right : ∑ v ∈ N, G.degree v = sval G x + G.degree x := by
    calc
      _ = ∑ v ∈ N, (G.degree v - 1 + 1) := by
        refine sum_congr rfl fun v hv => ?_
        have := degree_pos_of_adj G ((G.mem_neighborFinset _ _).mp hv).symm
        omega
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_neighborFinset_eq_degree]; rfl
  have sub : N ⊆ univ.erase x := fun v h => mem_erase.mpr
    ⟨((G.mem_neighborFinset _ _).mp h).ne.symm, mem_univ _⟩
  have eq : S = (univ.erase x) \ N := by ext; simp [S, rest, sset, N, and_comm]
  have a := sum_sdiff sub (f := fun v => G.degree v)
  rw [← eq, right] at a
  have b := add_sum_erase univ (fun v => G.degree v) (mem_univ x)
  rw [G.sum_degrees_eq_twice_card_edges] at b
  omega

theorem into_sum (S : Finset (Fin n)) :
    ∑ v, into G S v = ∑ v ∈ S, G.degree v := by
  calc
    _ = ∑ v, ∑ w ∈ S, (if G.Adj v w then 1 else 0 : ℕ) := by
      refine sum_congr rfl fun v _ => ?_
      rw [sum_boole]
      unfold into
      congr 1
      ext w
      simp [and_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_boole, ← card_neighborFinset_eq_degree]
      norm_cast
      congr 1
      ext v
      simp [G.adj_comm]

/-- Every two vertices of S have at most one common neighbour in the entire graph. -/
theorem cherry (hG : NoTwoCommonNeighbours G) (S : Finset (Fin n)) :
    ∑ v, (into G S v * into G S v - into G S v) ≤ #S * #S - #S := by
  let B := fun v => (G.neighborFinset v ∩ S).offDiag
  have sub : univ.biUnion B ⊆ S.offDiag := by
    intro p hp
    obtain ⟨v, _, h⟩ := mem_biUnion.mp hp
    obtain ⟨i,j,k⟩ := mem_offDiag.mp h
    exact mem_offDiag.mpr ⟨(mem_inter.mp i).2, (mem_inter.mp j).2, k⟩
  have dis : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint B := by
    intro v _ w _ ne
    apply Finset.disjoint_left.mpr
    intro p a b
    simp only [B, mem_offDiag, mem_inter, mem_neighborFinset] at a b
    exact hG v w p.1 p.2 ne a.2.2 a.1.1 b.1.1 a.2.1.1 b.2.1.1
  have c := card_le_card sub
  rw [card_biUnion dis] at c
  simpa only [B, offDiag_card, into] using c

def peaks (k : ℕ) := univ.filter fun v => G.degree v = k + 1

theorem peak_mem {v : Fin n} {k : ℕ} : v ∈ peaks G k ↔ G.degree v = k+1 := by
  simp [peaks]

theorem peak_low {k : ℕ} (lo : ∀ v, k ≤ G.degree v) (up : ∀ v, G.degree v ≤ k+1)
    {v : Fin n} (hv : v ∈ (peaks G k)ᶜ) : G.degree v = k := by
  rw [mem_compl, peak_mem] at hv
  have := lo v
  have := up v
  omega

theorem peak_count {k : ℕ} (lo : ∀ v, k ≤ G.degree v) (up : ∀ v, G.degree v ≤ k+1) :
    2 * #G.edgeFinset = n*k + #(peaks G k) := by
  calc
    _ = ∑ v, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
    _ = ∑ v, (k + (if v ∈ peaks G k then 1 else 0)) := by
      refine sum_congr rfl fun v _ => ?_
      by_cases h : v ∈ peaks G k
      · rw [if_pos h, (peak_mem G).mp h]
      · rw [if_neg h, add_zero, peak_low G lo up (mem_compl.mpr h)]
    _ = _ := by rw [sum_add_distrib, sum_boole]; simp

theorem peak_row {k : ℕ} (hk : 0 < k) (lo : ∀ v, k ≤ G.degree v) (up : ∀ v, G.degree v ≤ k+1)
    (x : Fin n) : sval G x = G.degree x * (k-1) + into G (peaks G k) x := by
  calc
    _ = ∑ v ∈ G.neighborFinset x, (k-1 + (if v ∈ peaks G k then 1 else 0)) := by
      refine sum_congr rfl fun v _ => ?_
      by_cases h : v ∈ peaks G k
      · rw [if_pos h, (peak_mem G).mp h]; omega
      · rw [if_neg h, add_zero, peak_low G lo up (mem_compl.mpr h)]
    _ = _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, card_neighborFinset_eq_degree, sum_boole]
      simp [into, Finset.filter_mem_eq_inter]

theorem peak_touch {k : ℕ} :
    (∑ v ∈ (peaks G k)ᶜ, into G (peaks G k) v) + (∑ v ∈ peaks G k, into G (peaks G k) v)
      = #(peaks G k) * (k+1) := by
  rw [sum_compl_add_sum, into_sum]
  exact (sum_congr rfl (fun _ hv => (peak_mem G).mp hv)).trans (by rw [sum_const, smul_eq_mul])

/-- Two chords for the common-neighbour count inside the high-degree set. -/
theorem peak_cherry (hG : NoTwoCommonNeighbours G) {k : ℕ} (p b : ℕ) :
    2*p * (∑ v ∈ (peaks G k)ᶜ, into G (peaks G k) v) +
      2*b * (∑ v ∈ peaks G k, into G (peaks G k) v) ≤
    #(peaks G k) * #(peaks G k) - #(peaks G k) +
      (n - #(peaks G k)) * (p*(p+1)) + #(peaks G k) * (b*(b+1)) := by
  let S := peaks G k
  let a := into G S
  have c := cherry G hG S
  have h := sum_compl_add_sum S (fun v => (a v * a v - a v))
  have first := chord_row Sᶜ a p
  have snd := chord_row S a b
  rw [card_compl, Fintype.card_fin] at first
  apply (Nat.add_le_add first snd).trans
  rw [add_add_add_comm, h]
  rw [add_assoc (_ - _)]
  exact Nat.add_le_add_right c _

/-- If the maximum degree is d, each non-full vertex has one compulsory
    missing unit. Only the excess units can help multiple times in one row. -/
def excess (d : ℕ) (x : Fin n) : ℕ := d - 1 - G.degree x

theorem excess_split {d : ℕ} (hd : 3 ≤ d) (up : ∀ x, G.degree x ≤ d) (x : Fin n) :
    (d - G.degree x) + (if x ∈ peaks G (d-1) then 1 else 0) = excess G d x + 1 := by
  have := up x
  simp only [peak_mem, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  unfold excess
  split <;> omega

theorem excess_count {d : ℕ} (hd : 3 ≤ d) (up : ∀ x, G.degree x ≤ d) :
    #(peaks G (d-1)) + (n*d - 2* #G.edgeFinset) = n + ∑ x, excess G d x := by
  have c := sum_congr (s₁ := univ) rfl (fun x _ => excess_split G hd up x)
  rw [sum_add_distrib, sum_boole, sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_univ,
    Fintype.card_fin] at c
  simp only [filter_mem_eq_inter, univ_inter, Nat.cast_id] at c
  have total : (∑ v, (d - G.degree v)) + 2 * #G.edgeFinset = n*d := by
    rw [← G.sum_degrees_eq_twice_card_edges, ← sum_add_distrib]
    calc
      _ = ∑ _ : Fin n, d := sum_congr rfl fun v _ => Nat.sub_add_cancel (up v)
      _ = _ := by simp
  omega

theorem excess_contact (hG : NoTwoCommonNeighbours G) {d : ℕ}
    (hd : 3 ≤ d) (up : ∀ x, G.degree x ≤ d) :
    let S := peaks G (d-1)
    (∑ v ∈ S, into G S v) + #S * need n d ≤
      #S * d + (d-2) * (∑ v, excess G d v) := by
  let S := peaks G (d-1)
  let E := fun x => ∑ y ∈ G.neighborFinset x, excess G d y
  have row : ∀ x ∈ S, into G S x + need n d ≤ d + E x := by
    intro x hx
    have e := (peak_mem G).mp hx
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at e
    have r := row_short G hG d up x
    rw [e, Nat.sub_self, mul_zero, zero_add] at r
    have c := sum_congr (s₁ := G.neighborFinset x) rfl (fun y _ => excess_split G hd up y)
    rw [sum_add_distrib, sum_boole, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
      card_neighborFinset_eq_degree, e] at c
    simp only [filter_mem_eq_inter, Nat.cast_id] at c
    unfold E into S
    omega
  have total : (∑ x ∈ S, E x) ≤ (d-2) * (∑ x, excess G d x) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => Nat.zero_le _)) ?_
    unfold E
    rw [sum_nbr G (fun _ y => excess G d y), sum_snd G (excess G d), mul_sum]
    refine sum_le_sum fun y _ => ?_
    by_cases h : d-1 ≤ G.degree y
    · simp [excess, Nat.sub_eq_zero_of_le h]
    · exact Nat.mul_le_mul_right _ (by omega)
  have c := sum_le_sum row
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at c
  exact c.trans (Nat.add_le_add_left total _)

theorem high_window (hG : NoTwoCommonNeighbours G) {d : ℕ}
    (hd : 3 ≤ d) (up : ∀ x, G.degree x ≤ d) :
    (need n d + 2) * #(peaks G (d-1)) ≤ (d-3) * (n*d - 2* #G.edgeFinset) + 2*n := by
  let S := peaks G (d-1)
  let j := #S
  let H := n*d - 2* #G.edgeFinset
  let z := ∑ x, excess G d x
  let a := ∑ v ∈ S, into G S v
  let b := ∑ v ∈ Sᶜ, into G S v
  have t : b + a = j*d := by
    have h := peak_touch G (k := d-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h
    exact h
  have e : j + H = n + z := excess_count G hd up
  have c : a + j*need n d ≤ j*d + (d-2)*z := excess_contact G hG hd up
  have le : b + j*d ≤ 2* #G.edgeFinset := by
    have sub : b ≤ ∑ v ∈ Sᶜ, G.degree v := by
      refine sum_le_sum fun v _ => ?_
      rw [← card_neighborFinset_eq_degree]
      exact card_le_card inter_subset_left
    have add := sum_compl_add_sum S (fun v => G.degree v)
    rw [G.sum_degrees_eq_twice_card_edges] at add
    have total : ∑ v ∈ S, G.degree v = j*d := by
      calc
        _ = ∑ _ ∈ S, d := by
          refine sum_congr rfl fun v hv => ?_
          have h := (peak_mem G).mp hv
          omega
        _ = _ := by rw [sum_const, smul_eq_mul]
    omega
  have balance := congrArg (fun r => r*d) e
  rw [add_mul, add_mul] at balance
  have ed : (d-2)*z + 2*z = z*d := by rw [← add_mul, Nat.sub_add_cancel (by omega), mul_comm]
  have eh : (d-3)*H + 3*H = H*d := by rw [← add_mul, Nat.sub_add_cancel hd, mul_comm]
  have tt : H + 2* #G.edgeFinset = n*d := Nat.sub_add_cancel (max_count G up)
  change (need n d+2)*j ≤ (d-3)*H + 2*n
  rw [add_mul, mul_comm (need n d)]
  omega

theorem chord_obstruction (hG : NoTwoCommonNeighbours G) {d : ℕ}
    (hd : 3 ≤ d) (up : ∀ x, G.degree x ≤ d) {l : ℕ}
    (hL : l + (n*d - 2* #G.edgeFinset) ≤ n) (p b : ℕ) (hb : b ≤ p) :
    let j := #(peaks G (d-1))
    lhs n d p b * j + 2*(p-b)*(d-2)*l ≤ j*j + rhs d p b*j + n*(p*(p+1)) := by
  let S := peaks G (d-1)
  let j := #S
  let a := ∑ v ∈ S, into G S v
  let B := ∑ v ∈ Sᶜ, into G S v
  let z := ∑ v, excess G d v
  have t : B + a = j*d := by
    have h := peak_touch G (k := d-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h
    exact h
  have e : j + (n*d - 2* #G.edgeFinset) = n + z := excess_count G hd up
  have c : a + j*need n d ≤ j*d + (d-2)*z := excess_contact G hG hd up
  have jn : j ≤ n := by simpa [j] using card_le_univ S
  have lim : a + j*need n d + (d-2)*l ≤ j*d + (d-2)*j := by
    have q := Nat.mul_le_mul_left (d-2) (show z+l ≤ j by omega)
    rw [mul_add] at q
    omega
  have ch : 2*p*B + 2*b*a ≤ j*j-j + (n-j)*(p*(p+1)) + j*(b*(b+1)) :=
    peak_cherry G hG p b
  have jj : j ≤ j*j := Nat.le_mul_self _
  have line : 2*p*(j*d) + j + j*(p*(p+1)) + 2*(p-b)*(j*need n d+(d-2)*l)
      ≤ j*j + n*(p*(p+1)) + j*(b*(b+1)) + 2*(p-b)*(j*d+(d-2)*j) := by
    have h := Nat.mul_le_mul_left (2*(p-b)) lim
    rw [add_assoc a, mul_add (2*(p-b)) a] at h
    have q : 2*p*a = 2*b*a + 2*(p-b)*a := by rw [← add_mul, show 2*b+2*(p-b) = 2*p by omega]
    have w := congrArg (fun r => r*(p*(p+1))) (Nat.sub_add_cancel jn)
    rw [add_mul] at w
    rw [show 2*p*(j*d) = 2*p*B+2*p*a by rw [← mul_add, t]]
    omega
  change lhs n d p b*j + 2*(p-b)*(d-2)*l ≤ j*j + rhs d p b*j + n*(p*(p+1))
  unfold lhs rhs
  exact le_trans (le_of_eq (by ring : _ = 2*p*(j*d) + j + j*(p*(p+1)) +
    2*(p-b)*(j*need n d+(d-2)*l))) (line.trans (le_of_eq (by ring)))

theorem rectangle {a b x y : ℕ} (hab : a ≤ b) (hxy : x ≤ y) :
    a*y + b*x ≤ a*x + b*y := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hxy
  have := Nat.mul_le_mul_right r hab
  rw [mul_add, mul_add]
  omega

theorem between {a b c e i j x : ℕ} (hi : i ≤ x) (hj : x ≤ j)
    (lo : i*i + b*i + c < a*i + e) (up : j*j + b*j + c < a*j + e) :
    x*x + b*x + c < a*x + e := by
  have sec := rectangle hi hj
  rw [mul_comm x j] at sec
  by_cases hs : a ≤ b+i+j
  · have aux := rectangle hs hj
    simp only [add_mul] at aux
    omega
  · have aux := rectangle (le_of_not_ge hs) hi
    simp only [add_mul] at aux
    rw [mul_comm j i] at aux
    omega

theorem segment_false (n d l i j x : ℕ) (hi : i ≤ x) (hj : x ≤ j)
    (ob : ∀ p b, b ≤ p →
      lhs n d p b*x + 2*(p-b)*(d-2)*l ≤ x*x + rhs d p b*x + n*(p*(p+1))) :
    segment n d l i j = false := by
  let a := d*j + (d-2)*(j-l) - need n d*j
  let b := a / j
  let p := max b ((d*j-a)/(n-j))
  change (fails n d l p b i && fails n d l p b j) = false
  by_contra h
  have h' := Bool.eq_true_of_not_eq_false h
  simp only [Bool.and_eq_true, fails, decide_eq_true_eq] at h'
  exact (not_lt.mpr (ob p b (le_max_left _ _))) (between hi hj h'.1 h'.2)

theorem discard_false (n d l x : ℕ)
    (ob : ∀ p b, b ≤ p →
      lhs n d p b*x + 2*(p-b)*(d-2)*l ≤ x*x + rhs d p b*x + n*(p*(p+1))) :
    ∀ k i j, i ≤ x → x ≤ j → discard n d l k i j = false := by
  intro k
  induction k with
  | zero => exact fun i j hi hj => segment_false n d l i j x hi hj ob
  | succ k ih =>
    intro i j hi hj
    rw [discard, segment_false n d l i j x hi hj ob, if_neg (by decide)]
    split
    · by_cases s : x ≤ (i+j)/2
      · simp [ih i _ hi s]
      · simp [ih _ j (by omega : (i+j)/2+1 ≤ x) hj]
    · rfl

theorem accept_upper (hG : NoTwoCommonNeighbours G) {d : ℕ} (hd : 3 ≤ d)
    (up : ∀ x, G.degree x ≤ d) (m : ℕ) (hm : reject n d m = true) :
    #G.edgeFinset ≤ m := by
  by_contra! h
  let H := n*d-2*(m+1)
  let L := n-H
  let U := min n (((d-3)*H+2*n)/(need n d+2))
  let j := #(peaks G (d-1))
  have small : n*d-2* #G.edgeFinset ≤ H := by unfold H; omega
  have large : n ≤ j + (n*d-2* #G.edgeFinset) := by
    have e := excess_count G hd up
    unfold j
    omega
  have start : L ≤ j := by unfold L; omega
  have finish : j ≤ U := by
    refine le_min (by simpa [j] using card_le_univ (peaks G (d-1))) ?_
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    exact (high_window G hG hd up).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ small) _)
  change (decide (H ≤ n) && (decide (U < L) || discard n d L 6 L U)) = true at hm
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hm
  have le : L + (n*d-2* #G.edgeFinset) ≤ n := by unfold L; omega
  have hno := discard_false n d L j
    (fun p b hb => chord_obstruction G hG hd up le p b hb) 6 L U start finish
  rw [hno] at hm
  simp at hm
  omega

theorem descend_upper (hG : NoTwoCommonNeighbours G) {d : ℕ} (hd : 3 ≤ d)
    (up : ∀ x, G.degree x ≤ d) :
    ∀ k lo hi, #G.edgeFinset ≤ hi → #G.edgeFinset ≤ descend n d k lo hi := by
  intro k
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    intro lo hi h
    rw [descend]
    split
    · simp only
      split
      · rename_i hm
        exact ih _ _ (accept_upper G hG hd up _ hm)
      · exact ih _ _ h
    · exact h

theorem refine_upper (hG : NoTwoCommonNeighbours G) (d : ℕ) (bound : ∀ v, G.degree v ≤ d) :
    #G.edgeFinset ≤ refineCap n d := by
  have sm := degree_case G hG d bound
  unfold refineCap
  dsimp only
  split
  · rename_i h
    exact descend_upper G hG h.1 bound _ _ _ sm
  · exact sm

theorem cut_valid (n d p u : ℕ) (h : f n ≤ u) : f n ≤ cut n d p u := by
  unfold cut
  split
  · rename_i hcut
    obtain ⟨hp, ht⟩ := hcut
    have hn : 0 < n := by omega
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine f_le_of_forall_noTwoCommonNeighbours (by unfold nMin; omega) ?_
    intro H _ hH
    obtain ⟨x, _, hx⟩ :=
      Finset.exists_max_image (univ : Finset (Fin n)) (fun v => H.degree v) univ_nonempty
    by_cases hd : H.degree x < d
    · apply le_max_of_le_left
      exact refine_upper H hH _ (fun v => le_trans (hx v (mem_univ _)) (by omega))
    · apply le_max_of_le_right
      rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
      have hD : H.degree x < n := by simpa using H.degree_lt_card_verts x
      exact (restricted H hH x p _ (min_le_left _ _)).trans
        (cost_le hp (min_le_left _ _) ht (le_of_not_gt hd) hD)
  · exact h

theorem four_impossible (H : SimpleGraph (Fin 4)) [DecidableRel H.Adj]
    (hH : NoTwoCommonNeighbours H) (low : ∀ x, 2 ≤ H.degree x) : False := by
  have reg : ∀ x, H.degree x = 2 := by
    intro x
    have := min_row H low x
    have := local_ineq H hH x
    have := low x
    omega
  have := one_spare H hH (by decide : 4 = 2 * (2-1)+2) reg
  omega

theorem delete_cap {r b : ℕ} (H : SimpleGraph (Fin (r + 1))) [DecidableRel H.Adj]
    (hH : NoTwoCommonNeighbours H) (hr : 1 ≤ r) (prev : f r ≤ b) (w : Fin (r + 1)) :
    #H.edgeFinset ≤ b + H.degree w :=
  (deletion H hH hr w).trans (Nat.add_le_add_right prev _)

theorem seven : f 7 ≤ 9 := Nat.le_trans (V003.valid 7) (by decide +kernel)

theorem eight : f 8 ≤ 11 := by
  refine f_le_of_forall_noTwoCommonNeighbours (by decide) ?_
  intro H _ hH
  by_contra! h
  have low : ∀ x, 3 ≤ H.degree x := fun x => by
    have := delete_cap (r := 7) H hH (by decide) seven x
    omega
  have reg : ∀ x, H.degree x = 3 := by
    intro x
    have := min_row H low x
    have := local_ineq H hH x
    have := low x
    omega
  have := one_spare H hH (by decide : 8 = 3 * (3-1)+2) reg
  omega

theorem nine : f 9 ≤ 13 := by
  refine f_le_of_forall_noTwoCommonNeighbours (by decide) ?_
  intro H _ hH
  by_contra! h
  have low : ∀ x, 3 ≤ H.degree x := fun x => by
    have := delete_cap (r := 8) H hH (by decide) eight x
    omega
  have big : ∃ x, 4 ≤ H.degree x := by
    by_contra! small
    have := max_count H (a := 3) fun v => Nat.le_of_lt_succ (small v)
    omega
  obtain ⟨x, large⟩ := big
  have deg : H.degree x = 4 := by
    have := min_row H low x
    have := local_ineq H hH x
    omega
  obtain ⟨K, _, hK, all, _⟩ := induced H hH (rest H x)
    (show #(rest H x) = 4 by rw [rest_size, deg])
  apply four_impossible K hK
  intro i
  obtain ⟨v, hv, he⟩ := all i
  have := rest_row H hH hv
  have := low v
  omega

theorem propagate {r a b : ℕ} (hr : 1 ≤ r) (prev : f r ≤ a)
    (step : 2 * (b+1) < (r+1) * (b+1-a)) : f (r+1) ≤ b := by
  refine f_le_of_forall_noTwoCommonNeighbours (by unfold nMin; omega) ?_
  intro H _ hH
  by_contra! h
  have low : ∀ x, #H.edgeFinset - a ≤ H.degree x := fun x => by
    have := delete_cap H hH hr prev x
    omega
  have total := min_count H low
  let k := #H.edgeFinset - (b+1)
  have aux : b+1-a+k ≤ #H.edgeFinset-a := by
    have : a < b+1 := by
      by_contra! h'
      rw [Nat.sub_eq_zero_of_le h', mul_zero] at step
      omega
    unfold k
    omega
  have le := (Nat.mul_le_mul_left (r+1) aux).trans total
  rw [mul_add] at le
  have := Nat.mul_le_mul_right k (show 2 ≤ r+1 by omega)
  unfold k at *
  omega

theorem ten : f 10 ≤ 16 := propagate (r := 9) (by decide) nine (by decide)

theorem touch_limit (hG : NoTwoCommonNeighbours G) {S : Finset (Fin n)} {x : Fin n}
    (hx : x ∉ S) : ∑ v ∈ G.neighborFinset x, into G S v ≤ #S := by
  let R := fun v => G.neighborFinset v ∩ S
  have sub : (G.neighborFinset x).biUnion R ⊆ S := by
    intro w hw
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hw
    exact (mem_inter.mp h).2
  have dis : (G.neighborFinset x : Set (Fin n)).PairwiseDisjoint R := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨e, mem⟩ := mem_inter.mp hw
    have neq : x ≠ w := fun eq => hx (eq.symm ▸ mem)
    exact hG x w a b neq ne ((G.mem_neighborFinset _ _).mp ha)
      ((G.mem_neighborFinset _ _).mp e).symm ((G.mem_neighborFinset _ _).mp hb)
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp hw').1).symm
  have c := card_le_card sub
  rw [card_biUnion dis] at c
  exact c

/-- At eleven vertices, a hypothetical 19-edge graph must have five vertices
    of degree four. Each one has two neighbours of degree four and no lone edge. -/
theorem eleven : f 11 ≤ 18 := by
  refine f_le_of_forall_noTwoCommonNeighbours (by decide) ?_
  intro H _ hH
  by_contra! h
  have low : ∀ x, 3 ≤ H.degree x := fun x => by
    have := delete_cap (r := 10) H hH (by decide) ten x
    omega
  have up : ∀ x, H.degree x ≤ 3+1 := fun x => by
    have := min_row H low x
    have := local_ineq H hH x
    omega
  have old : f 11 ≤ 19 := Nat.le_trans (V003.valid 11) (by decide +kernel)
  have size : #H.edgeFinset = 19 := by
    have c := (le_f_of_noTwoCommonNeighbours (by decide) hH).trans old
    omega
  clear h old
  let S := peaks H 3
  have ns : #S = 5 := by
    have eq := peak_count H low up
    rw [size] at eq
    unfold S
    omega
  have nl : #Sᶜ = 6 := by simp [card_compl, ns]
  have six : f 6 ≤ 7 := Nat.le_trans (V003.valid 6) (by decide +kernel)
  have full : ∀ x ∈ S, into H S x = 2 ∧ #(mset H x) = 4 := by
    intro x hx
    have d := (peak_mem H).mp hx
    have rc := rest_count H hH x (s := 6) (by omega) (by decide)
    have pr := peak_row H (by decide : 0 < 3) low up x
    have count := local_sharp H hH x
    have eq := num_paired H hH x
    unfold S
    omega
  have pairs : ∀ v ∈ Sᶜ, into H S v ≤ #(mset H v) := by
    intro v _
    refine card_le_card fun x hx => ?_
    obtain ⟨hadj, mem⟩ := mem_inter.mp hx
    have hs : mset H x = H.neighborFinset x := by
      apply eq_of_subset_of_card_le (mset_subset H x)
      rw [card_neighborFinset_eq_degree, (full x mem).2, (peak_mem H).mp mem]
    have hv : v ∈ mset H x := by
      rw [hs]
      exact (H.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hadj).symm
    obtain ⟨w, a, b, c⟩ := (mem_mset H).mp hv
    exact (mem_mset H).mpr ⟨w, a.symm, c, b⟩
  have bound : ∀ v ∈ Sᶜ, #(mset H v) ≤ 2 := by
    intro v hv
    have c := card_mset_le H hH v
    rw [peak_low H low up hv] at c
    exact c
  have touch : ∑ v ∈ Sᶜ, into H S v = 10 := by
    have total := peak_touch H (k := 3)
    have hs : ∑ v ∈ S, into H S v = ∑ _ ∈ S, 2 := sum_congr rfl fun v hv => (full v hv).1
    rw [sum_const, smul_eq_mul, ns] at hs
    change (∑ v ∈ Sᶜ, into H S v) + (∑ v ∈ S, into H S v) = #S * _ at total
    omega
  have mc : ∑ v ∈ Sᶜ, #(mset H v) = 10 := by
    have t := triangle_trace H hH
    have cs := sum_compl_add_sum S (fun v => #(mset H v))
    have high : ∑ v ∈ S, #(mset H v) = ∑ _ ∈ S, 4 :=
      sum_congr rfl fun v hv => (full v hv).2
    rw [sum_const, smul_eq_mul, ns] at high
    have sm := sum_le_sum bound
    rw [sum_const, smul_eq_mul, nl] at sm
    have lg := sum_le_sum pairs
    omega
  have exact_low := (sum_eq_sum_iff_of_le pairs).mp (touch.trans mc.symm)
  have missed : ∃ v ∈ Sᶜ, into H S v = 0 := by
    by_contra! hh
    have many : (∑ _ ∈ Sᶜ, 2) ≤ ∑ v ∈ Sᶜ, into H S v := by
      refine sum_le_sum fun v hv => ?_
      have e := exact_low v hv
      have := hh v hv
      have := (num_paired H hH v).2
      omega
    rw [sum_const, smul_eq_mul, nl] at many
    omega
  obtain ⟨v,hv,zero⟩ := missed
  have all : ∀ w ∈ Sᶜ.erase v, into H S w = 2 := by
    have le : ∀ w ∈ Sᶜ.erase v, into H S w ≤ 2 := fun w hw =>
      (pairs w (mem_erase.mp hw).2).trans (bound w (mem_erase.mp hw).2)
    apply (sum_eq_sum_iff_of_le le).mp
    have add := add_sum_erase Sᶜ (into H S) hv
    rw [sum_const, smul_eq_mul, card_erase_of_mem hv, nl]
    omega
  have cnt : ∑ w ∈ H.neighborFinset v, into H S w = ∑ _ ∈ H.neighborFinset v, 2 := by
    refine sum_congr rfl fun w hw => all w (mem_erase.mpr ⟨?_, mem_compl.mpr ?_⟩)
    · exact ((H.mem_neighborFinset _ _).mp hw).ne.symm
    · intro he
      have : 0 < into H S v := card_pos.mpr ⟨w, mem_inter.mpr ⟨hw, he⟩⟩
      omega
  rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree, peak_low H low up hv] at cnt
  have lim := touch_limit H hH (mem_compl.mp hv)
  omega

theorem twelve : f 12 ≤ 21 := propagate (r := 11) (by decide) eleven (by decide)
theorem thirteen : f 13 ≤ 24 := propagate (r := 12) (by decide) twelve (by decide)
theorem fourteen : f 14 ≤ 27 := by
  refine f_le_of_forall_noTwoCommonNeighbours (by decide) ?_
  intro H _ hH
  by_contra! h
  have low : ∀ x, 4 ≤ H.degree x := fun x => by
    have := delete_cap (r := 13) H hH (by decide) thirteen x
    omega
  have reg : ∀ x, H.degree x = 4 := by
    intro x
    have := min_row H low x
    have := local_ineq H hH x
    have := low x
    omega
  have := one_spare H hH (by decide : 14 = 4 * (4-1)+2) reg
  omega

/-- If the degrees are k and k+1, the local bound forces the vertices of high
    degree to send many edges to the other class. Apply both chords there. -/
theorem peak_limit (hG : NoTwoCommonNeighbours G) {k : ℕ} (hk : 0 < k)
    (lo : ∀ v, k ≤ G.degree v) (up : ∀ v, G.degree v ≤ k+1)
    (p b r : ℕ) (hb : b ≤ p) (hr : n-1 ≤ (k+1)*(k-1) + (k+1)%2 + r) :
    let j := #(peaks G k)
    2*p * (j*(k+1)) ≤ j*j - j + (n-j) * (p*(p+1)) + j * (b*(b+1)) + 2*(p-b)*(j*r) := by
  let S := peaks G k
  let z := into G S
  have high : ∑ v ∈ S, z v ≤ #S*r := by
    have due : (∑ v ∈ S, z v) ≤ ∑ _ ∈ S, r := by
      refine sum_le_sum fun v hv => ?_
      have e := (peak_mem G).mp hv
      have lim := local_ineq G hG v
      rw [peak_row G hk lo up, e] at lim
      unfold z S
      omega
    simpa using due
  have t := peak_touch G (k := k)
  have c := peak_cherry G hG (k := k) p b
  have e : 2*p = 2*b + 2*(p-b) := by omega
  dsimp only
  rw [← t, mul_add, show 2*p * (∑ v ∈ S, z v) =
    2*b * (∑ v ∈ S, z v) + 2*(p-b) * (∑ v ∈ S, z v) by rw [← add_mul, ← e], ← add_assoc]
  exact Nat.add_le_add c (Nat.mul_le_mul_left _ high)

theorem seventeen (prev : f 16 ≤ 33) : f 17 ≤ 36 := by
  refine f_le_of_forall_noTwoCommonNeighbours (by decide) ?_
  intro H _ hH
  by_contra! h
  have low : ∀ x, 4 ≤ H.degree x := fun x => by
    have := delete_cap (r := 16) H hH (by decide) prev x
    omega
  have up : ∀ x, H.degree x ≤ 4+1 := fun x => by
    have := min_row H low x
    have := local_ineq H hH x
    omega
  have edge : #H.edgeFinset ≤ 37 := Nat.le_trans (small_degree H hH 5 up) (by decide)
  have card : #(peaks H 4) = 6 := by have := peak_count H low up; omega
  have lim := peak_limit H hH (by decide : 0 < 4) low up 2 0 0 (by decide) (by decide)
  dsimp only at lim
  rw [card] at lim
  omega

theorem eighteen (prev : f 17 ≤ 36) : f 18 ≤ 39 := by
  refine f_le_of_forall_noTwoCommonNeighbours (by decide) ?_
  intro H _ hH
  by_contra! h
  have low : ∀ x, 4 ≤ H.degree x := fun x => by
    have := delete_cap (r := 17) H hH (by decide) prev x
    omega
  have up : ∀ x, H.degree x ≤ 4+1 := fun x => by
    have := min_row H low x
    have := local_ineq H hH x
    omega
  have edge : #H.edgeFinset ≤ 40 := Nat.le_trans (small_degree H hH 5 up) (by decide)
  have card : #(peaks H 4) = 8 := by have := peak_count H low up; omega
  have lim := peak_limit H hH (by decide : 0 < 4) low up 3 1 1 (by decide) (by decide)
  dsimp only at lim
  rw [card] at lim
  omega

theorem nineteen (prev : f 18 ≤ 39) : f 19 ≤ 42 := by
  refine f_le_of_forall_noTwoCommonNeighbours (by decide) ?_
  intro H _ hH
  by_contra! h
  have low : ∀ x, 4 ≤ H.degree x := fun x => by
    have := delete_cap (r := 18) H hH (by decide) prev x
    omega
  have up : ∀ x, H.degree x ≤ 4+1 := fun x => by
    have := min_row H low x
    have li := local_ineq H hH x
    by_contra! big
    have d : H.degree x = 6 := by omega
    have rc := rest_count H hH x (s := 12) (by omega) (by decide)
    have := twelve
    omega
  have edge : #H.edgeFinset ≤ 43 := Nat.le_trans (small_degree H hH 5 up) (by decide)
  have card : #(peaks H 4) = 10 := by have := peak_count H low up; omega
  have lim := peak_limit H hH (by decide : 0 < 4) low up 3 2 2 (by decide) (by decide)
  dsimp only at lim
  rw [card] at lim
  omega

theorem sixteen : f 16 ≤ 33 :=
  Nat.le_trans (cut_valid 16 5 3 _ (V003.valid 16)) (by decide +kernel)

theorem put {n k t u : ℕ} (a : f k ≤ t) (b : f n ≤ u) :
    f n ≤ if n = k then t else u := by
  split
  · subst n
    exact a
  · exact b

theorem patch_valid (n u : ℕ) (h : f n ≤ u) : f n ≤ patch n u := by
  have a := seventeen sixteen
  have b := eighteen a
  have c := nineteen b
  exact put eight (put nine (put ten (put eleven (put twelve
    (put thirteen (put fourteen (put a (put b (put c h)))))))))

theorem refined_valid (n u : ℕ) (h : f n ≤ u) : f n ≤ refined n u := by
  refine le_min h (patch_valid n _ ?_)
  exact le_min (le_min (cut_valid n _ _ _ h) (cut_valid n _ _ _ h))
    (le_min (cut_valid n _ _ _ h) (cut_valid n _ _ _ h))

theorem start_valid (n : ℕ) : f n ≤ start n := by
  apply le_min (V003.valid n)
  by_cases hn : nMin ≤ n
  · refine f_le_of_forall_noTwoCommonNeighbours hn ?_
    intro H _ hH
    apply V003.tangentBound_le H hH
    omega
  · rw [f, if_pos (not_le.mp hn)]
    exact Nat.zero_le _

theorem quick_cmp (n : ℕ) (h : shortcut n = true) : quick n ≤ V005.record n := by
  unfold shortcut at h
  split at h
  · contradiction
  · simp only [decide_eq_true_eq] at h
    obtain ⟨tab, small, reach⟩ := h
    have old : quick n ≤ V004.record n :=
      le_min ((min_le_left _ _).trans (min_le_left _ _)) (reach.trans (V004.cand_le_scanMax _ _ small))
    have skip : V005.v n = V004.record n := by unfold V005.v; rw [tab]
    exact le_min old (skip.symm ▸ old)

theorem valid : SqueezeBench.UpperBoundHolds SqueezeBench.ExC4.f record := by
  intro n
  unfold record
  split
  · exact refined_valid n _ (start_valid n)
  · exact refined_valid n _ (V005.valid n)

theorem improves : SqueezeBench.ImprovesUpper SqueezeBench.ExC4.Upper.V005.record record := by
  intro n
  unfold record
  split
  · exact quick_cmp n (by assumption)
  · exact min_le_left _ _

theorem strict :
    SqueezeBench.StrictlyImprovesUpper SqueezeBench.ExC4.nMin SqueezeBench.ExC4.Upper.V005.record record :=
  ⟨8, by decide, by decide +kernel⟩

end SqueezeBench.ExC4.Upper.V006
