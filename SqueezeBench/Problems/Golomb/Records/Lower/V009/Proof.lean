import SqueezeBench.Problems.Golomb.Records.Lower.V009.Def
import SqueezeBench.Problems.Golomb.Records.Lower.V008.Proof

namespace SqueezeBench.Golomb.Lower.V009

open Finset

/-! ## The sum of one row of differences -/

open V006 (exists_sorted sorted_le card_mul_le_sum sum_id_succ)
open V008 (bb D F)

section

variable {m : ℕ} {a : ℕ → ℕ} {S : Finset ℕ}

private theorem row_eq (hlt : ∀ i j, i < j → j < m → a i < a j) {v p : ℕ}
    (h : 2*p+(v+1) < m) :
    (∑ i ∈ range (m-2*p-(v+1)), D a (v,p+i)) + ∑ i ∈ range (v+1), bb a m (p+i)
      = (v+1) * (a (m-1) - a 0) := by
  let w := m-1-2*p
  have hw : w+1 = m-2*p := by omega
  have he : p+w = m-1-p := by omega
  have h₀ := V007.order_eq hlt (l := p) (w := w) (j := v) (by omega) (by omega)
  rw [hw] at h₀
  let d (r : ℕ) := (a (p+(r+1)) - a p) + (a (p+w) - a (p+w-(r+1)))
  have hb : ∑ i ∈ range (v+1), bb a m (p+i)
      = (v+1) * bb a m p + ∑ i ∈ range v, d i := by
    have e : ∑ i ∈ range v, bb a m (p+(i+1)) =
        ∑ i ∈ range v, (bb a m p + d i) := by
      refine sum_congr rfl ?_
      intro i hi
      rw [mem_range] at hi
      have h₁ := sorted_le hlt (i := 0) (j := p) (by omega) (by omega)
      have h₂ := sorted_le hlt (i := p) (j := p+(i+1)) (by omega) (by omega)
      have h₃ := sorted_le hlt (i := p+w-(i+1)) (j := p+w) (by omega) (by omega)
      have h₄ := sorted_le hlt (i := p+w) (j := m-1) (by omega) (by omega)
      rw [show p+w-(i+1) = m-1-(p+(i+1)) by omega,he] at h₃
      rw [he] at h₄
      unfold bb d
      rw [show p+w-(i+1) = m-1-(p+(i+1)) by omega,he]
      omega
    rw [sum_range_succ',e,sum_add_distrib,sum_const,card_range,smul_eq_mul,add_zero]
    ring
  have heq : a (m-1) - a 0 = (a (p+w) - a p) + bb a m p := by
    have := sorted_le hlt (i := 0) (j := p) (by omega) (by omega)
    have := sorted_le hlt (i := p) (j := p+w) (by omega) (by omega)
    have := sorted_le hlt (i := p+w) (j := m-1) (by omega) (by omega)
    unfold bb
    rw [← he]
    omega
  rw [hb,heq,mul_add]
  change (∑ i ∈ range (m-2*p-(v+1)), D a (v,p+i)) + ∑ i ∈ range v, d i =
    (v+1) * (a (p+w) - a p) at h₀
  omega

private theorem next_mass {u v n : ℕ} (h : u ≤ v) (hv : v+1 ≤ n) :
    V006.mOf n (v+1) - V006.mOf n u =
      V006.mOf n v - V006.mOf n u + (n-(v+1)) := by
  have e (w : ℕ) (hw : w ≤ n) :
      V006.mOf n w = ∑ j ∈ range w, (n-(j+1)) := by
    rw [← V006.card_idx_eq hw, card_eq_sum_ones, V006.sum_idx n w (fun _ _ => 1)]
    simp
  rw [e _ (by omega),e _ (by omega),e _ (by omega),sum_range_succ]
  have hle : (∑ j ∈ range u, (n-(j+1))) ≤ ∑ j ∈ range v, (n-(j+1)) :=
    sum_le_sum_of_subset (range_mono h)
  omega

private theorem next_neg {u v p s R : ℕ} (hu : u ≤ v) (hr : p+v+1 ≤ R) :
    ∑ r ∈ range R, negC u s (v+1) p r * bb a m r =
      (∑ r ∈ range R, negC u s v p r * bb a m r) + ∑ i ∈ range (v+1), bb a m (p+i) := by
  have e : ∑ r ∈ range R, (if p ≤ r ∧ r < p+v+1 then bb a m r else 0) =
      ∑ i ∈ range (v+1), bb a m (p+i) := by
    rw [← sum_filter]
    have hset : (range R).filter (fun r => p ≤ r ∧ r < p+v+1) =
        (range (v+1)).image (fun i => p+i) := by
      ext r
      simp only [mem_filter,mem_range,mem_image]
      constructor
      · intro h
        exact ⟨r-p,by omega,by omega⟩
      · rintro ⟨i,hi,rfl⟩
        omega
    rw [hset,sum_image (by intro i _ j _ he; change p+i = p+j at he; omega)]
  rw [← e,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro r _
  have hn : negC u s (v+1) p r =
      negC u s v p r + (if p ≤ r ∧ r < p+v+1 then 1 else 0) := by
    unfold negC
    split_ifs <;> omega
  rw [hn,add_mul,ite_mul,one_mul,zero_mul]

/-! ## Extending the set of pairs -/

private def strip (m u s v p : ℕ) : Finset (ℕ × ℕ) :=
  F m u s ∪ (range v ×ˢ range m).filter
    (fun z => u ≤ z.1 ∧ p ≤ z.2 ∧ z.2+z.1+1+p < m)

private theorem next_strip {u s v p : ℕ} (hu : u ≤ v) (hp : s ≤ p+u+1)
    (hv : 2*p+(v+1) < m) :
    let row := (range (m-2*p-(v+1))).image (fun i => (v,p+i))
    strip m u s (v+1) p = strip m u s v p ∪ row ∧ Disjoint (strip m u s v p) row := by
  dsimp only
  constructor
  · ext ⟨j,i⟩
    simp only [strip,mem_union,mem_filter,mem_product,mem_range,mem_image,Prod.mk.injEq]
    constructor
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      by_cases hj : j < v
      · exact Or.inl (Or.inr (by omega))
      · exact Or.inr ⟨i-p,by omega,by omega,by omega⟩
    · rintro ((h | h) | ⟨r, hr, rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
  · rw [disjoint_left]
    intro z hz hrow
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hrow
    rw [mem_range] at hi
    simp only [strip,F,mem_union,mem_filter,mem_product,mem_range] at hz
    omega

private theorem strip_id (hlt : ∀ i j, i < j → j < m → a i < a j) {u s p R : ℕ}
    (hu : 1 ≤ u) (hus : u < s) (hsm : s ≤ m) (hs : s = u+1 ∨ 2*s ≤ m) (hsR : s ≤ R) :
    ∀ v, u ≤ v → 2*p+v < m → (v = u ∨ s ≤ p+u+1) → p+v ≤ R →
      ∑ z ∈ strip m u s v p, D a z + ∑ r ∈ range R, negC u s v p r * bb a m r
      = (∑ j ∈ range v, (j+1)) * (a (m-1) - a 0) +
        ∑ r ∈ range R, V008.posC u s r * bb a m r ∧
      (strip m u s v p).card = nOf m u s v p := by
  intro v huv
  induction v, huv using Nat.le_induction with
  | base =>
    intro _ _ _
    have e : strip m u s u p = F m u s := by
      ext z
      simp only [strip,mem_union,mem_filter,mem_product,mem_range]
      constructor
      · rintro (h | h)
        · exact h
        · omega
      · exact Or.inl
    have en (r : ℕ) : negC u s u p r = V008.negC u s r := by
      unfold negC
      split <;> omega
    simp only [e,en,nOf,Nat.sub_self,add_zero]
    exact V008.ext_id hlt hu s hus hsm hs hsR
  | succ v hve ih =>
    intro hv hp hr
    have hp' : s ≤ p+u+1 := by omega
    obtain ⟨ihs,ihc⟩ := ih (by omega) (Or.inr hp') (by omega)
    obtain ⟨he,hd⟩ := next_strip hve hp' hv
    have hi : Set.InjOn (fun i => (v,p+i)) ↑(range (m-2*p-(v+1))) := by
      intro i _ j _ e
      simp only [Prod.mk.injEq] at e
      omega
    constructor
    · rw [he,sum_union hd,sum_image hi,next_neg hve (by omega),
        sum_range_succ (fun j => j+1) v,add_mul]
      have hrow := row_eq hlt hv
      omega
    · rw [he,card_union_of_disjoint hd,card_image_of_injOn hi,card_range,ihc,nOf,nOf,
        next_mass hve (by omega)]
      omega

private theorem order_distinct (hsid : IsSidon S) (hmem : ∀ i, i < m → a i ∈ S)
    (hlt : ∀ i j, i < j → j < m → a i < a j) (X : Finset (ℕ × ℕ))
    (hel : ∀ z ∈ X, z.2+z.1+1 < m) :
    X.card * (X.card + 1) ≤ 2 * ∑ z ∈ X, D a z := by
  have hsub : X ⊆ F m m m := by
    intro z hz
    have hz' := hel z hz
    simp only [F,mem_filter,mem_product,mem_range]
    omega
  have hinj := (V008.D_injOn hsid hmem hlt m m).mono (show (X : Set (ℕ × ℕ)) ⊆ F m m m from hsub)
  have h := card_mul_le_sum (X.image (D a)) (by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have := hlt z.2 _ (by omega) (hel z hz)
    unfold D
    omega)
  rw [card_image_of_injOn hinj,sum_image hinj] at h
  exact h

private theorem item_le (hsid : IsSidon S) (hmem : ∀ i, i < m → a i ∈ S)
    (hlt : ∀ i j, i < j → j < m → a i < a j) {w u s v p R : ℕ}
    (h : okItem m R (w,u,s,v,p) = true) :
    nOf m u s v p * (nOf m u s v p + 1) + 2 * ∑ r ∈ range R, negC u s v p r * bb a m r
    ≤ v * (v+1) * (a (m-1) - a 0) + 2 * ∑ r ∈ range R, V008.posC u s r * bb a m r := by
  simp only [okItem,decide_eq_true_eq] at h
  obtain ⟨hu,hus,hsm,hs,huv,hv,hp,hsR,hr⟩ := h
  obtain ⟨hid,hcard⟩ := strip_id hlt hu hus hsm hs hsR v huv hv hp hr
  have hdist := order_distinct hsid hmem hlt (strip m u s v p) (by
    intro z hz
    simp only [strip,F,mem_union,mem_filter,mem_product,mem_range] at hz
    omega)
  rw [hcard] at hdist
  rw [← sum_id_succ v,mul_assoc]
  omega

/-! ## Weighted certificates

This adapts the summation argument of V008 to the new rows. -/

private theorem cert_sum (hsid : IsSidon S) (hmem : ∀ i, i < m → a i ∈ S)
    (hlt : ∀ i j, i < j → j < m → a i < a j) {R : ℕ} :
    ∀ cs : List Item, (∀ c ∈ cs, okItem m R c = true) →
      numS m cs + 2 * ∑ r ∈ range R, negS cs r * bb a m r
        ≤ denS cs * (a (m - 1) - a 0) + 2 * ∑ r ∈ range R, posS cs r * bb a m r := by
  intro cs
  induction cs with
  | nil => intro _; simp [numS, negS, posS, denS]
  | cons c cs ih =>
    intro hok
    obtain ⟨w,u,s,v,p⟩ := c
    have ih' := ih (fun c' hc' => hok c' (List.mem_cons_of_mem _ hc'))
    have hc := hok _ List.mem_cons_self
    have hit := item_le hsid hmem hlt hc
    have hit' := Nat.mul_le_mul_left w hit
    have eq1 : numS m ((w,u,s,v,p)::cs) =
        w * (nOf m u s v p * (nOf m u s v p + 1)) + numS m cs := by
      simp only [numS, List.map_cons, List.sum_cons]
    have eq2 : denS ((w,u,s,v,p)::cs) = w * (v * (v+1)) + denS cs := by
      simp only [denS, List.map_cons, List.sum_cons]
    have eq3 (r : ℕ) : negS ((w,u,s,v,p)::cs) r = w * negC u s v p r + negS cs r := by
      simp only [negS, List.map_cons, List.sum_cons]
    have eq4 (r : ℕ) : posS ((w,u,s,v,p)::cs) r = w * V008.posC u s r + posS cs r := by
      simp only [posS, List.map_cons, List.sum_cons]
    have en : ∑ r ∈ range R, (w * negC u s v p r + negS cs r) * bb a m r
        = w * ∑ r ∈ range R, negC u s v p r * bb a m r
          + ∑ r ∈ range R, negS cs r * bb a m r := by
      simp only [mul_sum, add_mul, sum_add_distrib, mul_assoc]
    have ep : ∑ r ∈ range R, (w * V008.posC u s r + posS cs r) * bb a m r
        = w * ∑ r ∈ range R, V008.posC u s r * bb a m r
          + ∑ r ∈ range R, posS cs r * bb a m r := by
      simp only [mul_sum, add_mul, sum_add_distrib, mul_assoc]
    simp only [eq1, eq2, eq3, eq4]
    rw [en, ep]
    linarith only [hit', ih']

/-- A checked certificate bounds the span. -/
private theorem certBound_le_span (hsid : IsSidon S) (hmem : ∀ i, i < m → a i ∈ S)
    (hlt : ∀ i j, i < j → j < m → a i < a j) (R : ℕ) (cs : List Item) :
    certBound m R cs ≤ a (m - 1) - a 0 := by
  rw [certBound]
  split
  · rename_i hok
    simp only [certOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range]
      at hok
    obtain ⟨⟨hitems, hcheck⟩, hden⟩ := hok
    have hsum := cert_sum (R := R) hsid hmem hlt cs hitems
    have hterm : ∀ r ∈ range R, (negS cs r - posS cs r) * V008.bLow m r + posS cs r * bb a m r
        ≤ negS cs r * bb a m r := by
      intro r hr
      rw [mem_range] at hr
      have h1 := hcheck r hr
      have h2 := V008.bLow_le hsid hmem hlt (m := m) r
      calc (negS cs r - posS cs r) * V008.bLow m r + posS cs r * bb a m r
          ≤ (negS cs r - posS cs r) * bb a m r + posS cs r * bb a m r :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _
        _ = negS cs r * bb a m r := by rw [← add_mul, Nat.sub_add_cancel h1]
    have hle := sum_le_sum hterm
    rw [sum_add_distrib] at hle
    have hlt2 : numS m cs + 2 * ∑ r ∈ range R, (negS cs r - posS cs r) * V008.bLow m r
        + (denS cs - 1) < (a (m - 1) - a 0 + 1) * denS cs := by
      have : (a (m - 1) - a 0 + 1) * denS cs = denS cs * (a (m - 1) - a 0) + denS cs := by ring
      omega
    have := (Nat.div_lt_iff_lt_mul hden).mpr hlt2
    omega
  · exact Nat.zero_le _

end

/-! ## Applying a checked certificate to the full ruler -/

private theorem certBound_le (m R : ℕ) (cs : List Item) : certBound m R cs ≤ f m := by
  by_cases hok : certOk m R cs = true
  · have hm : 1 ≤ m := by
      simp only [certOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hitems, _⟩, hden⟩ := hok
      rcases cs with _ | ⟨c, cs⟩
      · simp [denS] at hden
      · obtain ⟨w,u,s,v,p⟩ := c
        have := hitems _ List.mem_cons_self
        simp only [okItem, decide_eq_true_eq] at this
        omega
    refine le_f (by simp; omega) ?_
    intro L hL
    obtain ⟨S, hsub, hcard, hsid, _⟩ := hL
    have hS : ∀ x ∈ S, x ≤ L := by
      intro x hx
      have := hsub hx
      rw [mem_range] at this
      omega
    obtain ⟨a, hmem, hlt⟩ := exists_sorted hcard
    have h1 := certBound_le_span hsid hmem hlt R cs
    have h2 := hS _ (hmem (m - 1) (by omega))
    omega
  · rw [certBound, if_neg hok]
    exact Nat.zero_le _


/-! ## Windows at both ends

For the smallest improvements a useful set consists of all pairs
of order at most k plus the first and last pairs of order k+1.
These two extra differences sum to b(k+1), even for overlapping ends. -/

private def rim (m k : ℕ) : Finset (ℕ × ℕ) :=
  insert (k,0) (insert (k,m-2-k) (V006.idx m k))

private theorem rim_mem {m k : ℕ} (h : k+2 < m) (z : ℕ × ℕ) (hz : z ∈ rim m k) :
    z.2+z.1+1 < m := by
  simp only [rim,mem_insert,V006.idx,mem_filter,mem_product,mem_range] at hz
  rcases hz with rfl | rfl | hz <;> omega

section

variable {m : ℕ} {a : ℕ → ℕ} {S : Finset ℕ}

private theorem rim_eq (hlt : ∀ i j, i < j → j < m → a i < a j) {k : ℕ} (h : k+2 < m) :
    (rim m k).card = V006.mOf m k + 2 ∧
    ∑ z ∈ rim m k, D a z + ∑ r ∈ range k, (k-r) * bb a m r =
      (∑ j ∈ range k, (j+1)) * (a (m-1) - a 0) + bb a m (k+1) := by
  have hn : (k,m-2-k) ∉ V006.idx m k := by
    simp [V006.idx]
  have hz : (k,0) ∉ insert (k,m-2-k) (V006.idx m k) := by
    simp only [mem_insert,Prod.mk.injEq,V006.idx,mem_filter,mem_product,mem_range]
    omega
  constructor
  · rw [rim,card_insert_of_notMem hz,card_insert_of_notMem hn,V006.card_idx_eq (by omega)]
  · have hs := V008.lind_id hlt (u := k) (R := k) (by omega) le_rfl
    have e : D a (k,0) + D a (k,m-2-k) = bb a m (k+1) := by
      simp only [D,bb,zero_add,show m-1-(k+1)+k+1 = m-1 by omega,show m-2-k = m-1-(k+1) by omega]
    rw [rim,sum_insert hz,sum_insert hn]
    omega

private theorem rim_bound (hsid : IsSidon S) (hmem : ∀ i, i < m → a i ∈ S)
    (hlt : ∀ i j, i < j → j < m → a i < a j) {k : ℕ} (h : k+2 < m) :
    (V006.mOf m k + 2) * (V006.mOf m k + 3) + 2 * ∑ r ∈ range k, (k-r) * bb a m r
      ≤ k*(k+1) * (a (m-1) - a 0) + 2 * bb a m (k+1) := by
  have hdist := order_distinct hsid hmem hlt _ (rim_mem h)
  obtain ⟨hc,he⟩ := rim_eq hlt h
  rw [hc, show V006.mOf m k + 2 + 1 = V006.mOf m k + 3 by omega] at hdist
  rw [← sum_id_succ k,mul_assoc]
  omega

private theorem mirror (hlt : ∀ i j, i < j → j < m → a i < a j) (r : ℕ) (hr : r < m) :
    bb a m r + bb a m (m-1-r) = 2 * (a (m-1) - a 0) := by
  have := sorted_le hlt (i := 0) (j := r) (by omega) (by omega)
  have := sorted_le hlt (i := r) (j := m-1) (by omega) (by omega)
  have := sorted_le hlt (i := 0) (j := m-1-r) (by omega) (by omega)
  have := sorted_le hlt (i := m-1-r) (j := m-1) (by omega) (by omega)
  unfold bb
  rw [show m-1-(m-1-r) = r by omega]
  omega

private theorem two_gaps (hsid : IsSidon S) (hmem : ∀ i, i < m → a i ∈ S)
    (hlt : ∀ i j, i < j → j < m → a i < a j) (h : 3 ≤ m) : 3 ≤ bb a m 1 := by
  have h₀ := V008.bLow_le hsid hmem hlt (m := m) 1
  rw [V008.bLow,if_neg (by omega)] at h₀
  exact le_trans (by decide +kernel) h₀

end

/-! ## The equality case on eight marks

Length 32 would force equality in the three rim inequalities. In
particular, the nine distances in the first rim would be 1 through 9.
The two gaps adjacent to the middle gap then have to be 6 and 8.
Whichever end has the smaller second gap gives a repeated difference. -/

private theorem center_pair {c e : ℕ} (h : c+e = 14) (hc : c ≤ 9) (he : e ≤ 9)
    (h₁ : c ≠ e) (h₂ : c ≠ 5) (h₃ : e ≠ 5) : c = 6 ∧ e = 8 ∨ c = 8 ∧ e = 6 := by
  omega

private theorem smaller_gap {a b c d e g h : ℕ} (ha : 0 < a) (hh : 0 < h) (hb : 0 < b)
    (h₁ : a+h = 3) (h₂ : b+g = 10) (h₃ : c = 6 ∧ e = 8 ∨ c = 8 ∧ e = 6) (hd : d = 5)
    (hba : b ≠ a) (hbh : b ≠ h) (hgc : g ≠ c) (hge : g ≠ e)
    (hab : a+b ≠ d) (hbc : b+c ≠ g+h) (hde : b+c ≠ d+e) : ¬ b < g := by
  intro hbg
  have : b = 3 := by omega
  omega

private theorem eight_tight {S : Finset ℕ} {a : ℕ → ℕ} (hsid : IsSidon S)
    (hmem : ∀ i, i < 8 → a i ∈ S) (hlt : ∀ i j, i < j → j < 8 → a i < a j)
    (hL : a 7 - a 0 = 32) (h₁ : bb a 8 1 = 3) (h₂ : bb a 8 2 = 13)
    (h₃ : bb a 8 3 = 27) : False := by
  let g (i : ℕ) := a (i+1) - a i
  have hg (i : ℕ) (hi : i < 7) : 0 < g i := Nat.sub_pos_of_lt (hlt _ _ (by omega) (by omega))
  have dne (i j k l : ℕ) (h : i+j+1 < 8 ∧ k+l+1 < 8 ∧ (i ≠ k ∨ j ≠ l)) :
      D a (j,i) ≠ D a (l,k) := by
    intro e
    have hj : (j,i) ∈ F 8 8 8 := by
      simp only [F,mem_filter,mem_product,mem_range]
      omega
    have hl : (l,k) ∈ F 8 8 8 := by
      simp only [F,mem_filter,mem_product,mem_range]
      omega
    have eq := V008.D_injOn hsid hmem hlt 8 8 hj hl e
    simp only [Prod.mk.injEq] at eq
    omega
  have ne (i j : ℕ) (h : i < 7 ∧ j < 7 ∧ i ≠ j) : g i ≠ g j :=
    dne i 0 j 0 (by omega)
  have he (i : ℕ) (h : i < 6) : g i + g (i+1) = D a (1,i) := by
    have := hlt i (i+1) (by omega) (by omega)
    have := hlt (i+1) (i+1+1) (by omega) (by omega)
    simp only [g,D]
    omega
  have ne₂ (i j : ℕ) (h : i < 6 ∧ j < 7) : g i + g (i+1) ≠ g j := by
    rw [he i h.1]
    exact dne i 1 j 0 (by omega)
  have ne₃ (i j : ℕ) (h : i < 6 ∧ j < 6 ∧ i ≠ j) :
      g i + g (i+1) ≠ g j + g (j+1) := by
    rw [he i h.1,he j h.2.1]
    exact dne i 1 j 1 (by omega)
  obtain ⟨hc,hs⟩ := rim_eq hlt (k := 1) (by decide)
  norm_num [V006.mOf,sum_range_succ,V008.bb_zero,h₂,hL] at hc hs
  have bounded (i : ℕ) (hi : i < 7) : g i ≤ 9 := by
    have hi' : (0,i) ∈ rim 8 1 := by
      simp only [rim,mem_insert,V006.idx,mem_filter,mem_product,mem_range]
      omega
    have hcard := card_erase_of_mem hi'
    have hsum := sum_erase_add _ (D a) hi'
    have hd := order_distinct hsid hmem hlt ((rim 8 1).erase (0,i))
      (fun z hz => rim_mem (by decide) z (mem_of_mem_erase hz))
    rw [hcard,hc] at hd
    change D a (0,i) ≤ 9
    omega
  have sums : g 0+g 6 = 3 ∧ g 1+g 5 = 10 ∧ g 2+g 4 = 14 ∧ g 3 = 5 := by
    have := hlt 0 1 (by decide) (by decide)
    have := hlt 1 2 (by decide) (by decide)
    have := hlt 2 3 (by decide) (by decide)
    have := hlt 3 4 (by decide) (by decide)
    have := hlt 4 5 (by decide) (by decide)
    have := hlt 5 6 (by decide) (by decide)
    have := hlt 6 7 (by decide) (by decide)
    norm_num [bb] at h₁ h₂ h₃
    unfold g
    norm_num
    omega
  obtain ⟨hx,hy,hz,hd⟩ := sums
  have cm := center_pair hz (bounded 2 (by decide)) (bounded 4 (by decide))
    (ne 2 4 (by decide)) (hd ▸ ne 2 3 (by decide)) (hd ▸ ne 4 3 (by decide))
  have fwd := smaller_gap (hg 0 (by decide)) (hg 6 (by decide)) (hg 1 (by decide)) hx hy cm hd
    (ne 1 0 (by decide)) (ne 1 6 (by decide)) (ne 5 2 (by decide)) (ne 5 4 (by decide))
    (ne₂ 0 3 (by decide)) (ne₃ 1 5 (by decide)) (ne₃ 1 3 (by decide))
  have rev := smaller_gap (hg 6 (by decide)) (hg 0 (by decide)) (hg 5 (by decide))
    (g := g 1) (c := g 4) (e := g 2) (by omega) (by omega) (by omega) hd
    (ne 5 6 (by decide)) (ne 5 0 (by decide)) (ne 1 4 (by decide)) (ne 1 2 (by decide))
    (by simpa only [add_comm] using ne₂ 5 3 (by decide))
    (by simpa only [add_comm] using ne₃ 4 0 (by decide))
    (by simpa only [add_comm] using ne₃ 4 2 (by decide))
  have := ne 1 5 (by decide)
  omega

private theorem short_le (m : ℕ) : short m ≤ f m := by
  by_cases hm : m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9
  · refine le_f (by simp; omega) ?_
    intro L hL
    obtain ⟨S,hsub,hcard,hsid,_⟩ := hL
    obtain ⟨a,hmem,hlt⟩ := exists_sorted hcard
    have hu := mem_range.mp (hsub (hmem (m-1) (by omega)))
    have h₀ := two_gaps hsid hmem hlt (by omega)
    have h₁ := rim_bound hsid hmem hlt (k := 1) (by omega)
    have h₂ := rim_bound hsid hmem hlt (k := 2) (by omega)
    have h₃ := rim_bound hsid hmem hlt (k := 3) (by omega)
    have he := mirror hlt ((m-1)/2) (by omega)
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num [V006.mOf,sum_range_succ,V008.bb_zero,short] at h₁ h₂ he hu ⊢
      omega
    · norm_num [V006.mOf,sum_range_succ,V008.bb_zero,short] at h₂ he hu ⊢
      omega
    · norm_num [V006.mOf,sum_range_succ,V008.bb_zero,short] at h₁ h₂ h₃ he hu ⊢
      by_contra! h
      exact eight_tight hsid hmem hlt (by omega) (by omega) (by omega) (by omega)
    · norm_num [V006.mOf,sum_range_succ,V008.bb_zero,short] at h₁ h₃ he hu ⊢
      omega
  · unfold short
    split_ifs <;> omega

private theorem proposal_le (m : ℕ) : proposal m ≤ f m := by
  rw [proposal]
  split
  · exact short_le m
  · exact certBound_le _ _ _

theorem valid : SqueezeBench.LowerBoundHolds SqueezeBench.Golomb.f record :=
  SqueezeBench.maxWith_valid V008.valid proposal_le

theorem improves : SqueezeBench.ImprovesLower SqueezeBench.Golomb.Lower.V008.record record :=
  SqueezeBench.maxWith_improves

theorem strict :
    SqueezeBench.StrictlyImprovesLower SqueezeBench.Golomb.nMin SqueezeBench.Golomb.Lower.V008.record record :=
  SqueezeBench.maxWith_strict (nMin := SqueezeBench.Golomb.nMin) (n₀ := 6)
    (by decide) (by decide +kernel)

end SqueezeBench.Golomb.Lower.V009
