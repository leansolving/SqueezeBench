import SqueezeBench.Problems.Ramsey3.Records.Lower.V008.Def
import SqueezeBench.Problems.Ramsey3.Records.Lower.V007.Proof

/-! Record V008 for Ramsey3, lower direction: the three obligations.

Lifts V007's ordered point–line incidence graph (`Codenotti–Pudlák–Resta 2000`;
`Kostochka–Pudlák–Rödl 2010`; `Kocbek, arXiv:2507.09235`) from prime fields `ZMod p` to
arbitrary finite fields `GaloisField p e` of order `q = p ^ e`. Points are ordered by
`(gfFin x).val * q + (gfFin y).val` using an equivalence `gfFin : GaloisField p e ≃ Fin q`,
so the triangle-freeness and `≤ 2 q²` independence-number proofs carry over identically. -/

namespace SqueezeBench.Ramsey3.Lower.V008

open SqueezeBench SimpleGraph Finset
open SqueezeBench.Ramsey3.Lower.V005 (GoodOn Good goodOn_comap good_mono good_mono_m good_c5)

section IncidencePP

variable (p e : ℕ) [Fact (Nat.Prime p)] (he : 0 < e)

private noncomputable def gfFin : GaloisField p e ≃ Fin (p ^ e) := by
  haveI : Fintype (GaloisField p e) := Fintype.ofFinite _
  exact Fintype.equivFinOfCardEq (by
    simpa [Nat.card_eq_fintype_card] using GaloisField.card p e he.ne')

abbrev Flag := GaloisField p e × GaloisField p e × GaloisField p e

noncomputable def yc (f : Flag p e) : GaloisField p e := f.2.1 * f.1 + f.2.2

def line (f : Flag p e) : GaloisField p e × GaloisField p e := f.2

noncomputable def ptc (f : Flag p e) : ℕ :=
  (gfFin p e he f.1).val * p ^ e + (gfFin p e he (yc p e f)).val

noncomputable def onLine (f : Flag p e) (ℓ : GaloisField p e × GaloisField p e) : Prop :=
  ℓ.1 * f.1 + ℓ.2 = yc p e f

noncomputable def irel (f g : Flag p e) : Prop :=
  line p e f ≠ line p e g ∧ ptc p e he f < ptc p e he g ∧ onLine p e f (line p e g)

noncomputable def ig : SimpleGraph (Flag p e) := SimpleGraph.fromRel (irel p e he)

theorem ig_adj (f g : Flag p e) :
    (ig p e he).Adj f g ↔ f ≠ g ∧ (irel p e he f g ∨ irel p e he g f) :=
  SimpleGraph.fromRel_adj _ _ _

theorem ptc_inj {f g : Flag p e} (h : ptc p e he f = ptc p e he g) :
    f.1 = g.1 ∧ yc p e f = yc p e g := by
  unfold ptc at h
  have h1 := (gfFin p e he f.1).isLt
  have h2 := (gfFin p e he g.1).isLt
  have h3 := (gfFin p e he (yc p e f)).isLt
  have h4 := (gfFin p e he (yc p e g)).isLt
  have hx : (gfFin p e he f.1).val = (gfFin p e he g.1).val := by
    rcases Nat.lt_trichotomy (gfFin p e he f.1).val (gfFin p e he g.1).val with hlt | heq | hgt
    · nlinarith
    · exact heq
    · nlinarith
  have hy : (gfFin p e he (yc p e f)).val = (gfFin p e he (yc p e g)).val := by nlinarith
  exact ⟨(gfFin p e he).injective (Fin.ext hx), (gfFin p e he).injective (Fin.ext hy)⟩

theorem two_points {s b s' b' x y x' y' : GaloisField p e} (hne : (x, y) ≠ (x', y'))
    (h1 : s * x + b = y) (h2 : s' * x + b' = y) (h3 : s * x' + b = y') (h4 : s' * x' + b' = y') :
    (s, b) = (s', b') := by
  have hx : x ≠ x' := by
    rintro rfl
    exact hne (by rw [← h1, ← h3])
  have h5 : (s - s') * (x - x') = 0 := by linear_combination h1 - h2 - h3 + h4
  rcases mul_eq_zero.mp h5 with h | h
  · have hs : s = s' := sub_eq_zero.mp h
    subst hs
    have hb : b = b' := by linear_combination h1 - h2
    rw [hb]
  · exact absurd (sub_eq_zero.mp h) hx

theorem onLine_self (f : Flag p e) : onLine p e f (line p e f) := rfl

theorem no_triangle {f g h : Flag p e}
    (hfg : irel p e he f g) (hfh : irel p e he f h) (hgh : irel p e he g h) : False := by
  obtain ⟨_, pfg, ofg⟩ := hfg
  obtain ⟨_, _, ofh⟩ := hfh
  obtain ⟨lgh, _, ogh⟩ := hgh
  apply lgh
  have hne : (f.1, yc p e f) ≠ (g.1, yc p e g) := by
    intro h
    have e : ptc p e he f = ptc p e he g := by
      unfold ptc; rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
    omega
  exact two_points p e hne ofg ofh (onLine_self p e g) ogh

theorem ig_cliqueFree : (ig p e he).CliqueFree 3 := by
  classical
  intro S hS
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS.card_eq
  have h1 := ((ig_adj p e he a b).mp (hS.isClique (by simp) (by simp) hab)).2
  have h2 := ((ig_adj p e he a c).mp (hS.isClique (by simp) (by simp) hac)).2
  have h3 := ((ig_adj p e he b c).mp (hS.isClique (by simp) (by simp) hbc)).2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact no_triangle p e he h1 h2 h3
  · exact no_triangle p e he h2 h1 h3
  · have := h1.2.1; have := h2.2.1; have := h3.2.1; omega
  · exact no_triangle p e he h2 h3 h1
  · exact no_triangle p e he h1 h3 h2
  · have := h1.2.1; have := h2.2.1; have := h3.2.1; omega
  · exact no_triangle p e he h3 h1 h2
  · exact no_triangle p e he h3 h2 h1

theorem ig_indep_card_le {I : Finset (Flag p e)}
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ (ig p e he).Adj x y) :
    I.card ≤ p ^ e * p ^ e + p ^ e * p ^ e := by
  classical
  haveI : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hcardF : Fintype.card (GaloisField p e) = p ^ e := by
    simpa [Nat.card_eq_fintype_card] using GaloisField.card p e he.ne'
  let top : Flag p e → Prop := fun f => ∀ g ∈ I, line p e g = line p e f → ptc p e he g ≤ ptc p e he f
  have hsplit := Finset.card_filter_add_card_filter_not (s := I) top
  have hA : (I.filter top).card ≤ p ^ e * p ^ e := by
    have hmaps : ∀ f ∈ I.filter top, line p e f ∈ (Finset.univ : Finset (GaloisField p e × GaloisField p e)) :=
      fun _ _ => Finset.mem_univ _
    have hinj : Set.InjOn (line p e) ↑(I.filter top) := by
      intro f hf g hg hfg
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hf hg
      have h1 := hf.2 g hg.1 hfg.symm
      have h2 := hg.2 f hf.1 hfg
      obtain ⟨hx, -⟩ := ptc_inj p e he (le_antisymm h2 h1)
      exact Prod.ext hx hfg
    calc (I.filter top).card
        ≤ (Finset.univ : Finset (GaloisField p e × GaloisField p e)).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ = p ^ e * p ^ e := by rw [Finset.card_univ, Fintype.card_prod, hcardF]
  have hB : (I.filter (fun f => ¬ top f)).card ≤ p ^ e * p ^ e := by
    have hmaps : ∀ f ∈ I.filter (fun f => ¬ top f),
        (f.1, yc p e f) ∈ (Finset.univ : Finset (GaloisField p e × GaloisField p e)) :=
      fun _ _ => Finset.mem_univ _
    have hinj : Set.InjOn (fun f : Flag p e => (f.1, yc p e f)) ↑(I.filter (fun f => ¬ top f)) := by
      intro f hf g hg hfg
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hf hg
      simp only [Prod.mk.injEq] at hfg
      by_contra hne
      have hl : line p e f ≠ line p e g := fun h => hne (Prod.ext hfg.1 h)
      have : ∃ f' ∈ I, line p e f' = line p e f ∧ ptc p e he f < ptc p e he f' := by
        by_contra hcon; push Not at hcon
        exact hf.2 (fun g' hg' hl' => hcon g' hg' hl')
      obtain ⟨f', hf', hlf', hpf'⟩ := this
      apply hI g hg.1 f' hf'
      rw [ig_adj]
      refine ⟨fun h => ?_, Or.inl ⟨?_, ?_, ?_⟩⟩
      · rw [h] at hfg
        have e : ptc p e he f = ptc p e he f' := by unfold ptc; rw [hfg.1, hfg.2]
        omega
      · rw [hlf']; exact fun h => hl h.symm
      · have : ptc p e he g = ptc p e he f := by unfold ptc; rw [hfg.1, hfg.2]
        omega
      · rw [hlf']
        show (line p e f).1 * g.1 + (line p e f).2 = yc p e g
        rw [← hfg.2, ← hfg.1]
        exact onLine_self p e f
    calc (I.filter (fun f => ¬ top f)).card
        ≤ (Finset.univ : Finset (GaloisField p e × GaloisField p e)).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ = p ^ e * p ^ e := by rw [Finset.card_univ, Fintype.card_prod, hcardF]
  omega

include he in
theorem good_inc : Good (p ^ e * (p ^ e * p ^ e)) (p ^ e * p ^ e + p ^ e * p ^ e) := by
  classical
  haveI : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hcardF : Fintype.card (GaloisField p e) = p ^ e := by
    simpa [Nat.card_eq_fintype_card] using GaloisField.card p e he.ne'
  have hcard : Fintype.card (Flag p e) = p ^ e * (p ^ e * p ^ e) := by
    simp only [Flag, Fintype.card_prod, hcardF]
  exact ⟨_, goodOn_comap ⟨ig_cliqueFree p e he, fun T hT => ig_indep_card_le p e he hT⟩
    (Fintype.equivFinOfCardEq hcard).symm.toEmbedding⟩

end IncidencePP

private theorem stripFactorAux_eq (p fuel n e : ℕ) :
    n * p ^ e = (stripFactorAux p fuel n e).1 * p ^ (stripFactorAux p fuel n e).2 := by
  induction fuel generalizing n e with
  | zero => simp [stripFactorAux]
  | succ fuel ih =>
    simp only [stripFactorAux]
    split_ifs with h
    · have hih := ih (n / p) (e + 1)
      have hdiv : (n / p) * p = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2.2)
      calc n * p ^ e = (n / p) * p * p ^ e := by rw [hdiv]
        _ = (n / p) * p ^ (e + 1) := by rw [pow_succ]; ring
        _ = _ := hih
    · rfl

theorem isPrimePow_spec {n p e : ℕ} (h : isPrimePow n = some (p, e)) :
    Nat.Prime p ∧ 0 < e ∧ n = p ^ e := by
  unfold isPrimePow at h
  by_cases hlt : n < 2
  · rw [if_pos hlt] at h; cases h
  · rw [if_neg hlt] at h
    dsimp only at h
    by_cases hp : SqueezeBench.Ramsey3.Lower.V007.isPrime (minDiv n) = true
    · rw [if_pos hp] at h
      by_cases hr : (stripFactorAux (minDiv n) n n 0).1 = 1 ∧ 0 < (stripFactorAux (minDiv n) n n 0).2
      · rw [if_pos hr] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hprime : Nat.Prime (minDiv n) := SqueezeBench.Ramsey3.Lower.V007.isPrime_prime hp
        have heq := stripFactorAux_eq (minDiv n) n n 0
        simp only [pow_zero, mul_one, hr.1, one_mul] at heq
        exact ⟨hprime, hr.2, heq⟩
      · rw [if_neg hr] at h; cases h
    · rw [if_neg hp] at h; cases h

theorem ppBelowAux_le (f t : ℕ) : ppBelowAux f t ≤ t := by
  induction f generalizing t with
  | zero => simp [ppBelowAux]
  | succ f ih =>
    simp only [ppBelowAux]
    split_ifs
    · exact le_refl _
    · exact (ih (t - 1)).trans (Nat.sub_le _ _)

theorem ppBelowAux_spec (f t : ℕ) :
    ppBelowAux f t = 0 ∨ (isPrimePow (ppBelowAux f t)).isSome = true := by
  induction f generalizing t with
  | zero => simp [ppBelowAux]
  | succ f ih =>
    simp only [ppBelowAux]
    split_ifs with h
    · exact Or.inr h
    · exact ih (t - 1)

theorem incPP_spec (m : ℕ) : incPP m = 0 ∨
    ∃ p e, Nat.Prime p ∧ 0 < e ∧ incPP m = p ^ e * (p ^ e * p ^ e) ∧
      p ^ e * p ^ e + p ^ e * p ^ e ≤ m := by
  unfold incPP
  rcases ppBelowAux_spec (SqueezeBench.Ramsey3.Lower.V007.isqrt (m / 2))
      (SqueezeBench.Ramsey3.Lower.V007.isqrt (m / 2)) with h | h
  · left; unfold ppBelow; rw [h]
  · right
    cases hopt : isPrimePow (ppBelow (SqueezeBench.Ramsey3.Lower.V007.isqrt (m / 2))) with
    | none => unfold ppBelow at hopt; rw [hopt] at h; exact Bool.noConfusion h
    | some pe =>
      obtain ⟨hp, he, hq⟩ := isPrimePow_spec hopt
      refine ⟨pe.1, pe.2, hp, he, ?_, ?_⟩
      · rw [← hq]
      · rw [← hq]
        have h1 : ppBelow (SqueezeBench.Ramsey3.Lower.V007.isqrt (m / 2))
            ≤ SqueezeBench.Ramsey3.Lower.V007.isqrt (m / 2) := ppBelowAux_le _ _
        have h2 := SqueezeBench.Ramsey3.Lower.V007.isqrt_le (m / 2)
        have h3 := Nat.mul_le_mul h1 h1
        omega

theorem good_incPP (m : ℕ) : Good (incPP m) m := by
  rcases incPP_spec m with h | ⟨p, e, hp, he, hval, hle⟩
  · rw [h]
    exact good_mono_m (Nat.zero_le m) (by simpa using good_c5 0)
  · rw [hval]
    haveI := Fact.mk hp
    exact good_mono_m hle (good_inc p e he)

theorem le_of_forces {k N : ℕ} (hk : nMin ≤ k) (h : Ramsey.Forces N 3 k) :
    incPP (k - 1) + 1 ≤ N := by
  by_contra hcon
  obtain ⟨G, hG3, hGi⟩ := good_mono (show N ≤ incPP (k - 1) by omega) (good_incPP (k - 1))
  rcases h G with ⟨S, hS⟩ | ⟨T, hT⟩
  · exact hG3 S hS
  · have hc := hGi T (SqueezeBench.Ramsey3.Lower.V005.indep_of_isClique_compl hT.isClique)
    rw [hT.card_eq] at hc
    have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ nMin) hk
    omega

theorem v_valid : SqueezeBench.LowerBoundHolds SqueezeBench.Ramsey3.f v :=
  pin_lowerBoundHolds fun _ hk => le_f hk fun _ h => le_of_forces hk h

theorem valid : SqueezeBench.LowerBoundHolds SqueezeBench.Ramsey3.f record :=
  SqueezeBench.maxWith_valid SqueezeBench.Ramsey3.Lower.V007.valid v_valid

theorem improves : SqueezeBench.ImprovesLower SqueezeBench.Ramsey3.Lower.V007.record record :=
  SqueezeBench.maxWith_improves

theorem strict :
    SqueezeBench.StrictlyImprovesLower SqueezeBench.Ramsey3.nMin SqueezeBench.Ramsey3.Lower.V007.record record :=
  SqueezeBench.maxWith_strict (nMin := SqueezeBench.Ramsey3.nMin) (n₀ := 1459) (by decide)
    (by decide +kernel)

end SqueezeBench.Ramsey3.Lower.V008
