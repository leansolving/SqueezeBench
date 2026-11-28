import SqueezeBench.Problems.ExGirthFive.Records.Lower.V012.Def
import SqueezeBench.Problems.ExGirthFive.Records.Lower.V011.Proof

namespace SqueezeBench.ExGirthFive.Lower.V012

open Finset SimpleGraph
open V011 (HV HE HS)

private def leafAdj {V : Type*} (G : SimpleGraph V) (root : V) : Option V → Option V → Prop
  | some a, some b => G.Adj a b
  | none, some b => b = root
  | some a, none => a = root
  | none, none => False

/-- Attach one new vertex by a single edge to `root`. -/
private def addLeaf {V : Type*} (G : SimpleGraph V) (root : V) : SimpleGraph (Option V) where
  Adj := leafAdj G root
  symm := ⟨by
    intro a b h
    cases a <;> cases b <;> first | exact h | exact G.adj_symm h⟩
  loopless := ⟨by
    intro a h
    cases a with
    | none => exact h
    | some a => exact G.ne_of_adj h rfl⟩

private theorem leaf_neighbor {V : Type*} {G : SimpleGraph V} {root : V} {v : Option V}
    (h : (addLeaf G root).Adj none v) : v = some root := by
  cases v with
  | none => exact False.elim h
  | some v => exact congrArg some h

private theorem leaf_cliqueFree {V : Type*} {G : SimpleGraph V} {root : V}
    (hG : G.CliqueFree 3) : (addLeaf G root).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
  rcases Option.eq_none_or_eq_some a with rfl | ⟨a, rfl⟩
  · exact (addLeaf G root).ne_of_adj hbc ((leaf_neighbor hab).trans (leaf_neighbor hac).symm)
  rcases Option.eq_none_or_eq_some b with rfl | ⟨b, rfl⟩
  · exact (addLeaf G root).ne_of_adj hac
      ((leaf_neighbor ((addLeaf G root).adj_symm hab)).trans (leaf_neighbor hbc).symm)
  rcases Option.eq_none_or_eq_some c with rfl | ⟨c, rfl⟩
  · exact (addLeaf G root).ne_of_adj hab
      ((leaf_neighbor ((addLeaf G root).adj_symm hac)).trans (leaf_neighbor ((addLeaf G root).adj_symm hbc)).symm)
  exact hG _ (is3Clique_iff.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩)

private theorem leaf_noTwo {V : Type*} {G : SimpleGraph V} {root : V}
    (hG : NoTwoCommonNeighbours G) : NoTwoCommonNeighbours (addLeaf G root) := by
  intro a b c d hab hcd hac hbc had hbd
  rcases Option.eq_none_or_eq_some a with rfl | ⟨a, rfl⟩
  · exact hcd ((leaf_neighbor hac).trans (leaf_neighbor had).symm)
  rcases Option.eq_none_or_eq_some b with rfl | ⟨b, rfl⟩
  · exact hcd ((leaf_neighbor hbc).trans (leaf_neighbor hbd).symm)
  rcases Option.eq_none_or_eq_some c with rfl | ⟨c, rfl⟩
  · exact hab ((leaf_neighbor ((addLeaf G root).adj_symm hac)).trans (leaf_neighbor ((addLeaf G root).adj_symm hbc)).symm)
  rcases Option.eq_none_or_eq_some d with rfl | ⟨d, rfl⟩
  · exact hab ((leaf_neighbor ((addLeaf G root).adj_symm had)).trans (leaf_neighbor ((addLeaf G root).adj_symm hbd)).symm)
  exact hG a b c d (fun h => hab (congrArg some h)) (fun h => hcd (congrArg some h)) hac hbc had hbd

private def root : HV := (false, 0, 0)

private def edges : Option HE → Sym2 (Option HV)
  | none => s(none, some root)
  | some e => Sym2.map some s((V011.edgeOf e).1, (V011.edgeOf e).2)

private theorem edges_injective : Function.Injective edges := by
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => simp [edges, Sym2.map_mk, Sym2.eq_iff] at h
  | some i =>
    cases j with
    | none => simp [edges, Sym2.map_mk, Sym2.eq_iff] at h
    | some j =>
      have hsome : Function.Injective (some : HV → Option HV) := fun _ _ eq => Option.some.inj eq
      have h' : s((V011.edgeOf i).1, (V011.edgeOf i).2) = s((V011.edgeOf j).1, (V011.edgeOf j).2) :=
        (Sym2.map.injective hsome) h
      rw [Sym2.eq_iff] at h'
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact congrArg some (V011.edgeOf_inj (Prod.ext h1 h2))
      · have hi := V011.edgeOf_sorted i
        have hj := V011.edgeOf_sorted j
        rw [h1, h2] at hi
        omega

private theorem edges_mem (i : Option HE) : edges i ∈ (addLeaf HS root).edgeSet := by
  cases i with
  | none => exact rfl
  | some i => exact V011.edgeOf_adj i

private theorem witness_bound : 176 ≤ f 51 := by
  have hV : Fintype.card (Option HV) ≤ 51 := by
    simp [HV, Fintype.card_prod, ZMod.card]
  have h := V008.transport_le (addLeaf HS root) (leaf_cliqueFree V011.HS_cliqueFree)
    (leaf_noTwo V011.HS_noTwo) (n := 51) (by decide) hV edges edges_injective edges_mem
  simpa [V011.card_HE] using h

theorem valid : SqueezeBench.LowerBoundHolds SqueezeBench.ExGirthFive.f record :=
  SqueezeBench.patch_valid SqueezeBench.ExGirthFive.Lower.V011.valid witness_bound

theorem improves : SqueezeBench.ImprovesLower SqueezeBench.ExGirthFive.Lower.V011.record record :=
  SqueezeBench.patch_improves (by decide +kernel)

theorem strict :
    SqueezeBench.StrictlyImprovesLower SqueezeBench.ExGirthFive.nMin SqueezeBench.ExGirthFive.Lower.V011.record record :=
  SqueezeBench.patch_strict (by decide) (by decide +kernel)

end SqueezeBench.ExGirthFive.Lower.V012
