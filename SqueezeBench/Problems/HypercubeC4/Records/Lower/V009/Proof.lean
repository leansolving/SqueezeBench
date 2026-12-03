import SqueezeBench.Problems.HypercubeC4.Records.Lower.V009.Def
import SqueezeBench.Problems.HypercubeC4.Records.Lower.V008.Proof

namespace SqueezeBench.HypercubeC4.Lower.V009

open Finset SimpleGraph
open SqueezeBench.HypercubeC4.Lower.V008 (pc sw mgraph mgraph_le
  mgraph_not_hasSquare_sw mgraph_two_mul_card_edges_sw)

-- Bit c of Mᵢ records the edge incident to vertex c in direction i.
def M0 : ℕ := 0x3c3fc3ffc33ff3f0cc3fffc330cccfffc30c3ff33ff3fccfcff03c3fc0cfff3c30f3f03cff0f00fcfc303fff0fffff0cffcf0ffff3cffff3c0f3cffcccf0f33f
def M1 : ℕ := 0xffaffa5fffa5f5a0ff5550ff5fffa5affa0faaff55f5ff5fa5a0ff50af5a50ff55f5aff5aa5a5afaffaf555a5a5aa5f5af5a55aaff55a5ff5affa5fff5aaff5
def M2 : ℕ := 0xffddccaaccddeeff55ee66ffbb9977aa33eedddd1111bb4477ffff11eebb55ffbb11ff33aaff55777777ee99ffaa99ee55bbff55ddbbaaeeeedd88bb66ffdd11
def M3 : ℕ := 0xa7a77e7e3d3d9797fbfb8e8e3e3eb9b9dfdfd2d2e1e1bbbbbcbc54545f5febebebebededf5f53e3e2d2de6e6c6c6f7f74545fafa7e7e6d6d7b7bb7b7bdbddede
def M4 : ℕ := 0xf3d5f3d5b6e3b6e37bf17bf1cfb7cfb7cd3fcd3feb4eeb4ef8eff8efbff4bff4e51ce51cffcbffcbdbefdbef3af43af4fabafaba5db15db16f5c6f5c73ef73ef
def M5 : ℕ := 0xf396495ff396495ffec4b57dfec4b57d3effe7713effe771534febab534febab1ffefad61ffefad6cbdfd53bcbdfd53bad69f59dad69f59d9ea77deb9ea77deb
def M6 : ℕ := 0xc96abeb13bc7bd6cc96abeb13bc7bd6c6df1a7deffbe54fb6df1a7deffbe54fbdee71febf539cff9dee71febf539cff9bf7ed567734fa2eebf7ed567734fa2ee
def M7 : ℕ := 0xfc7b3d6eceed6cbfa71fdbfef56b7ad7fc7b3d6eceed6cbfa71fdbfef56b7ad7efbe0fe7a2d6ff5371d83a94db5f6dbbefbe0fe7a2d6ff5371d83a94db5f6dbb
def M8 : ℕ := 0x5eedb7db4d7afbadb69fe97e7c7b76c7b2d77aaddebe97be9fa7f7ebadb09e545eedb7db4d7afbadb69fe97e7c7b76c7b2d77aaddebe97be9fa7f7ebadb09e54

def masks : Fin 9 → ℕ := ![M0, M1, M2, M3, M4, M5, M6, M7, M8]

theorem masks_sq : ∀ i j : Fin 9, i ≠ j → masks i &&& masks j &&& sw 9 j (masks i) &&& sw 9 i (masks j) = 0 := by
  decide +kernel

theorem masks_sym : ∀ i : Fin 9, sw 9 i (masks i) = masks i := by
  decide +kernel

theorem masks_count : ∑ i, pc (2 ^ 9) (masks i) = 2 * 1532 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  decide +kernel

-- Proved for an arbitrary certificate `M` and then instantiated, so the edge count is never a closed term (nanoda would count the edges by evaluation).
theorem le_f_nine_of (M : Fin 9 → ℕ) (hsym : ∀ i : Fin 9, sw 9 i (M i) = M i)
    (hsq : ∀ i j : Fin 9, i ≠ j → M i &&& M j &&& sw 9 j (M i) &&& sw 9 i (M j) = 0)
    (hc : ∑ i, pc (2 ^ 9) (M i) = 2 * 1532) : 1532 ≤ SqueezeBench.HypercubeC4.f 9 := by
  have h := mgraph_two_mul_card_edges_sw M hsym
  rw [hc] at h
  have h2 : #(mgraph M).edgeFinset = 1532 := by omega
  rw [← h2]
  exact HypercubeC4.le_f_of_not_hasSquare (by rw [HypercubeC4.nMin_eq]; omega) (mgraph_le M)
    (mgraph_not_hasSquare_sw M hsq)

theorem le_f_nine : 1532 ≤ SqueezeBench.HypercubeC4.f 9 := le_f_nine_of masks masks_sym masks_sq masks_count

theorem valid : SqueezeBench.LowerBoundHolds SqueezeBench.HypercubeC4.f record :=
  SqueezeBench.patch_valid SqueezeBench.HypercubeC4.Lower.V008.valid le_f_nine

theorem improves : SqueezeBench.ImprovesLower SqueezeBench.HypercubeC4.Lower.V008.record record :=
  SqueezeBench.patch_improves (by decide +kernel)

theorem strict :
    SqueezeBench.StrictlyImprovesLower SqueezeBench.HypercubeC4.nMin SqueezeBench.HypercubeC4.Lower.V008.record record :=
  SqueezeBench.patch_strict (by decide) (by decide +kernel)

end SqueezeBench.HypercubeC4.Lower.V009
