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

/-! The masks for dimension eleven are generated from Wang's weighted-cube construction. -/

def Q11M0 : ℕ := 0xc0033ffc3ffc3ffc3ffc3ffc3ffcc0033ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffcc0033ffc3ffc3ffc3ffcc0033ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffcc0033ffc3ffcc0033ffc3ffc3ffc3ffc3ffcc003c0033ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffcc003c0033ffc3ffc3ffc3ffc3ffcc0033ffc3ffcc0033ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffcc0033ffc3ffc3ffc3ffcc0033ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3ffcc0033ffc3ffc3ffc3ffc3ffc3ffcc003
def Q11M1 : ℕ := 0x5a0fa5ffa5ffa5ffa5ffa5ffa5f05a0fa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5f05a0fa5ffa5ffa5ffa5f05a0fa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5f05a0fa5ffa5f05a0fa5ffa5ffa5ffa5ffa5f05a005a0fa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5f05a005a0fa5ffa5ffa5ffa5ffa5f05a0fa5ffa5f05a0fa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5f05a0fa5ffa5ffa5ffa5f05a0fa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5ffa5f05a0fa5ffa5ffa5ffa5ffa5ffa5f05a0
def Q11M2 : ℕ := 0x2244ddbbddbbddbbddbbddbbddbb2244ddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbb2244ddbbddbbddbbddbb2244ddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbb2244ddbbddbb2244ddbbddbbddbbddbbddbb22442244ddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbb22442244ddbbddbbddbbddbbddbb2244ddbbddbb2244ddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbb2244ddbbddbbddbbddbb2244ddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbbddbb2244ddbbddbbddbbddbbddbbddbb2244
def Q11M3 : ℕ := 0x1818e7e7e7e7e7e7e7e7e7e7e7e71818e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e71818e7e7e7e7e7e7e7e71818e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e71818e7e7e7e71818e7e7e7e7e7e7e7e7e7e718181818e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e718181818e7e7e7e7e7e7e7e7e7e71818e7e7e7e71818e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e71818e7e7e7e7e7e7e7e71818e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e71818e7e7e7e7e7e7e7e7e7e7e7e71818
def Q11M4 : ℕ := 0xffffffff6996699696699669ffffffff6996699696699669966996696996699696699669966996699669966996699669ffffffff6996699696699669ffffffff6996699696699669966996696996699696699669ffffffffffffffff6996699696699669ffffffffffffffff69966996699669966996699669966996699669969669966996699669966996699669966996699669ffffffffffffffff6996699696699669ffffffffffffffff6996699696699669699669966996699696699669ffffffff6996699696699669ffffffff6996699669966996699669966996699696699669699669966996699696699669ffffffff6996699696699669ffffffff
def Q11M5 : ℕ := 0xffff9669ffff96696996ffff6996ffff69966996699669969669966996699669699696696996966969969669699696699669ffff9669ffffffff6996ffff699696699669966996696996699669966996ffff6996ffff69969669ffff9669ffff6996ffff6996ffffffff9669ffff966996696996966969969669699696696996966969969669699696696996966969966996ffff6996ffffffff9669ffff9669ffff6996ffff69969669ffff9669ffff966996699669966969966996699669969669ffff9669ffffffff6996ffff69966996966969969669699696696996966969966996699669969669966996699669ffff9669ffff96696996ffff6996ffff
def Q11M6 : ℕ := 0xffff69969669ffffffff69969669ffff69966996699669966996699669966996699696699669699669969669966969966996ffffffff96696996ffffffff9669966996699669966996699669966996696996ffffffff96696996ffffffff9669ffff69969669ffffffff69969669ffff6996966996696996699696699669699696696996699696699669699669969669ffff69969669ffffffff69969669ffff6996ffffffff96696996ffffffff9669699669966996699669966996699669966996ffffffff96696996ffffffff96699669699669969669966969966996966996699669966996699669966996699669ffff69969669ffffffff69969669ffff
def Q11M7 : ℕ := 0xffff966996699669966969969669ffffffff966996699669966969969669ffff6996ffff6996699696696996ffff69966996ffff6996699696696996ffff699669966996ffff69966996ffff6996966969966996ffff69966996ffff69969669966996699669ffffffff966969969669966996699669ffffffff966969969669699696696996ffffffff699669966996699696696996ffffffff69966996699669969669ffff96699669ffff9669966969969669ffff96699669ffff966996699669ffff9669699696699669ffff96699669ffff9669699696699669ffff9669ffff699696696996699669966996ffffffff699696696996699669966996ffff
def Q11M8 : ℕ := 0xffff699696699669966969966996ffff9669ffff9669966969969669ffff9669ffff699696699669966969966996ffff9669ffff9669966969969669ffff9669699669966996ffffffff69969669699669966996ffff96699669ffff69969669699669966996ffffffff69969669699669966996ffff96699669ffff6996966969969669ffff69966996ffff96699669966969969669ffffffff96699669966969969669ffff69966996ffff96699669966969969669ffffffff9669966996696996ffff6996966969966996ffff6996ffff966996696996699669969669ffff6996ffff6996966969966996ffff6996ffff966996696996699669969669ffff
def Q11M9 : ℕ := 0xffff966969966996699696699669ffff96699669ffff69966996ffff96696996966969966996ffffffff6996966996699669ffff6996966969966996ffff9669ffff966969966996699696699669ffff96699669ffff69966996ffff96696996966969966996ffffffff6996966996699669ffff6996966969966996ffff96696996ffff9669966969969669ffff6996699669969669ffffffff96699669699696696996ffff96699669ffff69966996ffff699669969669966996696996ffff6996ffff9669966969969669ffff6996699669969669ffffffff96699669699696696996ffff96699669ffff69966996ffff699669969669966996696996ffff
def Q11M10 : ℕ := 0xffff699669966996699696696996ffff966996696996ffffffff69966996966996696996ffff69966996ffff699669966996ffff9669699696699669ffff69969669ffff6996699696696996ffff966996699669ffff96699669ffff96696996699696699669ffffffff966969966996ffff966969969669966996699669ffffffff699669966996699696696996ffff966996696996ffffffff69966996966996696996ffff69966996ffff699669966996ffff9669699696699669ffff69969669ffff6996699696696996ffff966996699669ffff96699669ffff96696996699696699669ffffffff966969966996ffff966969969669966996699669ffff

def masksEleven : Fin 11 → ℕ :=
  ![Q11M0, Q11M1, Q11M2, Q11M3, Q11M4, Q11M5, Q11M6, Q11M7, Q11M8, Q11M9, Q11M10]

theorem masks_eleven_sym : ∀ i : Fin 11, sw 11 i (masksEleven i) = masksEleven i := by
  decide +kernel

theorem masks_eleven_sq :
    ∀ i j : Fin 11, i ≠ j →
      masksEleven i &&& masksEleven j &&& sw 11 j (masksEleven i) &&& sw 11 i (masksEleven j) = 0 := by
  decide +kernel

theorem masks_eleven_count : ∑ i, pc (2 ^ 11) (masksEleven i) = 2 * 7296 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_eight]
  decide +kernel

-- The abstract graph argument keeps finite graph enumeration out of the kernel.
theorem le_f_of_masks {n bound : ℕ} (hn : HypercubeC4.nMin ≤ n) (M : Fin n → ℕ)
    (hsym : ∀ i : Fin n, sw n i (M i) = M i)
    (hsq : ∀ i j : Fin n, i ≠ j → M i &&& M j &&& sw n j (M i) &&& sw n i (M j) = 0)
    (hc : ∑ i, pc (2 ^ n) (M i) = 2 * bound) : bound ≤ HypercubeC4.f n := by
  have h := mgraph_two_mul_card_edges_sw M hsym
  rw [hc] at h
  have hcard : #(mgraph M).edgeFinset = bound := by omega
  rw [← hcard]
  exact HypercubeC4.le_f_of_not_hasSquare hn (mgraph_le M) (mgraph_not_hasSquare_sw M hsq)

theorem le_f_nine : 1532 ≤ HypercubeC4.f 9 :=
  le_f_of_masks (by decide) masks masks_sym masks_sq masks_count

theorem le_f_eleven : 7296 ≤ HypercubeC4.f 11 :=
  le_f_of_masks (by decide) masksEleven masks_eleven_sym masks_eleven_sq masks_eleven_count

theorem valid : SqueezeBench.LowerBoundHolds SqueezeBench.HypercubeC4.f record :=
  SqueezeBench.patch_valid
    (SqueezeBench.patch_valid SqueezeBench.HypercubeC4.Lower.V008.valid le_f_nine) le_f_eleven

theorem improves : SqueezeBench.ImprovesLower SqueezeBench.HypercubeC4.Lower.V008.record record := by
  have h₉ : SqueezeBench.ImprovesLower SqueezeBench.HypercubeC4.Lower.V008.record recordAtNine :=
    SqueezeBench.patch_improves (by decide +kernel)
  have h₁₁ : SqueezeBench.ImprovesLower recordAtNine record :=
    SqueezeBench.patch_improves (by decide +kernel)
  intro n
  exact le_trans (h₉ n) (h₁₁ n)

theorem strict :
    SqueezeBench.StrictlyImprovesLower SqueezeBench.HypercubeC4.nMin SqueezeBench.HypercubeC4.Lower.V008.record record :=
  ⟨11, by decide, by decide +kernel⟩

end SqueezeBench.HypercubeC4.Lower.V009
