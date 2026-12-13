import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/- Matrix data: class 1 of Ali Uyar's December 2026 order-23 verification,
https://github.com/aliuyar1234/verified-math-bounds/blob/main/179-hadamard-maximal-det-23/designs_r2.txt.
Column pivoting and exact triangular certificates are generated independently. -/
open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Order-23 Sign-Matrix Normalized Determinant Witness Floor (max_{M ∈ {±1}^{23×23}} |det M| / 2²² ≥ C) (`hadamard-order23-normalized-det-floor`):
    Certified lower bound C such that some 23×23 {±1}-matrix achieves |det M| ≥ C · 2²². -/
def HadamardOrder23NormalizedDetFloor (C : ℝ) : Prop :=
  0 < C ∧
  ∃ M : Matrix (Fin 23) (Fin 23) ℤ,
    (∀ i j : Fin 23, M i j = 1 ∨ M i j = -1) ∧
    C * ((2 : ℝ) ^ 22) ≤ ((|Matrix.det M| : ℤ) : ℝ)

end SharpBounds

namespace SharpBounds
private abbrev Mat := Matrix (Fin 23) (Fin 23) ℤ
private def mask : Array ℕ := #[0,5862658,5331540,4902264,8130001,3202248,1526881,3086156,630693,1921468,3920657,506322,2701435,6657074,4404377,6443495,7240352,8102116,7539626,6199311,5550953,6678797,5096139]
private def A : Mat := fun i j => if (mask[i.val]!).testBit j.val then 1 else -1
private def dataL : Array (Array ℤ) := #[
  #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-2,1,1,-1,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-2,1,1,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,1,-1,1,1,-2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-2,3,-1,2,2,-1,-1,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-2,3,-1,-6,2,-1,7,2,-6,8,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-14,9,5,-6,-6,9,9,-2,-2,8,8,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-22,13,7,-11,-11,14,16,-2,-4,14,14,2,0,0,0,0,0,0,0,0,0,0,0],
  #[-22,14,8,-11,-11,15,15,-2,-2,14,14,2,2,0,0,0,0,0,0,0,0,0,0],
  #[196,-129,-67,4,98,-61,-155,146,146,-82,-82,42,136,94,0,0,0,0,0,0,0,0,0],
  #[280,-191,-89,46,46,-161,-161,222,222,-144,-144,154,154,94,94,0,0,0,0,0,0,0,0],
  #[610,-77,522,1532,-578,-87,-1142,-496,559,-1218,-163,-192,-192,-172,883,1055,0,0,0,0,0,0,0],
  #[455,138,462,1077,22,-77,-1132,-325,308,-867,-234,-541,92,-111,522,844,211,0,0,0,0,0,0],
  #[-155,215,-60,-244,389,221,-201,-40,-40,140,140,-349,284,61,-361,-211,0,211,0,0,0,0,0],
  #[-15,436,634,623,-10,35,-598,-351,282,-565,68,-483,150,-103,530,422,-211,422,422,0,0,0,0],
  #[-5310,3479,776,-164,6166,574,-2591,447,-2718,-404,2761,-5136,1194,1729,-1436,-1055,2110,5275,2110,3165,0,0,0],
  #[-1465,1086,1434,219,1274,-239,-239,-732,-732,-181,-181,-964,-964,631,631,0,0,1055,1055,1055,1055,0,0],
  #[-2985,254,1676,331,3496,424,-2741,1047,-2118,-2504,661,-3066,99,3979,814,2110,2110,2110,2110,0,0,3165,0],
  #[-1530,1217,2423,1723,1723,-1283,-1283,-354,-354,-1082,-1082,-1158,-1158,1732,1732,1055,1055,1055,1055,1055,1055,1055,1055]]
private def L : Mat := fun i j => (dataL[i.val]!)[j.val]!
private def dataU : Array (Array ℤ) := #[
  #[-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1],
  #[0,2,0,0,0,0,0,0,2,0,2,0,2,2,2,0,2,0,0,2,2,0,2],
  #[0,0,2,0,2,0,2,0,0,2,0,2,2,0,2,0,2,0,0,0,2,0,2],
  #[0,0,0,2,2,2,2,0,2,0,2,2,0,0,2,2,0,2,0,2,0,0,2],
  #[0,0,0,0,4,0,4,0,4,0,4,4,2,0,4,0,2,0,0,4,4,0,6],
  #[0,0,0,0,0,-4,4,4,0,0,4,4,6,0,4,0,2,-4,0,0,8,4,2],
  #[0,0,0,0,0,0,4,0,0,0,4,4,4,0,6,0,4,0,0,0,6,0,2],
  #[0,0,0,0,0,0,0,-4,8,0,4,-4,-2,0,-4,-4,2,4,4,8,-4,0,2],
  #[0,0,0,0,0,0,0,0,16,0,12,0,4,0,-2,0,4,0,0,16,-2,0,6],
  #[0,0,0,0,0,0,0,0,0,-16,-4,-16,4,0,14,-32,20,0,32,0,30,0,-10],
  #[0,0,0,0,0,0,0,0,0,0,4,0,52,0,66,0,52,0,0,0,66,0,-14],
  #[0,0,0,0,0,0,0,0,0,0,0,-4,86,0,104,0,90,8,8,-4,104,0,-34],
  #[0,0,0,0,0,0,0,0,0,0,0,0,94,0,102,0,94,0,0,0,102,0,-36],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,-188,-1430,0,-188,-376,0,188,-1242,376,-286],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2110,0,0,0,0,0,-2110,0,-422],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2110,-4220,2110,-8440,-2110,-6330,-2110,5486],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-4220,0,-6330,0,-4220,0,5486],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2110,0,2110,2110,2110,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-6330,0,0,0,4642],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31650,31650,31650,33338],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10550,0,15192],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,31650,33338],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28274]]
private def U : Mat := fun i j => (dataU[i.val]!)[j.val]!

private theorem row0 : ∀ j : Fin 23, (L*A) 0 j=U 0 j := by decide
private theorem row1 : ∀ j : Fin 23, (L*A) 1 j=U 1 j := by decide
private theorem row2 : ∀ j : Fin 23, (L*A) 2 j=U 2 j := by decide
private theorem row3 : ∀ j : Fin 23, (L*A) 3 j=U 3 j := by decide
private theorem row4 : ∀ j : Fin 23, (L*A) 4 j=U 4 j := by decide
private theorem row5 : ∀ j : Fin 23, (L*A) 5 j=U 5 j := by decide
private theorem row6 : ∀ j : Fin 23, (L*A) 6 j=U 6 j := by decide
private theorem row7 : ∀ j : Fin 23, (L*A) 7 j=U 7 j := by decide
private theorem row8 : ∀ j : Fin 23, (L*A) 8 j=U 8 j := by decide
private theorem row9 : ∀ j : Fin 23, (L*A) 9 j=U 9 j := by decide
private theorem row10 : ∀ j : Fin 23, (L*A) 10 j=U 10 j := by decide
private theorem row11 : ∀ j : Fin 23, (L*A) 11 j=U 11 j := by decide
private theorem row12 : ∀ j : Fin 23, (L*A) 12 j=U 12 j := by decide
private theorem row13 : ∀ j : Fin 23, (L*A) 13 j=U 13 j := by decide
private theorem row14 : ∀ j : Fin 23, (L*A) 14 j=U 14 j := by decide
private theorem row15 : ∀ j : Fin 23, (L*A) 15 j=U 15 j := by decide
private theorem row16 : ∀ j : Fin 23, (L*A) 16 j=U 16 j := by decide
private theorem row17 : ∀ j : Fin 23, (L*A) 17 j=U 17 j := by decide
private theorem row18 : ∀ j : Fin 23, (L*A) 18 j=U 18 j := by decide
private theorem row19 : ∀ j : Fin 23, (L*A) 19 j=U 19 j := by decide
private theorem row20 : ∀ j : Fin 23, (L*A) 20 j=U 20 j := by decide
private theorem row21 : ∀ j : Fin 23, (L*A) 21 j=U 21 j := by decide
private theorem row22 : ∀ j : Fin 23, (L*A) 22 j=U 22 j := by decide
private theorem lu : L*A=U := by
  apply Matrix.ext
  intro i
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
private theorem detL : L.det=(3999151240595180619507763200000:ℤ) := by
  have hl : ∀ i j : Fin 23, i < j → L i j=0 := by intro i; fin_cases i <;> decide
  rw [Matrix.det_of_isLowerTriangular L (fun i j hij => hl i j hij)]
  decide
private theorem detU : U.det=(11115430101967320203522457277248307200000000000:ℤ) := by
  have hu : ∀ i j : Fin 23, j < i → U i j=0 := by intro i; fin_cases i <;> decide
  rw [Matrix.det_of_isUpperTriangular (M:=U) (fun i j hij => hu i j hij)]
  decide
private theorem certDet : A.det=(2779447296000000:ℤ) := by
  have h := congrArg Matrix.det lu
  rw [Matrix.det_mul,detL,detU] at h
  omega

theorem target_bound : HadamardOrder23NormalizedDetFloor (662671875) := by
  refine ⟨by norm_num,A,?_,?_⟩
  · intro i j
    unfold A
    split <;> simp
  · rw [certDet]
    norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
