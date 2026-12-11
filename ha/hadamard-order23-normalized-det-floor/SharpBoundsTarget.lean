import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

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
private def mask : Array ℕ := #[340570,681624,2517955,2857712,5453792,1363320,5101442,1682177,3366411,6732800,5077161,5959763,3268770,7029064,7832217,3089715,6162978,3937473,7879066,6312753,6858347,4263123,168363]
private def A : Mat := fun i j => if (mask[i.val]!).testBit j.val then 1 else -1
private def dataL : Array (Array ℤ) := #[
  #[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,-1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-1,0,0,0,-1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[1,-1,-1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[1,0,-1,1,1,-2,-1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-1,0,1,0,-1,1,0,-1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[9,-3,-3,-2,0,-4,2,5,-8,-2,6,0,0,0,0,0,0,0,0,0,0,0,0],
  #[18,9,-36,-34,45,-23,4,10,-16,-19,12,30,0,0,0,0,0,0,0,0,0,0,0],
  #[-38,87,76,-46,11,25,-138,26,22,-7,-96,-28,106,0,0,0,0,0,0,0,0,0,0],
  #[-78,-5,-36,74,-33,-11,30,-14,62,-43,-32,20,2,64,0,0,0,0,0,0,0,0,0],
  #[188,-323,98,-169,102,107,-33,-116,-112,259,-67,-168,27,-158,365,0,0,0,0,0,0,0,0],
  #[-394,1326,437,1833,-816,-2225,-513,-774,489,-148,388,-839,-1067,2004,-1588,1887,0,0,0,0,0,0,0],
  #[-379,-102,785,-5462,1700,2627,2086,-1987,-4540,830,2426,3339,-4011,-2610,2578,-2601,5321,0,0,0,0,0,0],
  #[301,138,-215,-22,-300,187,166,453,-140,-370,106,-141,109,-210,-382,-81,1,400,0,0,0,0,0],
  #[-54775,23046,-56569,11824,48054,-4933,-63544,56709,74774,-61790,-64954,35001,56087,1092,-29354,-35913,-10165,20306,55104,0,0,0,0],
  #[180875,-258515,363435,3216,-36852,15299,-348140,-293408,255755,431025,-355865,-466209,465044,-32495,193173,-31303,-421230,-27269,1773,361691,0,0,0],
  #[385435,-10145,2141340,3127731,-3654997,-2305521,282660,-1882613,-527845,2860435,-423435,-3437419,326594,1977900,-1201312,1589882,-2865570,-463914,-124522,1975871,2229445,0,0],
  #[-4536971,-1528270,-8762631,-16347772,14789157,-970229,9025951,-1977728,-12422474,1643507,12468258,13708758,-13400937,1093614,6735499,-11563716,12654328,-16693996,-2422378,787960,1582951,16137119,0],
  #[12248,11488,3957,11158,-12003,5741,-8032,12134,8498,-7208,-8697,-8127,8391,-6543,-14758,7947,-6562,15364,-8678,-6676,-11452,-10343,12153]]
private def L : Mat := fun i j => (dataL[i.val]!)[j.val]!
private def dataU : Array (Array ℤ) := #[
  #[-1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1,1,-1,-1,1,-1,1,-1,-1,-1,-1],
  #[0,-2,0,0,0,0,-2,2,0,0,2,0,-2,0,2,0,-2,2,-2,2,0,0,0],
  #[0,0,-2,0,0,-2,0,2,0,2,0,0,-2,2,2,-2,-2,2,0,0,-2,0,-2],
  #[0,0,0,-2,0,2,2,0,0,0,-2,2,2,-2,-2,2,2,0,0,0,0,2,0],
  #[0,0,0,0,-2,0,0,0,2,0,2,-2,0,2,0,-2,0,0,0,-2,2,-2,2],
  #[0,0,0,0,0,2,2,-2,2,-2,0,2,0,-2,0,2,0,-2,2,-2,2,0,0],
  #[0,0,0,0,0,0,-2,0,2,-2,2,2,-2,-4,4,4,-2,-2,2,2,0,0,0],
  #[0,0,0,0,0,0,0,-4,0,0,-2,0,2,0,-4,2,4,-4,0,0,2,-2,0],
  #[0,0,0,0,0,0,0,0,-6,4,-2,-2,6,2,-6,-4,6,4,-6,0,0,2,0],
  #[0,0,0,0,0,0,0,0,0,-4,2,4,-2,-2,4,2,-6,2,4,-2,-2,4,0],
  #[0,0,0,0,0,0,0,0,0,0,-30,-16,10,24,-20,-2,24,-36,16,16,-14,-30,12],
  #[0,0,0,0,0,0,0,0,0,0,0,-212,80,138,-40,-64,78,-42,-88,62,92,-210,144],
  #[0,0,0,0,0,0,0,0,0,0,0,0,-640,274,108,-124,-306,230,-356,-390,324,302,-516],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,-438,188,116,150,206,-340,274,52,246,12],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1258,544,54,-212,1834,-2068,410,620,600],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-10642,2898,9170,-4312,10624,-13640,7694,-3024],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-25600,-1524,27346,820,10054,-30062,31340],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3444,226,1620,374,-1822,-2260],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-723382,57012,603166,71122,-181112],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-4458890,-627848,3968090,-1346258],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-32274238,27823210,-4761888],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-139540746,176409448],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-218158]]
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
private theorem detL : L.det=(15599240339208318881465293377916100429414400000:ℤ) := by
  have hl : ∀ i j : Fin 23, i < j → L i j=0 := by intro i; fin_cases i <;> decide
  rw [Matrix.det_of_isLowerTriangular L (fun i j hij => hl i j hij)]
  decide
private theorem detU : U.det=(40972460822900002048695435775698825651995282930030503526400000:ℤ) := by
  have hu : ∀ i j : Fin 23, j < i → U i j=0 := by intro i; fin_cases i <;> decide
  rw [Matrix.det_of_isUpperTriangular (M:=U) (fun i j hij => hu i j hij)]
  decide
private theorem certDet : A.det=(2626567700217856:ℤ) := by
  have h := congrArg Matrix.det lu
  rw [Matrix.det_mul,detL,detU] at h
  omega

theorem target_bound : HadamardOrder23NormalizedDetFloor (626222539) := by
  refine ⟨by norm_num,A,?_,?_⟩
  · intro i j
    unfold A
    split <;> simp
  · rw [certDet]
    norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
