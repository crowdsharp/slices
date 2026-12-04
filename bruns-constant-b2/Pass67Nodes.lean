import Pass66Energy
import Pass44MeshEvaluator

namespace TwinBrunSieve.Certificate67
open Set
open Certificate43 Certificate44 Certificate48 Certificate55 Certificate57

private def correctionBox (k : ℤ) : Box :=
  let J := meshProfile k
  let v := meshV k
  divPos candidateScale (sub (mul candidateScale J J) (point candidateScale 1))
    (mul candidateScale v v)

private theorem node_bounds {k A B : ℤ} (hk : 0 < k) (hk1 : k < 20000)
    (hs : 0 < (meshSin k).lo) (hd : 0 < (mul candidateScale (meshV k) (meshV k)).lo)
    (hA : A*candidateScale ≤ 1000*(correctionBox k).lo)
    (hB : 1000*(correctionBox k).hi ≤ B*candidateScale) :
    (A:ℝ)/1000 ≤ squareCorrection ((k:ℝ)/20000) ∧
    squareCorrection ((k:ℝ)/20000) ≤ (B:ℝ)/1000 := by
  have hv : (k:ℝ)/20000 ∈ Ioo (0:ℝ) 1 := by
    have h0 : (0:ℝ) < k := by exact_mod_cast hk
    have h1 : (k:ℝ) < 20000 := by exact_mod_cast hk1
    constructor <;> linarith
  have hj := meshProfile_contains hk.le hs
  have hv' := meshV_contains k
  have h := divPos_contains candidateScale_pos (sub_contains (mul_contains candidateScale_pos hj hj) (point_contains candidateScale_pos 1))
    (mul_contains candidateScale_pos hv' hv') hd
  rw [squareCorrection_eq hv,squareProfile,vaalerJhatContinuous_eq hv,pow_two,pow_two]
  change Contains candidateScale (correctionBox k) _ at h
  simp only [Int.cast_one] at h
  have hL : (A:ℝ)*(candidateScale:ℝ) ≤ 1000*((correctionBox k).lo:ℝ) := by exact_mod_cast hA
  have hU : 1000*((correctionBox k).hi:ℝ) ≤ (B:ℝ)*(candidateScale:ℝ) := by exact_mod_cast hB
  have hp : 0 < (candidateScale:ℝ) := by exact_mod_cast candidateScale_pos
  have h1 : (A:ℝ)/1000 ≤ ((correctionBox k).lo:ℝ)/candidateScale :=
    (div_le_div_iff₀ (by norm_num) hp).mpr (by linarith only [hL])
  have h2 : ((correctionBox k).hi:ℝ)/candidateScale ≤ (B:ℝ)/1000 :=
    (div_le_div_iff₀ hp (by norm_num)).mpr (by linarith only [hU])
  exact ⟨h1.trans h.1,h.2.trans h2⟩

theorem qnode_0 : squareCorrection 0 ≤ (-6579:ℝ)/1000 := by
  rw [squareCorrection_endpoints.1]
  nlinarith [Real.pi_gt_d4]

theorem qnode_1 : (-6237:ℝ)/1000 ≤ squareCorrection (1/20) ∧
    squareCorrection (1/20) ≤ (-6236:ℝ)/1000 := by
  have h := node_bounds (k := 1000) (A := -6237) (B := -6236) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem qnode_2 : (-5873:ℝ)/1000 ≤ squareCorrection (2/20) ∧
    squareCorrection (2/20) ≤ (-5872:ℝ)/1000 := by
  have h := node_bounds (k := 2000) (A := -5873) (B := -5872) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem qnode_3 : (-5497:ℝ)/1000 ≤ squareCorrection (3/20) ∧
    squareCorrection (3/20) ≤ (-5496:ℝ)/1000 := by
  have h := node_bounds (k := 3000) (A := -5497) (B := -5496) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem qnode_4 : (-5116:ℝ)/1000 ≤ squareCorrection (4/20) ∧
    squareCorrection (4/20) ≤ (-5115:ℝ)/1000 := by
  have h := node_bounds (k := 4000) (A := -5116) (B := -5115) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem qnode_5 : (-4736:ℝ)/1000 ≤ squareCorrection (5/20) ∧
    squareCorrection (5/20) ≤ (-4735:ℝ)/1000 := by
  have h := node_bounds (k := 5000) (A := -4736) (B := -4735) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem qnode_6 : (-4363:ℝ)/1000 ≤ squareCorrection (6/20) ∧
    squareCorrection (6/20) ≤ (-4362:ℝ)/1000 := by
  have h := node_bounds (k := 6000) (A := -4363) (B := -4362) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem qnode_7 : (-4000:ℝ)/1000 ≤ squareCorrection (7/20) ∧
    squareCorrection (7/20) ≤ (-3999:ℝ)/1000 := by
  have h := node_bounds (k := 7000) (A := -4000) (B := -3999) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem qnode_8 : (-3650:ℝ)/1000 ≤ squareCorrection (8/20) ∧
    squareCorrection (8/20) ≤ (-3649:ℝ)/1000 := by
  have h := node_bounds (k := 8000) (A := -3650) (B := -3649) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem qnode_9 : (-3317:ℝ)/1000 ≤ squareCorrection (9/20) ∧
    squareCorrection (9/20) ≤ (-3316:ℝ)/1000 := by
  have h := node_bounds (k := 9000) (A := -3317) (B := -3316) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem qnode_10 : (-3001:ℝ)/1000 ≤ squareCorrection (10/20) ∧
    squareCorrection (10/20) ≤ (-2999:ℝ)/1000 := by
  have h := node_bounds (k := 10000) (A := -3001) (B := -2999) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end TwinBrunSieve.Certificate67
