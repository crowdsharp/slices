import Pass69Intervals
import TwinBrunSieve.LinearKernel

namespace TwinBrunSieve.Certificate70
open Certificate53 Certificate69
open scoped BigOperators

/-- The explicit sum is definitionally the manuscript's weightedFiveRoughJ at θ = 1.11. -/
noncomputable abbrev kernelSum (y : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 ⌊siftingCutoff y⌋₊,
    (fiveRoughSieve q : ℝ) * linearWeight (111/100) ((q : ℝ)/siftingCutoff y)

theorem cost_positive {Q L : ℝ} (hQ : 1 ≤ Q) (hL : 0 ≤ L) {q : ℕ}
    (hq : q ∈ fiveRoughModuli Q) : 0 < L + (8988/10000)/fareyRadiusStar Q q := by
  have hpos := fareyRadiusStar_pos
    (by exact_mod_cast (Nat.succ_le_iff.mp (mem_fiveRoughModuli.mp hq).1) : (0:ℝ) < q)
    (fiveRoughModuli_le_cutoff (by linarith) hq)
  positivity

theorem intervalSieveBound_pos {Q y : ℝ} (hQ : 1 ≤ Q) (hy : 0 ≤ y) :
    0 < intervalSieveBound Q y := by
  apply one_div_pos.mpr
  exact fiveRoughCostSum_positive hQ _ (fun _ h => cost_positive hQ (by positivity) h)

theorem fareyCost_inverse {y : ℝ} (hy : 0 < y) {q : ℕ}
    (hq : (q:ℝ) ≤ siftingCutoff y) :
    1/(y/6 + (8988/10000)/fareyRadiusStar (siftingCutoff y) q) =
      (6/y)*linearWeight (111/100) ((q:ℝ)/siftingCutoff y) := by
  have hQ := siftingCutoff_pos hy
  have hD : 0 < 2*siftingCutoff y - q := by linarith
  have hqv : (q:ℝ)/siftingCutoff y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hQ.le,(div_le_one hQ).mpr hq⟩
  have hs : y = (748251/125000:ℝ)*(siftingCutoff y)^2 := by
    rw [siftingCutoff_eq_explicit_sqrt, Real.sq_sqrt (by positivity)]
    ring
  have hr : 2*((q:ℝ)/siftingCutoff y)/((111/100)*(2-(q:ℝ)/siftingCutoff y)) =
      2*q/((111/100)*(2*siftingCutoff y-q)) := by
    generalize siftingCutoff y = R at hQ hD ⊢
    have hz : 2-(q:ℝ)/R ≠ 0 := by
      intro hz
      have : 2*R = q := (eq_div_iff hQ.ne').mp (by linarith)
      linarith
    field_simp
    <;> ring
  rw [linearWeight_eq_inverse (by norm_num) (by norm_num) hqv, hr,
    div_eq_mul_inv (8988/10000), fareyRadiusStar_inv]
  have hcost : y/6+(8988/10000)*(2*(q:ℝ)*(siftingCutoff y)^2/(2*siftingCutoff y-q)) =
      (y/6)*(1+2*q/((111/100)*(2*siftingCutoff y-q))) := by
    generalize siftingCutoff y = R at hs hD ⊢
    rw [hs]
    field_simp
    <;> ring
  rw [hcost, one_div, mul_inv_rev, inv_div, mul_comm]

theorem normalized_sum_eq {y : ℝ} (hy : 0 < y) :
    fiveRoughCostSum (siftingCutoff y) (fun q => y/6+(8988/10000)/fareyRadiusStar (siftingCutoff y) q)
      = (6/y)*kernelSum y := by
  unfold fiveRoughCostSum kernelSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hu : (q:ℝ) ≤ siftingCutoff y :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (Nat.floor_le (siftingCutoff_pos hy).le)
  rw [div_eq_mul_one_div (fiveRoughSieve q : ℝ), fareyCost_inverse hy hu]
  ring

theorem kernelSum_pos {y : ℝ} (hy : siftingScale ≤ y) : 0 < kernelSum y := by
  have hy0 := siftingScale_positive.trans_le hy
  have hQ := siftingCutoff_ge_one hy
  have hp := fiveRoughCostSum_positive hQ _ (fun q h => cost_positive hQ (by positivity : 0 ≤ y/6) h)
  rw [normalized_sum_eq hy0] at hp
  exact pos_of_mul_pos_right hp (by positivity)

theorem intervalSieveBound_eq_kernel {y : ℝ} (hy : 0 < y) :
    intervalSieveBound (siftingCutoff y) y = y/(6*kernelSum y) := by
  rw [intervalSieveBound, normalized_sum_eq hy]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]
  ring

end TwinBrunSieve.Certificate70
