import TwinJacobsthal.ContourKernelConvergence

namespace TwinJacobsthal
noncomputable section

theorem kernelAbsWeight_mono (f : ℕ → ℝ) {s t : ℝ} (hst : s≤t) {n : ℕ}
    (hn : 1≤n) : kernelAbsWeight f s n ≤ kernelAbsWeight f t n := by
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hst) (abs_nonneg _)

theorem kernelAbsWeight_summable_of_le (f : ℕ → ℝ) (h0 : f 0=0)
    {s t : ℝ} (hst : s≤t) (ht : Summable (kernelAbsWeight f t)) :
    Summable (kernelAbsWeight f s) := by
  apply ht.of_nonneg_of_le (kernelAbsWeight_nonneg f s)
  intro n
  by_cases hn : n=0
  · simp [hn, kernelAbsWeight_zero f _ h0]
  · exact kernelAbsWeight_mono f hst (by omega)

theorem kernelAbsWeight_tail_pointwise (f : ℕ → ℝ) {s t x : ℝ}
    (hst : s≤t) (hx : 0<x) {n : ℕ} (hn : x≤(n:ℝ)) :
    kernelAbsWeight f s n ≤ x^(s-t)*kernelAbsWeight f t n := by
  have hn0 : (0:ℝ)<n := hx.trans_le hn
  have hpow := Real.rpow_le_rpow_of_exponent_nonpos hx hn (sub_nonpos.mpr hst)
  calc
    kernelAbsWeight f s n = (n:ℝ)^(s-t)*kernelAbsWeight f t n := by
      unfold kernelAbsWeight
      rw [mul_left_comm, ← Real.rpow_add hn0]
      congr 2
      ring
    _ ≤ x^(s-t)*kernelAbsWeight f t n :=
      mul_le_mul_of_nonneg_right hpow (kernelAbsWeight_nonneg f t n)

/-- A power-saving tail estimate in terms of the convergent stronger weighted mass. -/
theorem kernelAbsWeight_tail_bound (f : ℕ → ℝ) (h0 : f 0=0) {s t x : ℝ}
    (hst : s≤t) (hx : 0<x) (ht : Summable (kernelAbsWeight f t)) :
    (∑' n : {n : ℕ // x≤(n:ℝ)}, kernelAbsWeight f s n) ≤
      x^(s-t)*(∑' n : ℕ, kernelAbsWeight f t n) := by
  have hs := (kernelAbsWeight_summable_of_le f h0 hst ht).subtype {n : ℕ | x≤(n:ℝ)}
  have ht' := ht.subtype {n : ℕ | x≤(n:ℝ)}
  calc
    (∑' n : {n : ℕ // x≤(n:ℝ)}, kernelAbsWeight f s n) ≤
        ∑' n : {n : ℕ // x≤(n:ℝ)}, x^(s-t)*kernelAbsWeight f t n :=
      hs.tsum_le_tsum (fun n => kernelAbsWeight_tail_pointwise f hst hx n.property)
        (ht'.mul_left _)
    _ = x^(s-t)*(∑' n : {n : ℕ // x≤(n:ℝ)}, kernelAbsWeight f t n) :=
      tsum_mul_left
    _ ≤ x^(s-t)*(∑' n : ℕ, kernelAbsWeight f t n) :=
      mul_le_mul_of_nonneg_left
        (ht.tsum_subtype_le _ _ (kernelAbsWeight_nonneg f t)) (Real.rpow_nonneg hx.le _)

def qContourWeightedMass : ℝ := ∑' n : ℕ, kernelAbsWeight qContourCorrection (-(3/4)) n
def gContourWeightedMass : ℝ := ∑' n : ℕ, kernelAbsWeight gContourCorrection (1/4) n

theorem qContourWeightedMass_nonneg : 0≤qContourWeightedMass :=
  tsum_nonneg (kernelAbsWeight_nonneg _ _)

theorem gContourWeightedMass_nonneg : 0≤gContourWeightedMass :=
  tsum_nonneg (kernelAbsWeight_nonneg _ _)

theorem qContourCorrection_normalized_abs_summable :
    Summable (fun n : ℕ => |qContourCorrection n|/(n:ℝ)) := by
  have h := kernelAbsWeight_summable_of_le qContourCorrection (by simp)
      (s:= -1) (by norm_num) qContourCorrection_weighted_summable
  change Summable (fun n => kernelAbsWeight qContourCorrection (-1) n) at h
  simpa only [kernelAbsWeight, Real.rpow_neg_one, div_eq_mul_inv] using h

theorem gContourCorrection_abs_summable : Summable (fun n : ℕ => |gContourCorrection n|) := by
  have h := kernelAbsWeight_summable_of_le gContourCorrection (by simp)
      (s:=0) (by norm_num) gContourCorrection_weighted_summable
  change Summable (fun n => kernelAbsWeight gContourCorrection 0 n) at h
  simpa only [kernelAbsWeight, Real.rpow_zero, mul_one] using h

theorem qContourCorrection_normalized_tail {x : ℝ} (hx : 0<x) :
    (∑' n : {n : ℕ // x≤(n:ℝ)}, |qContourCorrection n|/(n:ℝ)) ≤
      x^(-(1/4:ℝ))*qContourWeightedMass := by
  have h := kernelAbsWeight_tail_bound qContourCorrection (by simp)
    (s:= -1) (by norm_num) hx qContourCorrection_weighted_summable
  norm_num only [show (-1:ℝ)-(-(3/4))= -(1/4) by norm_num] at h
  simpa only [kernelAbsWeight, Real.rpow_neg_one, div_eq_mul_inv, qContourWeightedMass] using h

theorem gContourCorrection_tail {x : ℝ} (hx : 0<x) :
    (∑' n : {n : ℕ // x≤(n:ℝ)}, |gContourCorrection n|) ≤
      x^(-(1/4:ℝ))*gContourWeightedMass := by
  have h := kernelAbsWeight_tail_bound gContourCorrection (by simp)
    (s:=0) (by norm_num) hx gContourCorrection_weighted_summable
  norm_num only [show (0:ℝ)-1/4= -(1/4) by norm_num] at h
  simpa only [kernelAbsWeight, Real.rpow_zero, mul_one, gContourWeightedMass] using h

end
end TwinJacobsthal
