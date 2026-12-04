import TwinJacobsthal.Pass101Replay

open scoped BigOperators
namespace TwinJacobsthal.Pass101
noncomputable section

/-- The wheel harmonic sum dominates the continuous logarithmic mass from 1. -/
theorem wheel_lower {x : ℝ} (hx : 1 ≤ x) : Real.log x/3 ≤ wheelHarmonic x := by
  by_cases h : 8 ≤ x
  · have hg := Real.one_half_lt_eulerMascheroniConstant
    have h3 := Real.log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤3)
    have hc : (1/2:ℝ) ≤ sixWheelEulerConstant := by
      unfold sixWheelEulerConstant
      linarith [Real.log_two_gt_d9]
    have he : 4/x ≤ 1/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith [(wheelHarmonic_log_bounds (by linarith : 0<x)).1]
  · by_cases he : x=1
    · simpa [he] using wheelHarmonic_nonneg (1:ℝ)
    have h1 : 1 ∈ (contourBelow x).filter (fun n => n.Coprime 6) :=
      Finset.mem_filter.mpr ⟨mem_contourBelow.mpr ⟨by decide,by simpa using lt_of_le_of_ne hx (Ne.symm he)⟩,by decide⟩
    have hs := Finset.single_le_sum (f:=fun n : ℕ => (n:ℝ)⁻¹) (fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)) h1
    rw [← wheelHarmonic_eq_sum] at hs
    norm_num at hs
    have hl := Real.log_le_log (by linarith : 0<x) (le_of_not_ge h)
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    linarith [Real.log_two_lt_d9]

private theorem triangle_step {y a : ℝ} (ha : 0≤a) :
    (max 0 y)^2 - (max 0 (y-a))^2 ≤ 2*a*max 0 y := by
  by_cases hy : 0≤y
  · rw [max_eq_right hy]
    by_cases h : 0≤y-a
    · rw [max_eq_right h]
      nlinarith [sq_nonneg a]
    · rw [max_eq_left (le_of_not_ge h)]
      nlinarith [mul_nonneg hy (show 0≤a-y by linarith),mul_nonneg ha hy]
  · rw [max_eq_left (le_of_not_ge hy),max_eq_left (by linarith : y-a≤0)]
    ring_nf
    exact le_rfl

private theorem harmonic_prefix (x : ℝ) :
    wheelHarmonic x = ∑ n ∈ Finset.range ⌈x⌉₊, wheelReciprocal n := by
  unfold wheelHarmonic contourSum contourBelow
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : 0<n
  · simp [h]
  · have he : n=0 := by omega
    simp [he]

/-- Integrating the lower logarithmic mass twice via finite left rectangles. -/
theorem T6_half_square {x : ℝ} (hx : 1≤x) : (Real.log x)^2/18 ≤ T6 x := by
  let L := Real.log x/3
  let H (n : ℕ) := ∑ k ∈ Finset.range n, wheelReciprocal k
  let F (n : ℕ) := wheelReciprocal n * wheelHarmonic (x/(n:ℝ))
  have ha (n : ℕ) : 0≤wheelReciprocal n := by
    rw [wheelReciprocal_apply]
    split_ifs <;> positivity
  have hstep (n : ℕ) (hn : n<⌈x⌉₊) :
      (max 0 (L-H n))^2-(max 0 (L-H (n+1)))^2 ≤ 2*F n := by
    have ha' := ha n
    have hadd : H (n+1)=H n+wheelReciprocal n := Finset.sum_range_succ _ _
    rw [hadd,← sub_sub]
    refine (triangle_step ha').trans ?_
    by_cases hn0 : n=0
    · simp [hn0,F]
    have hnpos : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hn1 : (1:ℝ)≤n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hH : Real.log (n:ℝ)/3≤H n := by
      simpa only [harmonic_prefix, Nat.ceil_natCast, H] using wheel_lower hn1
    have hd : 1≤x/(n:ℝ) := (one_le_div hnpos).mpr (Nat.lt_ceil.mp hn).le
    have hl := wheel_lower hd
    rw [Real.log_div (by linarith : x≠0) hnpos.ne'] at hl
    have hb : max 0 (L-H n) ≤ wheelHarmonic (x/(n:ℝ)) :=
      max_le (wheelHarmonic_nonneg _) (by dsimp [L]; linarith)
    dsimp [F]
    nlinarith only [mul_le_mul_of_nonneg_left hb ha']
  have hs (N : ℕ) (hN : N≤⌈x⌉₊) :
      (max 0 (L-H 0))^2-(max 0 (L-H N))^2 ≤ 2*∑ n ∈ Finset.range N,F n := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih (by omega),hstep N (by omega)]
  have h := hs ⌈x⌉₊ le_rfl
  have hH : L≤H ⌈x⌉₊ := by simpa only [harmonic_prefix,H,L] using wheel_lower hx
  have hL : 0≤L := div_nonneg (Real.log_nonneg hx) (by norm_num)
  have hz : H 0=0 := by simp [H]
  rw [hz,sub_zero,max_eq_right hL,max_eq_left (sub_nonpos.mpr hH)] at h
  have he : T6 x=∑ n ∈ Finset.range ⌈x⌉₊,F n := by
    rw [T6_wheel_convolution,contourBelow,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : 0<n
    · simp [hn,F]
    · have he : n=0 := by omega
      simp [he,F]
  rw [he]
  dsimp [L] at h
  linarith

theorem G2_half_square {x : ℝ} (hx : 1≤x) : (Real.log x)^2/18 ≤ G2 x :=
  (T6_half_square hx).trans (Pass101Replay.T6_le_G2 x)

end
end TwinJacobsthal.Pass101
