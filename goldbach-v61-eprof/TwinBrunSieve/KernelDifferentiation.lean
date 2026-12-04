import TwinBrunSieve.TwinConstant
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace TwinBrunSieve
open scoped BigOperators

/-- Exponential form avoids a special definition at n=0; g6(0)=0. -/
noncomputable def kernelMomentTerm (k : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  (fiveRoughKernel n : ℝ)*(Real.log (n : ℝ))^k*Real.exp (-s*Real.log (n : ℝ))

noncomputable def kernelMomentSeries (k : ℕ) (s : ℝ) : ℝ :=
  ∑' n : ℕ, kernelMomentTerm k s n

noncomputable def kernelDirichlet (s : ℝ) : ℝ := kernelMomentSeries 0 s

theorem kernelMomentTerm_eq (k : ℕ) (s : ℝ) (n : ℕ) :
    kernelMomentTerm k s n = kernelSignedWeight (-s) n*(Real.log (n : ℝ))^k := by
  by_cases hn : n=0
  · subst n; simp [kernelMomentTerm,kernelSignedWeight]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  simp only [kernelMomentTerm,kernelSignedWeight,Real.rpow_def_of_pos hnpos]
  rw [mul_comm (Real.log (n : ℝ)) (-s)]
  ring

theorem kernelMomentTerm_norm (k : ℕ) (s : ℝ) (n : ℕ) :
    ‖kernelMomentTerm k s n‖ = kernelAbsWeight (-s) n*|Real.log (n : ℝ)|^k := by
  rw [kernelMomentTerm_eq,norm_mul,kernelSignedWeight_norm,norm_pow,Real.norm_eq_abs]

theorem kernelMomentTerm_norm_summable (k : ℕ) {s : ℝ} (hs : -(1/2 : ℝ)<s) :
    Summable (fun n : ℕ => ‖kernelMomentTerm k s n‖) := by
  simpa only [kernelMomentTerm_norm] using
    kernel_weighted_log_abs_summable (a := -s) (by linarith) k

theorem kernelMomentTerm_summable (k : ℕ) {s : ℝ} (hs : -(1/2 : ℝ)<s) :
    Summable (kernelMomentTerm k s) := (kernelMomentTerm_norm_summable k hs).of_norm

/-- Uniform domination on every right half-line strictly inside the domain. -/
theorem kernelMomentTerm_norm_bound (k : ℕ) {s b : ℝ} (hs : -b ≤ s) (n : ℕ) :
    ‖kernelMomentTerm k s n‖ ≤ kernelAbsWeight b n*|Real.log (n : ℝ)|^k := by
  rw [kernelMomentTerm_norm]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (abs_nonneg _) _)
  by_cases hn : n=0
  · subst n; simp [kernelAbsWeight_zero]
  unfold kernelAbsWeight
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  · linarith

theorem kernelMomentTerm_hasDerivAt (k n : ℕ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => kernelMomentTerm k t n) (-kernelMomentTerm (k+1) s n) s := by
  have h := (((hasDerivAt_id s).neg.mul_const (Real.log (n : ℝ))).exp).const_mul
    ((fiveRoughKernel n : ℝ)*(Real.log (n : ℝ))^k)
  convert h using 1
  simp only [kernelMomentTerm,pow_succ,id_eq]
  ring

/-- Every logarithmic moment series can be differentiated term by term on
s>-1/2. The summable derivative bound is proved, not assumed. -/
theorem kernelMomentSeries_hasDerivAt (k : ℕ) {s : ℝ} (hs : -(1/2 : ℝ)<s) :
    HasDerivAt (kernelMomentSeries k) (-kernelMomentSeries (k+1) s) s := by
  let b : ℝ := (1/2-s)/2
  have hb : b<1/2 := by dsimp [b]; linarith
  have hsb : -b<s := by dsimp [b]; linarith
  have h := hasDerivAt_tsum_of_isPreconnected
    (kernel_weighted_log_abs_summable hb (k+1)) isOpen_Ioi (convex_Ioi (-b)).isPreconnected
    (g := fun n t => kernelMomentTerm k t n)
    (g' := fun n t => -kernelMomentTerm (k+1) t n)
    (fun n t _ => kernelMomentTerm_hasDerivAt k n t)
    (fun n t ht => by
      rw [norm_neg]
      exact kernelMomentTerm_norm_bound (k+1) (le_of_lt ht) n)
    (show s ∈ Set.Ioi (-b) from hsb) (kernelMomentTerm_summable k hs)
    (show s ∈ Set.Ioi (-b) from hsb)
  simpa only [kernelMomentSeries,tsum_neg] using h

theorem kernelMomentSeries_deriv (k : ℕ) {s : ℝ} (hs : -(1/2 : ℝ)<s) :
    deriv (kernelMomentSeries k) s = -kernelMomentSeries (k+1) s :=
  (kernelMomentSeries_hasDerivAt k hs).deriv

theorem kernelMomentSeries_continuousOn (k : ℕ) :
    ContinuousOn (kernelMomentSeries k) (Set.Ioi (-(1/2 : ℝ))) := by
  intro s hs
  exact (kernelMomentSeries_hasDerivAt k hs).continuousAt.continuousWithinAt

theorem kernelMomentSeries_zero (k : ℕ) : kernelMomentSeries k 0 = kernelMoment k := by
  simp [kernelMomentSeries,kernelMomentTerm,kernelMoment]

theorem kernelDirichlet_eq (s : ℝ) :
    kernelDirichlet s = ∑' n : ℕ, (fiveRoughKernel n : ℝ)*(n : ℝ)^(-s) := by
  simp only [kernelDirichlet,kernelMomentSeries,kernelMomentTerm_eq,kernelSignedWeight,pow_zero,mul_one]

theorem kernelDirichlet_zero : kernelDirichlet 0 = 1/(6*twinConstant) := by
  rw [kernelDirichlet,kernelMomentSeries_zero,kernelMoment_zero_eq_twinConstant]

theorem kernelDirichlet_hasDerivAt {s : ℝ} (hs : -(1/2 : ℝ)<s) :
    HasDerivAt kernelDirichlet (-kernelMomentSeries 1 s) s :=
  kernelMomentSeries_hasDerivAt 0 hs

theorem kernelDirichlet_deriv_zero : deriv kernelDirichlet 0 = -kernelMoment 1 := by
  rw [(kernelDirichlet_hasDerivAt (s:=0) (by norm_num)).deriv,kernelMomentSeries_zero]

end TwinBrunSieve
