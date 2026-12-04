import Oppermann.Window1Constants
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! Accelerated harmonic bounds for the Euler--Mascheroni constant.
The correction terms and their validity are proved, not assumed. -/
namespace Oppermann
open Filter Topology

noncomputable def gammaStep (t : ℝ) : ℝ :=
  t/2+(1/2)*(t/(1+t))+(1/12)*(t/(1+t))^2-t^2/12
noncomputable def gammaErrorUpper (t : ℝ) : ℝ := Real.log (1+t)-gammaStep t
noncomputable def gammaErrorLower (t : ℝ) : ℝ :=
  (t^4-(t/(1+t))^4)/120-gammaErrorUpper t

theorem gammaErrorUpper_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt gammaErrorUpper (t^4/(6*(1+t)^3)) t := by
  have hn : 1+t ≠ 0 := by positivity
  have hi := hasDerivAt_id t
  have ha := hi.const_add 1
  have hr := hi.div ha hn
  have hs := (((hi.div_const 2).add (hr.const_mul (1/2))).add
    ((hr.pow 2).const_mul (1/12))).sub ((hi.pow 2).div_const 12)
  convert (ha.log hn).sub hs using 1
  norm_num
  field_simp
  <;> ring

theorem gammaErrorLower_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt gammaErrorLower (t^6*(t^2+5*t+5)/(30*(1+t)^5)) t := by
  have hn : 1+t ≠ 0 := by positivity
  have hi := hasDerivAt_id t
  have hr := hi.div (hi.const_add 1) hn
  convert (((hi.pow 4).sub (hr.pow 4)).div_const 120).sub (gammaErrorUpper_deriv ht) using 1
  norm_num
  field_simp
  <;> ring

theorem gammaErrorUpper_pos {t : ℝ} (ht : 0 < t) : 0 < gammaErrorUpper t := by
  have hmono : StrictMonoOn gammaErrorUpper (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · intro x hx
      exact (gammaErrorUpper_deriv hx).continuousAt.continuousWithinAt
    · intro x hx
      have hxpos : 0 < x := by simpa using hx
      rw [(gammaErrorUpper_deriv hxpos.le).deriv]
      positivity
  have h := hmono (by simp) ht.le ht
  simpa [gammaErrorUpper, gammaStep] using h

theorem gammaErrorLower_pos {t : ℝ} (ht : 0 < t) : 0 < gammaErrorLower t := by
  have hmono : StrictMonoOn gammaErrorLower (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · intro x hx
      exact (gammaErrorLower_deriv hx).continuousAt.continuousWithinAt
    · intro x hx
      have hxpos : 0 < x := by simpa using hx
      rw [(gammaErrorLower_deriv hxpos.le).deriv]
      positivity
  have h := hmono (by simp) ht.le ht
  simpa [gammaErrorLower, gammaErrorUpper, gammaStep] using h

noncomputable def gammaUpper (n : ℕ) : ℝ :=
  (harmonic n : ℝ)-Real.log n-(1/2)*(n : ℝ)⁻¹+(1/12)*((n : ℝ)⁻¹)^2
noncomputable def gammaLower (n : ℕ) : ℝ :=
  gammaUpper n-(1/120)*((n : ℝ)⁻¹)^4

theorem gammaUpper_step {n : ℕ} (hn : 0 < n) : gammaUpper (n+1) < gammaUpper n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (n : ℝ)+1 ≠ 0 := by positivity
  have h := gammaErrorUpper_pos (inv_pos.mpr hnR)
  have he : Real.log (1+(n : ℝ)⁻¹) = Real.log ((n : ℝ)+1)-Real.log n := by
    rw [← Real.log_div hp hnR.ne']
    congr 1
    field_simp
  dsimp [gammaErrorUpper, gammaStep] at h
  rw [he] at h
  unfold gammaUpper
  rw [harmonic_succ]
  push_cast
  have hrat : (n : ℝ)⁻¹/(1+(n : ℝ)⁻¹) = ((n : ℝ)+1)⁻¹ := by field_simp
  rw [hrat] at h
  nlinarith

theorem gammaLower_step {n : ℕ} (hn : 0 < n) : gammaLower n < gammaLower (n+1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (n : ℝ)+1 ≠ 0 := by positivity
  have h := gammaErrorLower_pos (inv_pos.mpr hnR)
  have he : Real.log (1+(n : ℝ)⁻¹) = Real.log ((n : ℝ)+1)-Real.log n := by
    rw [← Real.log_div hp hnR.ne']
    congr 1
    field_simp
  dsimp [gammaErrorLower, gammaErrorUpper, gammaStep] at h
  rw [he] at h
  unfold gammaLower gammaUpper
  rw [harmonic_succ]
  push_cast
  have hrat : (n : ℝ)⁻¹/(1+(n : ℝ)⁻¹) = ((n : ℝ)+1)⁻¹ := by field_simp
  rw [hrat] at h
  nlinarith

theorem gammaUpper_tendsto : Tendsto gammaUpper atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (Real.tendsto_harmonic_sub_log.sub (hi.const_mul (1/2))).add
    ((hi.pow 2).const_mul (1/12))
  convert h using 1 <;> norm_num

theorem gammaLower_tendsto : Tendsto gammaLower atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  convert gammaUpper_tendsto.sub ((hi.pow 4).const_mul (1/120)) using 1 <;> norm_num

theorem gamma_accelerated_squeeze (n : ℕ) :
    gammaLower (n+1) ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant ≤ gammaUpper (n+1) := by
  have hm : StrictMono (fun n : ℕ => gammaLower (n+1)) :=
    strictMono_nat_of_lt_succ (fun n => gammaLower_step (Nat.succ_pos n))
  have ha : StrictAnti (fun n : ℕ => gammaUpper (n+1)) :=
    strictAnti_nat_of_succ_lt (fun n => gammaUpper_step (Nat.succ_pos n))
  exact ⟨hm.monotone.ge_of_tendsto (gammaLower_tendsto.comp (tendsto_add_atTop_nat 1)) n,
    ha.antitone.le_of_tendsto (gammaUpper_tendsto.comp (tendsto_add_atTop_nat 1)) n⟩

theorem euler_gamma_enclosure :
    (57721565/10^8 : ℝ) < Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant < 57721568/10^8 := by
  have h := gamma_accelerated_squeeze 31
  have hlog : Real.log (32 : ℝ) = 5*Real.log 2 := by
    rw [show (32 : ℝ) = 2^5 by norm_num, Real.log_pow]
    norm_num
  norm_num [gammaLower, gammaUpper, harmonic, Finset.sum_range_succ] at h
  rw [hlog] at h
  have h2 := Real.log_two_near_10
  obtain ⟨ha,hb⟩ := abs_le.mp h2
  constructor <;> linarith

theorem exp_gamma_lower_certificate :
    (561459/10^6 : ℝ) < Real.exp (-(57721568/10^8 : ℝ)) := by
  have h : (561459/10^6 : ℝ) < Real.exp (-(57721568/10^8 : ℝ)) ∧
      Real.exp (-(57721568/10^8 : ℝ)) < (561460/10^6 : ℝ) := by
    apply exp_bounds_from_series 12 <;>
      norm_num [Finset.sum_range_succ, Nat.factorial] <;>
      (rw [abs_of_pos (by norm_num)]; norm_num)
  exact h.1

theorem exp_gamma_upper_certificate :
    Real.exp (-(57721565/10^8 : ℝ)) < (561460/10^6 : ℝ) := by
  have h : (561459/10^6 : ℝ) < Real.exp (-(57721565/10^8 : ℝ)) ∧
      Real.exp (-(57721565/10^8 : ℝ)) < (561460/10^6 : ℝ) := by
    apply exp_bounds_from_series 12 <;>
      norm_num [Finset.sum_range_succ, Nat.factorial] <;>
      (rw [abs_of_pos (by norm_num)]; norm_num)
  exact h.2

theorem exp_euler_gamma_enclosure :
    (561459/10^6 : ℝ) < Real.exp (-Real.eulerMascheroniConstant) ∧
      Real.exp (-Real.eulerMascheroniConstant) < 561460/10^6 := by
  constructor
  · exact exp_gamma_lower_certificate.trans (Real.exp_lt_exp.mpr (neg_lt_neg euler_gamma_enclosure.2))
  · exact (Real.exp_lt_exp.mpr (neg_lt_neg euler_gamma_enclosure.1)).trans exp_gamma_upper_certificate

end Oppermann
