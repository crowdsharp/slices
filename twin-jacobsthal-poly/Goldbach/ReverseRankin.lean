import Goldbach.CandidateAdjustment

/-! The finite Reverse-Rankin bound used by the second analytic kernel branch.
The Euler moment identity and tail inequality are proved, not assumed. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogDP

theorem support_product_rpow (d : Finset ℕ) (σ : ℝ) :
    (∏ p ∈ d, (p : ℝ))^σ = ∏ p ∈ d, (p : ℝ)^σ := by
  induction d using Finset.induction_on with
  | empty => simp
  | @insert p d hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      Real.mul_rpow (Nat.cast_nonneg p) (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)), ih]

theorem tilted_support_moment (P : Finset ℕ) (h : ℕ → ℝ) (σ : ℝ) :
    (∑ d ∈ P.powerset, (∏ p ∈ d, h p)*(∏ p ∈ d, (p : ℝ))^σ) =
      eulerMass P (fun p => h p*(p : ℝ)^σ) := by
  rw [← powerset_weight_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.prod_mul_distrib, support_product_rpow]

/-- Markov's finite tail bound, evaluated as an exact Euler product. -/
theorem support_tail_rankin {P : Finset ℕ} {h : ℕ → ℝ}
    (hh : ∀ p ∈ P, 0 ≤ h p) {W σ : ℝ} (hW : 0 < W) (hσ : 0 ≤ σ) :
    eulerMass P h - supportSum P h W ≤
      W^(-σ)*eulerMass P (fun p => h p*(p : ℝ)^σ) := by
  rw [← powerset_weight_sum, supportSum, ← Finset.sum_sub_distrib,
    ← tilted_support_moment, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  have hH : 0 ≤ ∏ p ∈ d, h p :=
    Finset.prod_nonneg (fun p hp => hh p (Finset.mem_powerset.mp hd hp))
  have hpow : 0 ≤ (∏ p ∈ d, (p : ℝ))^σ :=
    Real.rpow_nonneg (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) _
  have hWp := Real.rpow_pos_of_pos hW σ
  by_cases hcut : (∏ p ∈ d, (p : ℝ)) ≤ W
  · rw [if_pos hcut, sub_self]
    exact mul_nonneg (Real.rpow_nonneg hW.le _) (mul_nonneg hH hpow)
  · rw [if_neg hcut, sub_zero, Real.rpow_neg hW.le]
    have hm := Real.rpow_le_rpow hW.le (le_of_lt (lt_of_not_ge hcut)) hσ
    have hratio : 1 ≤ (W^σ)⁻¹*(∏ p ∈ d, (p : ℝ))^σ := by
      rw [mul_comm, ← div_eq_mul_inv]
      exact (one_le_div hWp).mpr hm
    nlinarith

def rankinFactor (p : ℕ) (σ : ℝ) : ℝ := 1+2*((p : ℝ)^σ-1)/(p : ℝ)
def rankinProduct (P : Finset ℕ) (σ : ℝ) : ℝ := ∏ p ∈ P, rankinFactor p σ

theorem tilted_local_identity {p : ℕ} (hp : 3 ≤ p) (x : ℝ) :
    (1-2/(p : ℝ))*(1+jWeight p*x) = 1+2*(x-1)/(p : ℝ) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp2 : (p : ℝ)-2 ≠ 0 := by linarith
  unfold jWeight
  field_simp
  ring

theorem normalized_tilted_mass {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p) (σ : ℝ) :
    sieveDensity P * eulerMass P (fun p => jWeight p*(p : ℝ)^σ) = rankinProduct P σ := by
  unfold sieveDensity eulerMass rankinProduct rankinFactor
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun p hp => tilted_local_identity (hP p hp) _)

/-- The paper's Reverse-Rankin inequality, with arbitrary real positive cutoff. -/
theorem reverse_rankin {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    {W σ : ℝ} (hW : 0 < W) (hσ : 0 ≤ σ) :
    1-W^(-σ)*rankinProduct P σ ≤ normalizedJ P W := by
  have ht := support_tail_rankin (fun p hp => jWeight_nonneg (hP p hp)) hW hσ
  have hd := (sieveDensity_pos hP).le
  have hm := mul_le_mul_of_nonneg_left ht hd
  have he := normalized_tilted_mass hP σ
  have hnorm := density_euler_identity hP
  rw [mul_sub, hnorm, mul_left_comm (sieveDensity P) (W^(-σ)), he] at hm
  unfold normalizedJ
  linarith

theorem rankinFactor_pos {p : ℕ} (hp : 3 ≤ p) (σ : ℝ) : 0 < rankinFactor p σ := by
  rw [rankinFactor, ← tilted_local_identity hp]
  have hn := mul_nonneg (jWeight_nonneg hp) (Real.rpow_nonneg (Nat.cast_nonneg p) σ)
  exact mul_pos (density_factor_pos hp) (by linarith)

theorem rankinProduct_pos {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p) (σ : ℝ) :
    0 < rankinProduct P σ := Finset.prod_pos (fun p hp => rankinFactor_pos (hP p hp) σ)

/-- The exact logarithmic statistic bounded by the numerical kernel. -/
def rankinLog (P : Finset ℕ) (σ : ℝ) : ℝ := ∑ p ∈ P, Real.log (rankinFactor p σ)

theorem rankinProduct_eq_exp {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p) (σ : ℝ) :
    rankinProduct P σ = Real.exp (rankinLog P σ) := by
  rw [rankinLog, ← Real.log_prod P (fun p => rankinFactor p σ)
    (fun p hp => ne_of_gt (rankinFactor_pos (hP p hp) σ))]
  exact (Real.exp_log (rankinProduct_pos hP σ)).symm

theorem rankin_tail_eq_exp {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    {W : ℝ} (hW : 0 < W) (σ : ℝ) :
    W^(-σ)*rankinProduct P σ = Real.exp (rankinLog P σ-σ*Real.log W) := by
  rw [rankinProduct_eq_exp hP, Real.rpow_def_of_pos hW, ← Real.exp_add]
  congr 1
  ring

/-- Only the prime-log upper bound remains as an analytic input. -/
theorem reverse_rankin_log_bound {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    {W σ C : ℝ} (hW : 0 < W) (hσ : 0 ≤ σ) (hC : rankinLog P σ ≤ C) :
    1-Real.exp (C-σ*Real.log W) ≤ normalizedJ P W := by
  have hr := reverse_rankin hP hW hσ
  rw [rankin_tail_eq_exp hP hW] at hr
  have he := Real.exp_le_exp.mpr (sub_le_sub_right hC (σ*Real.log W))
  linarith

/-- W=z^u and sigma=alpha/log(z) give precisely the exponent C-alpha*u. -/
theorem reverse_rankin_scaled {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    {z α u : ℝ} (hz : 1 < z) (hα : 0 ≤ α) :
    1-Real.exp (rankinLog P (α/Real.log z)-α*u) ≤ normalizedJ P (z^u) := by
  have hz0 : 0 < z := by linarith
  have hl := Real.log_pos hz
  have he : (α/Real.log z)*Real.log (z^u) = α*u := by
    rw [Real.log_rpow hz0]
    field_simp
    ring
  have hr := reverse_rankin_log_bound hP (Real.rpow_pos_of_pos hz0 u)
    (div_nonneg hα hl.le) (le_refl (rankinLog P (α/Real.log z)))
  simpa only [he] using hr

/-- A bounded logarithmic moment at a smaller exponent supplies the kernel candidate. -/
theorem rankin_kernel_candidate {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    {z α u W C : ℝ} (hz : 1 < z) (hα : 0 ≤ α) (hW : z^u ≤ W)
    (hC : rankinLog P (α/Real.log z) ≤ C) :
    1-Real.exp (C-α*u) ≤ normalizedJ P W := by
  have hr := reverse_rankin_scaled hP hz hα (u := u)
  have he := Real.exp_le_exp.mpr (sub_le_sub_right hC (α*u))
  exact (show 1-Real.exp (C-α*u) ≤ normalizedJ P (z^u) by linarith).trans
    (normalizedJ_mono_cutoff hP hW)

end LogDP
end Goldbach
