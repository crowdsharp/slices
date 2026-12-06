import JacobsthalFormal.MertensDirichletBoundaryV224
import JacobsthalFormal.MertensLaplaceKernelsV224

/-! An exact exponential integral representation of the prime Dirichlet sum.
The strict harmonic cutoff matches the open exponential tails pointwise. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section

def mertensPrimeLaplaceTerm (ε : ℝ) (p : ℕ) (x : ℝ) : ℝ :=
  (Ioi (ε*Real.log p)).indicator (fun x => supportPrimeReciprocal p*Real.exp (-x)) x

theorem mertensPrimeLaplaceTerm_nonneg (ε : ℝ) (p : ℕ) (x : ℝ) :
    0 ≤ mertensPrimeLaplaceTerm ε p x := by
  unfold mertensPrimeLaplaceTerm
  apply Set.indicator_nonneg
  intro y _
  unfold supportPrimeReciprocal
  split_ifs <;> positivity

theorem mertensPrimeLaplaceTerm_integrable (ε : ℝ) (p : ℕ) :
    IntegrableOn (mertensPrimeLaplaceTerm ε p) (Ioi 0) :=
  ((mertens_exp_neg_integrable 0).const_mul (supportPrimeReciprocal p)).indicator measurableSet_Ioi

theorem mertensPrimeLaplaceTerm_integral {ε : ℝ} (hε : 0 < ε) (p : ℕ) :
    (∫ x : ℝ in Ioi 0, mertensPrimeLaplaceTerm ε p x) =
      mertensPrimeDirichletTerm (1+ε) p := by
  by_cases hp : p.Prime
  · have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have ha : 0 ≤ ε*Real.log p := mul_nonneg hε.le (Real.log_pos hp1).le
    have he : Ioi (0:ℝ) ∩ Ioi (ε*Real.log p) = Ioi (ε*Real.log p) :=
      inter_eq_right.mpr (Ioi_subset_Ioi ha)
    simp only [mertensPrimeLaplaceTerm, setIntegral_indicator measurableSet_Ioi, he,
      MeasureTheory.integral_const_mul, integral_exp_neg_Ioi, supportPrimeReciprocal,
      mertensPrimeDirichletTerm, if_pos hp]
    have hpow : Real.exp (-(ε*Real.log p)) = (p:ℝ)^(-ε) := by
      rw [Real.rpow_def_of_pos hp0]
      congr 1
      ring
    rw [hpow, one_div, ← Real.rpow_neg_one, ← Real.rpow_add hp0]
    congr 1
    ring
  · simp [mertensPrimeLaplaceTerm, supportPrimeReciprocal, mertensPrimeDirichletTerm, hp]

private theorem threshold_iff {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (x : ℝ) :
    ε*Real.log p < x ↔ (p:ℝ) < Real.exp (x/ε) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [← Real.log_lt_iff_lt_exp hp0, lt_div_iff₀ hε, mul_comm]

/-- There are only finitely many nonzero prime tails at any fixed x. -/
theorem mertensPrimeLaplaceTerm_tsum {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (∑' p, mertensPrimeLaplaceTerm ε p x) =
      mertensPrimeHarmonicBelow (Real.exp (x/ε))*Real.exp (-x) := by
  let N := Nat.ceil (Real.exp (x/ε))
  have hzero : ∀ p ∉ Finset.range N, mertensPrimeLaplaceTerm ε p x = 0 := by
    intro p hp
    by_cases hprime : p.Prime
    · have hn : ¬ (p:ℝ) < Real.exp (x/ε) := by
        simpa only [Finset.mem_range, N, Nat.lt_ceil] using hp
      have ht : x ∉ Ioi (ε*Real.log p) := by
        simpa only [mem_Ioi, threshold_iff hε hprime x] using hn
      exact Set.indicator_of_notMem ht _
    · simp [mertensPrimeLaplaceTerm, supportPrimeReciprocal, hprime]
  rw [tsum_eq_sum hzero]
  unfold mertensPrimeHarmonicBelow mertensPrimeHarmonicPrefix
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hprime : p.Prime
  · have ht : x ∈ Ioi (ε*Real.log p) := by
      rw [mem_Ioi, threshold_iff hε hprime x]
      exact Nat.lt_ceil.mp (Finset.mem_range.mp hp)
    exact Set.indicator_of_mem ht _
  · simp [mertensPrimeLaplaceTerm, supportPrimeReciprocal, hprime]

/-- Actual prime Dirichlet sum as the integral of the actual strict harmonic sum. -/
theorem mertensPrimeDirichlet_laplace_identity {ε : ℝ} (hε : 0 < ε) :
    mertensPrimeDirichletSum (1+ε) =
      ∫ x : ℝ in Ioi 0, mertensPrimeHarmonicBelow (Real.exp (x/ε))*Real.exp (-x) := by
  have hs : Summable (fun p => ∫ x : ℝ in Ioi 0, ‖mertensPrimeLaplaceTerm ε p x‖) := by
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (mertensPrimeLaplaceTerm_nonneg _ _ _),
      mertensPrimeLaplaceTerm_integral hε]
    exact mertensPrimeDirichletTerm_summable (by linarith)
  have h := integral_tsum_of_summable_integral_norm (mertensPrimeLaplaceTerm_integrable ε) hs
  simpa only [mertensPrimeLaplaceTerm_integral hε, mertensPrimeLaplaceTerm_tsum hε,
    mertensPrimeDirichletSum] using h

theorem mertensPrimeHarmonicBelow_measurable : Measurable mertensPrimeHarmonicBelow :=
  (measurable_of_countable mertensPrimeHarmonicPrefix).comp Nat.measurable_ceil

end
end JacobsthalFormal
