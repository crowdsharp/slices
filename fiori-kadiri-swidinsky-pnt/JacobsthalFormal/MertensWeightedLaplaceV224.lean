import JacobsthalFormal.MertensWeightedDirichletV224
import JacobsthalFormal.MertensWeightedAnalyticLimitV224

/-! Exact Laplace representation of the log-weighted prime Dirichlet sum.
Closed exponential tails preserve the existing inclusive finite endpoints. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Filter Set
open scoped BigOperators Topology
noncomputable section

def mertensWeightedLaplaceTerm (ε : ℝ) (p : ℕ) (x : ℝ) : ℝ :=
  (Ici (ε*Real.log p)).indicator (fun x => primeLogWeight p*Real.exp (-x)) x

private theorem primeLogWeight_nonnegative (p : ℕ) : 0 ≤ primeLogWeight p := by
  unfold primeLogWeight
  split_ifs with hp
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) (Nat.cast_nonneg p)
  · rfl

theorem mertensWeightedLaplaceTerm_nonneg (ε : ℝ) (p : ℕ) (x : ℝ) :
    0 ≤ mertensWeightedLaplaceTerm ε p x := by
  unfold mertensWeightedLaplaceTerm
  exact Set.indicator_nonneg (fun _ _ => mul_nonneg (primeLogWeight_nonnegative p) (Real.exp_pos _).le) _

theorem mertensWeightedLaplaceTerm_integrable (ε : ℝ) (p : ℕ) :
    IntegrableOn (mertensWeightedLaplaceTerm ε p) (Ioi 0) :=
  ((mertens_exp_neg_integrable 0).const_mul (primeLogWeight p)).indicator measurableSet_Ici

theorem mertensWeightedLaplaceTerm_integral {ε : ℝ} (hε : 0 < ε) (p : ℕ) :
    (∫ x : ℝ in Ioi 0, mertensWeightedLaplaceTerm ε p x) =
      mertensWeightedDirichletTerm (1+ε) p := by
  by_cases hp : p.Prime
  · have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have ha : 0 < ε*Real.log p := mul_pos hε (Real.log_pos hp1)
    have he : Ioi (0:ℝ) ∩ Ici (ε*Real.log p) = Ici (ε*Real.log p) :=
      inter_eq_right.mpr (fun _ hx => ha.trans_le hx)
    simp only [mertensWeightedLaplaceTerm, setIntegral_indicator measurableSet_Ici, he,
      MeasureTheory.integral_const_mul, integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi,
      primeLogWeight, mertensWeightedDirichletTerm, if_pos hp]
    have hpow : Real.exp (-(ε*Real.log p)) = (p:ℝ)^(-ε) := by
      rw [Real.rpow_def_of_pos hp0]
      congr 1
      ring
    rw [hpow, div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hp0]
    congr 1
    ring
  · simp [mertensWeightedLaplaceTerm, primeLogWeight, mertensWeightedDirichletTerm, hp]

private theorem threshold_le_iff {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (x : ℝ) :
    ε*Real.log p ≤ x ↔ (p:ℝ) ≤ Real.exp (x/ε) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [← Real.log_le_iff_le_exp hp0, le_div_iff₀ hε, mul_comm]

/-- The closed threshold exactly matches the project's inclusive prime sum. -/
theorem mertensWeightedLaplaceTerm_tsum {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (∑' p, mertensWeightedLaplaceTerm ε p x) =
      supportCumulative primeLogWeight (Real.exp (x/ε))*Real.exp (-x) := by
  let N := ⌊Real.exp (x/ε)⌋₊+1
  have hzero : ∀ p ∉ Finset.range N, mertensWeightedLaplaceTerm ε p x = 0 := by
    intro p hp
    by_cases hprime : p.Prime
    · have hn : ¬ (p:ℝ) ≤ Real.exp (x/ε) := by
        rw [← Nat.le_floor_iff (Real.exp_pos _).le]
        simpa only [Finset.mem_range, N, Nat.lt_succ_iff] using hp
      have ht : x ∉ Ici (ε*Real.log p) := by
        simpa only [mem_Ici, threshold_le_iff hε hprime x] using hn
      exact Set.indicator_of_notMem ht _
    · simp [mertensWeightedLaplaceTerm, primeLogWeight, hprime]
  have hrange : Finset.Icc 0 ⌊Real.exp (x/ε)⌋₊ = Finset.range N := by
    ext p
    simp only [Finset.mem_Icc, Finset.mem_range, N]
    omega
  rw [tsum_eq_sum hzero, supportCumulative, hrange, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hprime : p.Prime
  · have ht : x ∈ Ici (ε*Real.log p) := by
      rw [mem_Ici, threshold_le_iff hε hprime x]
      apply (Nat.le_floor_iff (Real.exp_pos _).le).mp
      have := Finset.mem_range.mp hp
      dsimp [N] at this
      omega
    exact Set.indicator_of_mem ht _
  · simp [mertensWeightedLaplaceTerm, primeLogWeight, hprime]

/-- Absolute summability justifies interchanging the actual prime series and integral. -/
theorem mertensWeightedDirichlet_laplace_identity {ε : ℝ} (hε : 0 < ε) :
    mertensWeightedDirichletSum (1+ε) =
      ∫ x : ℝ in Ioi 0, supportCumulative primeLogWeight (Real.exp (x/ε))*Real.exp (-x) := by
  have hs : Summable (fun p => ∫ x : ℝ in Ioi 0, ‖mertensWeightedLaplaceTerm ε p x‖) := by
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (mertensWeightedLaplaceTerm_nonneg _ _ _),
      mertensWeightedLaplaceTerm_integral hε]
    exact mertensWeightedDirichletTerm_summable (by linarith)
  have h := integral_tsum_of_summable_integral_norm (mertensWeightedLaplaceTerm_integrable ε) hs
  simpa only [mertensWeightedLaplaceTerm_integral hε, mertensWeightedLaplaceTerm_tsum hε,
    mertensWeightedDirichletSum] using h

end
end JacobsthalFormal
