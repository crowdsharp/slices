import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fe/b36-fermat-catalan-zagier-solution-height-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Log₁₀ Height Floor of Known Coprime Fermat–Catalan Solutions: log₁₀(c^z) ≥ C (`exists coprime a^x + b^y = c^z with 1/x + 1/y + 1/z < 1, log_10(c^z) >= C  (17^7 + 76271^3 = 21063928^2 -> 14.647...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a b c x y z : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧ Nat.Coprime a b ∧ (1 : ℝ) / (x : ℝ) + 1 / (y : ℝ) + 1 / (z : ℝ) < 1 ∧ a ^ x + b ^ y = c ^ z ∧ C * Real.log 10 ≤ Real.log ((c : ℝ) ^ z)

private theorem log_bracket_of_series (q l u : ℝ) (hq : 1 ≤ q)
    (hlo : l ≤ 2*∑ j ∈ Finset.range 16, ((q-1)/(q+1))^(2*j+1)/(2*j+1))
    (hhi : 2*((∑ j ∈ Finset.range 16, ((q-1)/(q+1))^(2*j+1)/(2*j+1)) +
      ((q-1)/(q+1))^33/(1-((q-1)/(q+1))^2)) ≤ u) :
    l ≤ Real.log q ∧ Real.log q ≤ u := by
  let z := (q-1)/(q+1)
  have hden : 0 < q+1 := by linarith
  have h0 : 0 ≤ z := div_nonneg (by linarith) hden.le
  have h1 : z < 1 := (div_lt_iff₀ hden).2 (by linarith)
  have heq : (1+z)/(1-z) = q := by
    have hj : 1-z ≠ 0 := by linarith
    apply (div_eq_iff hj).2
    dsimp only [z]
    field_simp [hden.ne']
    ring
  have hl := Real.sum_range_le_log_div h0 h1 16
  have hu := Real.log_div_le_sum_range_add h0 h1 16
  rw [heq] at hl hu
  constructor <;> linarith only [hl, hu, hlo, hhi]

private theorem log_two_bounds : (0.693147180559945 : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (0.693147180559946 : ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem certHeight_scaled : (472062454863/1000000000000:ℝ) ≤ Real.log (902576261010649/562949953421312) ∧
    Real.log (902576261010649/562949953421312) ≤ (472062454864/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem certHeight : (34436274302298/1000000000000:ℝ) ≤ Real.log (902576261010649/1) ∧
    Real.log (902576261010649/1) ≤ (34436274302303/1000000000000:ℝ) := by
  rw [show (902576261010649/1:ℝ) = 2^49*(902576261010649/562949953421312) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [certHeight_scaled.1,log_two_bounds.1]
  · linarith only [certHeight_scaled.2,log_two_bounds.2]

private theorem certTen_scaled : (223143551314/1000000000000:ℝ) ≤ Real.log (5/4) ∧
    Real.log (5/4) ≤ (223143551315/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem certTen : (2302585092992/1000000000000:ℝ) ≤ Real.log (10/1) ∧
    Real.log (10/1) ≤ (2302585092997/1000000000000:ℝ) := by
  rw [show (10/1:ℝ) = 2^3*(5/4) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [certTen_scaled.1,log_two_bounds.1]
  · linarith only [certTen_scaled.2,log_two_bounds.2]

theorem target_bound : target_pred (149/10) := by
  refine ⟨43,96222,30042907,8,3,2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num [Nat.Coprime], by norm_num, by norm_num, ?_⟩
  rw [show ((30042907:ℕ):ℝ)^(2:ℕ) = 902576261010649 by norm_num]
  linarith only [certHeight.1,certTen.2]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
