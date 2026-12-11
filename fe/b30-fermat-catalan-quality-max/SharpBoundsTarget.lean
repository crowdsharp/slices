import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (q : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fe/b30-fermat-catalan-quality-max/ (exclude .lake/) -/


namespace SharpBounds

/-- Certified abc quality `q`: there exists a coprime triple `a + b = c` (`a, b ≥ 1`) with `log c ≥ q · log rad(abc)`. -/
def target_pred (q : ℝ) : Prop :=
  1 < q ∧ ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = c ∧ Nat.Coprime a b ∧
    q * Real.log ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ≤ Real.log (c : ℝ)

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

private theorem certLarge_scaled : (428233107326/1000000000000:ℝ) ≤ Real.log (6436343/4194304) ∧
    Real.log (6436343/4194304) ≤ (428233107327/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem certLarge : (15677471079643/1000000000000:ℝ) ≤ Real.log (6436343/1) ∧
    Real.log (6436343/1) ≤ (15677471079648/1000000000000:ℝ) := by
  rw [show (6436343/1:ℝ) = 2^22*(6436343/4194304) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [certLarge_scaled.1,log_two_bounds.1]
  · linarith only [certLarge_scaled.2,log_two_bounds.2]

private theorem certRad_scaled : (607688220107/1000000000000:ℝ) ≤ Real.log (7521/4096) ∧
    Real.log (7521/4096) ≤ (607688220108/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem certRad : (9618601567384/1000000000000:ℝ) ≤ Real.log (15042/1) ∧
    Real.log (15042/1) ≤ (9618601567389/1000000000000:ℝ) := by
  rw [show (15042/1:ℝ) = 2^13*(7521/4096) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [certRad_scaled.1,log_two_bounds.1]
  · linarith only [certRad_scaled.2,log_two_bounds.2]

theorem target_bound : target_pred (162991/100000) := by
  refine ⟨by norm_num, 2, 3^10*109, 23^5, by norm_num, by norm_num,
    by norm_num, by norm_num [Nat.Coprime], ?_⟩
  have hf : (2 * (3^10 * 109) * 23^5 : ℕ).primeFactors = {2,3,109,23} := by
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_pow _ (by norm_num),
      Nat.primeFactors_pow _ (by norm_num)]
    simp only [(show Nat.Prime 2 by norm_num).primeFactors,
      (show Nat.Prime 3 by norm_num).primeFactors,(show Nat.Prime 109 by norm_num).primeFactors,
      (show Nat.Prime 23 by norm_num).primeFactors]
    decide
  have hprod : (∏ p ∈ ({2,3,109,23} : Finset ℕ), p) = 15042 := by decide
  rw [hf,hprod]
  norm_num only [Nat.cast_ofNat, Nat.cast_pow]
  linarith only [certLarge.1,certRad.2]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
