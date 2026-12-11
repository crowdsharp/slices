import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Reservoir Sampling Expected Overwrite Logarithmic Prefactor (∑_{t=k+1}^N k/t ≤ C · k ln(N/k)) (`reservoir-expected-replacements-log-factor`):
    Smallest universal constant C ≥ 1 such that ∑_{t=k+1}^N (k / t) ≤ C · k · ln(N / k) for all 1 ≤ k < N. -/
def ReservoirExpectedReplacementsLogBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (k N : ℕ), 1 ≤ k → k < N →
    (∑ t ∈ Finset.Icc (k + 1) N, ((k : ℝ) / (t : ℝ))) ≤
      C * (k : ℝ) * Real.log ((N : ℝ) / (k : ℝ))

end SharpBounds

namespace SharpBounds
private theorem tail : ∀ k N : ℕ, 1≤k → k≤N → (∑ t∈Finset.Icc (k+1) N,1/(t:ℝ)) ≤ Real.log ((N:ℝ)/k) := by
  intro k N hk hN
  induction N, hN using Nat.le_induction with
  | base => simp [Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self k),div_self (show (k:ℝ)≠0 by positivity)]
  | succ N kn ih =>
    have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have kp : (0:ℝ)<k := by positivity
    have pp : (0:ℝ)<N+1 := by positivity
    have h := Real.one_sub_inv_le_log_of_pos (div_pos pp hp)
    have t : 1-(((N:ℝ)+1)/N)⁻¹=1/(N+1) := by field_simp; ring
    rw [t,Real.log_div pp.ne' hp.ne'] at h
    rw [Real.log_div hp.ne' kp.ne'] at ih
    rw [show Finset.Icc (k+1) (N+1)=insert (N+1) (Finset.Icc (k+1) N) from by ext j; simp; omega,
      Finset.sum_insert (by simp)]
    push_cast
    rw [Real.log_div pp.ne' kp.ne']
    linarith
theorem target_bound : ReservoirExpectedReplacementsLogBound (1) := by
  refine ⟨by norm_num,?_⟩
  intro k N hk hn
  simpa [Finset.mul_sum, div_eq_mul_inv,mul_assoc] using mul_le_mul_of_nonneg_left (tail k N hk hn.le) (Nat.cast_nonneg k)
end SharpBounds

#print axioms SharpBounds.target_bound
