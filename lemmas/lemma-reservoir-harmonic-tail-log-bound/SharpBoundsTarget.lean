import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Integral Comparison Bound on Expected Reservoir Replacements (∑_{t=k+1}^N 1/t ≤ ln(N / k)) (`lemma-reservoir-harmonic-tail-log-bound`): Proves by telescoping 1/t ≤ ln(t) − ln(t − 1) (from 1 − 1/t ≤ ln(t/(t−1)) via exp(x) ≥ 1 + x) that the expected number of post-initialization reservoir overwrites k ∑_{t=k+1}^N 1/t never exceeds k ln(N / k). -/
def lemma_reservoir_harmonic_tail_log_bound_spec : Prop :=
  ∀ (k N : ℕ), 1 ≤ k → k ≤ N →
    (∑ t ∈ Finset.Icc (k + 1) N, (1 / (t : ℝ))) ≤ Real.log ((N : ℝ) / (k : ℝ))

theorem target_lemma : lemma_reservoir_harmonic_tail_log_bound_spec := by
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

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
