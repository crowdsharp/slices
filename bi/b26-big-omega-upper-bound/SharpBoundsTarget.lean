import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b26-big-omega-upper-bound/ (exclude .lake/) -/


namespace SharpBounds

def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    (n.primeFactorsList.length : ℝ) ≤ C * (Real.log (n : ℝ) / Real.log 2)

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num,?_⟩
  intro n hn
  have h := List.pow_length_le_prod n.primeFactorsList 2
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
  rw [Nat.prod_primeFactorsList (by omega : n≠0)] at h
  have hr : (2:ℝ)^n.primeFactorsList.length ≤ (n:ℝ) := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hl
  rw [one_mul]
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 hl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
