import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Simproc.Factors

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under we/b43-weak-giuga-second-composite-858/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Second Composite Weak Giuga Number n > 30 Satisfying ∀ p ∣ n, p ∣ (n/p − 1) (n ≤ C) (`min{n > 30 composite sqfree : forall p | n prime, p | (n / p - 1)} <= C  (1722 -> sharp 858)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n : ℕ, 30 < n ∧ ¬ Nat.Prime n ∧ Squarefree n ∧ (∀ p ∈ (Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ∣ n), p ∣ (n / p - 1)) ∧ (n : ℝ) ≤ C

theorem target_bound : target_pred (858) := by
  have hf : (858 : ℕ).primeFactorsList = [2, 3, 11, 13] := by
    simp only [Nat.primeFactorsList_ofNat]
  refine ⟨858, by decide, by norm_num, ?_, ?_, le_rfl⟩
  · rw [Nat.squarefree_iff_nodup_primeFactorsList (by decide), hf]
    decide
  · intro p hp
    have hp' := (Nat.mem_primeFactors_of_ne_zero (by decide)).mpr (Finset.mem_filter.mp hp).2
    rw [Nat.mem_primeFactors_iff_mem_primeFactorsList, hf] at hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl <;> decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
