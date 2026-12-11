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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under we/b46-weak-giuga-third-composite-1722-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Third Composite Weak Giuga Number n₃ ≤ C Beyond {30, 858} (1,722 = 2 × 3 × 7 × 41) (`min{n > 858 composite sqfree : forall p | n prime, p | (n / p - 1)} <= C  (66198 -> sharp 1722)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n ∈ Finset.Icc 859 3000, ¬ Nat.Prime n ∧ Squarefree n ∧ (∀ p ∈ n.primeFactors, (n / p - 1) % p = 0) ∧ ((n : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (1722) := by
  have hf : (1722 : ℕ).primeFactorsList = [2, 3, 7, 41] := by
    simp only [Nat.primeFactorsList_ofNat]
  refine ⟨1722, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by norm_num, ?_, ?_, le_rfl⟩
  · rw [Nat.squarefree_iff_nodup_primeFactorsList (by decide), hf]
    decide
  · intro p hp
    rw [Nat.mem_primeFactors_iff_mem_primeFactorsList, hf] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
