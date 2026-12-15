import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ja/b141-jacobi-r4-n13/ (exclude .lake/) -/


namespace SharpBounds

/-- Jacobi Four-Square Count r₄(13) (n = 13). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((8 * ∑ d ∈ Finset.filter (fun d => ¬(4 ∣ d)) (Nat.divisors 13), d : ℕ) : ℝ)

theorem target_bound : target_pred (112) := by
  unfold target_pred
  have h : (8 * ∑ d ∈ Finset.filter (fun d => ¬(4 ∣ d)) (Nat.divisors 13), d : ℕ) = 112 := by
    decide +kernel
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
