import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ar/b76-art-gallery-chvatal/ (exclude .lake/) -/


namespace SharpBounds

/-- Chvátal art gallery guard density ceiling: `∀ n ≥ 3, (n / 3 : ℕ) / n ≤ C` (`1/3`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ((n / 3 : ℕ) : ℝ) / (n : ℝ) ≤ C

theorem target_bound : target_pred (1/3) := by
  intro n hn
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  apply (div_le_iff₀ hp).2
  have h : ((n/3:ℕ):ℝ)*3 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 3
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
