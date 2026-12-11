module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b44-markov-seventh-number-89-witness/ (exclude .lake/) -/


namespace SharpBounds

/-- Seventh Markov Number m₇ ≤ C Beyond {1, 2, 5, 13, 29, 34} (Fibonacci Triple (1, 34, 89)) (`min{z > 34 : exists 1 <= x <= y <= z, x^2 + y^2 + z^2 = 3*x*y*z} <= C  (169 -> sharp 89)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ x ∈ Finset.Icc 1 200, ∃ y ∈ Finset.Icc x 200, ∃ z ∈ Finset.Icc 35 200, x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z ∧ ((z : ℕ) : ℝ) ≤ C

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (89) := by
  unfold target_pred
  exact ⟨1,by decide,34,by decide,89,by decide,by norm_num,by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
