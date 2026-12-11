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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b44-markov-interior-branch-194-witness/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Interior Markov Number z ≤ C Off Both Fibonacci (x = 1) and Pell (x = 2) Boundary Branches (194) (`min{z : exists 3 <= x <= y <= z, x^2 + y^2 + z^2 = 3*x*y*z} <= C  (433 -> sharp 194)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ x ∈ Finset.Icc 3 500, ∃ y ∈ Finset.Icc x 500, ∃ z ∈ Finset.Icc y 500, x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z ∧ ((z : ℕ) : ℝ) ≤ C

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (194) := by
  unfold target_pred
  exact ⟨5,by decide,13,by decide,194,by decide,by norm_num,by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
