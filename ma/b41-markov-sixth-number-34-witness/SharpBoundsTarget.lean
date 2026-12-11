module

public import Mathlib.Algebra.BigOperators.Fin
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b41-markov-sixth-number-34-witness/ (exclude .lake/) -/


namespace SharpBounds

/-- Sixth Markov Number m₆ ≤ C Solving a² + b² + m² = 3abm Beyond {1, 2, 5, 13, 29} (`min{m > 29 : exists 1 <= a <= b <= m, a^2 + b^2 + m^2 = 3*a*b*m} <= C  (89 -> sharp 34)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a b m : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ m ∧ 29 < m ∧ a ^ 2 + b ^ 2 + m ^ 2 = 3 * a * b * m ∧ (m : ℝ) ≤ C

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (34) := by
  unfold target_pred
  exact ⟨1,13,34,by decide,by decide,by decide,by decide,by norm_num,by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
