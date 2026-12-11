module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fe/b92-fermat-two-squares-149/ (exclude .lake/) -/


namespace SharpBounds

/-- Fermat Two-Square Representation 149 = 7² + 10² (max leg ≤ C) (Unique Fermat sum-of-two-squares witness for p = 149 ≡ 1 (mod 4)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ a b : ℕ, a ^ 2 + b ^ 2 = 149 ∧ (b : ℝ) ≤ C

theorem target_bound : target_pred (12) := by
  unfold target_pred
  refine ⟨7, 10, ?_⟩
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
