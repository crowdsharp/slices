module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ta/b102-taxicab-20683/ (exclude .lake/) -/


namespace SharpBounds

/-- Two-Way Sum-of-Cubes (Taxicab) Witness 20683 = 10³+27³ = 19³+24³ (Two distinct representations of 20683 as a sum of two positive cubes). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ a b c d : ℕ, a < b ∧ c < d ∧ a < c ∧
    a ^ 3 + b ^ 3 = 20683 ∧ c ^ 3 + d ^ 3 = 20683 ∧ (20683 : ℝ) ≤ C

theorem target_bound : target_pred (20683) := by
  unfold target_pred
  refine ⟨10, 27, 19, 24, ?_⟩
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
