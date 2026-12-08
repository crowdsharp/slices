module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ta/b102-taxicab-4104/ (exclude .lake/) -/


namespace SharpBounds

/-- Two-Way Sum-of-Cubes (Taxicab) Witness 4104 = 2³+16³ = 9³+15³ (Two distinct representations of 4104 as a sum of two positive cubes). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ a b c d : ℕ, a < b ∧ c < d ∧ a < c ∧
    a ^ 3 + b ^ 3 = 4104 ∧ c ^ 3 + d ^ 3 = 4104 ∧ (4104 : ℝ) ≤ C

theorem target_bound : target_pred (4104) := by
  unfold target_pred
  refine ⟨2, 16, 9, 15, ?_⟩
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
