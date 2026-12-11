module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ex/b188-ext-hamming-rate-r20/ (exclude .lake/) -/


namespace SharpBounds

/-- Extended Hamming Code Rate (r = 20) (n = 2^20, d = 4). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((2 ^ 20 - 20 - 1 : ℕ) : ℝ) / ((2 ^ 20 : ℕ) : ℝ)

theorem target_bound : target_pred (1048555 / 1048576) := by
  norm_num only [target_pred]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
