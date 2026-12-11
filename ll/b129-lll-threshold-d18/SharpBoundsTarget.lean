module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ll/b129-lll-threshold-d18/ (exclude .lake/) -/


namespace SharpBounds

/-- Symmetric Lovász Local Lemma Threshold at Degree d = 18: 1/(e·19) ≥ C (≈ 0.0194) (Symmetric LLL bad-event probability guarantee for dependency degree d = 18). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ 1 / (Real.exp 1 * ((18 : ℝ) + 1))

theorem target_bound : target_pred (193 / 10000) := by
  unfold target_pred
  apply (le_div_iff₀ (mul_pos (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 18 + 1))).mpr
  linarith only [Real.exp_one_lt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
