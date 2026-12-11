module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sy/b104-syt-3x11/ (exclude .lake/) -/


namespace SharpBounds

/-- Standard Young Tableaux of Shape 3×11 (3-Dimensional Catalan) ≥ C (Exact 145862174640) (Frame–Robinson–Thrall hook-length count for 3×11 rectangle). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((2 * Nat.factorial (3 * 11) / (Nat.factorial 11 * Nat.factorial (11 + 1) * Nat.factorial (11 + 2)) : ℕ) : ℝ)

theorem target_bound : target_pred (145862174640) := by
  dsimp only [target_pred] <;> first
    | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    | solve | intros; norm_cast; omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
