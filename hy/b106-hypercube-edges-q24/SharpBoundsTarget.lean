module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/hy/b106-hypercube-edges-q24/ (exclude .lake/) -/


namespace SharpBounds

/-- Hypercube Q_{24} Exact Edge Count 24·2^{23} ≥ C (Exact 201326592) (Exact edge count of the 24-dimensional Boolean hypercube Q_24). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((24 * 2 ^ (24 - 1) : ℕ) : ℝ) ∧ 2 * (24 * 2 ^ (24 - 1)) = 24 * 2 ^ 24

theorem target_bound : target_pred (201326592) := by
  dsimp only [target_pred] <;> first
    | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    | solve | intros; norm_cast; omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
