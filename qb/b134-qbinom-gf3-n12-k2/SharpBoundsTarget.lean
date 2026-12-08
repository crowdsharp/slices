module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/qb/b134-qbinom-gf3-n12-k2/ (exclude .lake/) -/


namespace SharpBounds

/-- GF(3) 2-Subspace Count [12 choose 2]₃ ≥ C (Exact 5883904390) (Exact number of 2-dimensional subspaces of 𝔽₃^12). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((∏ i ∈ Finset.range 2, (3 ^ (12 - i) - 1)) / (∏ i ∈ Finset.range 2, (3 ^ (i + 1) - 1)) : ℕ) : ℝ)

theorem target_bound : target_pred (5883904390) := by
  dsimp only [target_pred] <;> first
    | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    | solve | intros; norm_cast; omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
