module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/hu/b98-huang-sensitivity-q16/ (exclude .lake/) -/


namespace SharpBounds

/-- Huang Sensitivity Bound on Q_{16}: max deg ≥ √16 (≥ 4.000, ⌈√16⌉ = 4) (Huang (2019) induced-subgraph degree bound on the 16-dimensional hypercube Q_16). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.sqrt (16 : ℝ) ∧ (3 : ℝ) ^ 2 < (16 : ℝ) + 1 ∧ (16 : ℝ) ≤ (4 : ℝ) ^ 2

theorem target_bound : target_pred (4) := by
  dsimp only [target_pred] <;> first
    | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    | solve | intros; norm_cast; omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
