module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sh/b98-shannon-circuit-lb-n25/ (exclude .lake/) -/


namespace SharpBounds

/-- Shannon Counting Circuit Lower Bound ⌊2^{25}/25⌋ ≥ C (Exact 1342177) (Shannon (1949) circuit-size threshold for n = 25 Boolean variables). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((2 ^ 25 / 25 : ℕ) : ℝ)) ∧ (25 * (2 ^ 25 / 25) ≤ 2 ^ 25)

theorem target_bound : target_pred (1342177) := by
  dsimp only [target_pred] <;> first
    | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    | solve | intros; norm_cast; omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
