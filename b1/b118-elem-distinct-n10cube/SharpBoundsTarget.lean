module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/el/b118-elem-distinct-n10cube/ (exclude .lake/) -/


namespace SharpBounds

/-- Ambainis Quantum Element Distinctness Scale (10³)^{2/3} = 100 ≤ C (Ambainis (2004) quantum walk query threshold at N = 10³ = 1000). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((10 ^ 2 : ℕ) : ℝ) ≤ C ∧ (10 ^ 3 = 1000) ∧ (10 ^ 2 * 10 = 1000)

theorem target_bound : target_pred (100) := by
  dsimp only [target_pred] <;> first
    | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    | solve | intros; norm_cast; omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
