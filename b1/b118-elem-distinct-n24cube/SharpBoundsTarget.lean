module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/el/b118-elem-distinct-n24cube/ (exclude .lake/) -/


namespace SharpBounds

/-- Ambainis Quantum Element Distinctness Scale (24³)^{2/3} = 576 ≤ C (Ambainis (2004) quantum walk query threshold at N = 24³ = 13824). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((24 ^ 2 : ℕ) : ℝ) ≤ C ∧ (24 ^ 3 = 13824) ∧ (24 ^ 2 * 24 = 13824)

theorem target_bound : target_pred (576) := by
  dsimp only [target_pred] <;> first
    | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    | solve | intros; norm_cast; omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
