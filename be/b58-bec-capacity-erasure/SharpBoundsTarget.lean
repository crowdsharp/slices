module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b58-bec-capacity-erasure/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Binary Erasure Channel Capacity at `ε = 1/3`:
    `1 - ε ≥ C` (exact `2/3`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    let H := -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2
    C * H ≤ (1 - (1 : ℝ) / 3) * H

theorem target_bound : target_pred (2 / 3) := by
  dsimp only [target_pred] <;> first
    | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    | solve | intros; norm_cast; omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
