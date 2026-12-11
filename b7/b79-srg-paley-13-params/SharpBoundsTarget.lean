module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sr/b79-srg-paley-13-params/ (exclude .lake/) -/


namespace SharpBounds

/-- Paley graph `P(13)` parameter identity `srg(13, 6, 2, 3)`: `|18 - 18| ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℤ := 13
  let k : ℤ := 6
  let l : ℤ := 2
  let μ : ℤ := 3
  (∑ j ∈ Finset.range 4, (1 : ℕ)) = 4 ∧
  (|((k * (k - l - 1) - μ * (n - k - 1) : ℤ) : ℝ)| ≤ C)

theorem target_bound : target_pred (0) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
