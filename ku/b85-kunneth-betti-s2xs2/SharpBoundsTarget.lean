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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ku/b85-kunneth-betti-s2xs2/ (exclude .lake/) -/


namespace SharpBounds

/-- Künneth total Betti number of `S² × S²`: `(1 + 1) * (1 + 1) = 4 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let b1 : ℕ := 2
  let b2 : ℕ := 2
  (∑ j ∈ Finset.range 5, (1 : ℕ)) = 5 ∧
  (C ≤ ((b1 * b2 : ℕ) : ℝ))

theorem target_bound : target_pred (4) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

#print axioms SharpBounds.target_bound
