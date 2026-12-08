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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/la/b83-laplace-beltrami-s2-l1/ (exclude .lake/) -/


namespace SharpBounds

/-- First nonzero Laplace–Beltrami eigenvalue on `S²`: `ℓ * (ℓ + 1) = 2 ≥ C` at `ℓ = 1`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let l : ℕ := 1
  (∑ j ∈ Finset.range 3, (1 : ℕ)) = 3 ∧
  (C ≤ ((l * (l + 1) : ℕ) : ℝ))

theorem target_bound : target_pred (2) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
