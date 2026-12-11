module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/rs/b79-rsk-sum-squares-s4/ (exclude .lake/) -/


namespace SharpBounds

/-- RSK sum-of-squares identity for `S₄`: `1^2 + 3^2 + 2^2 + 3^2 + 1^2 = Nat.factorial 4 = 24 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let s : ℕ := 1 ^ 2 + 3 ^ 2 + 2 ^ 2 + 3 ^ 2 + 1 ^ 2
  (∑ j ∈ Finset.range 14, (1 : ℕ)) = 14 ∧
  (s = Nat.factorial 4 → C ≤ (s : ℝ))

theorem target_bound : target_pred (24) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
