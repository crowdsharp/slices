module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b65-hamming-weight-xor-triangle/ (exclude .lake/) -/


namespace SharpBounds

/-- Hamming distance triangle inequality on `Bool³`: `dH x z ≤ C * (dH x y + dH y z)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x y z : Bool × Bool × Bool,
    let dH := fun u v : Bool × Bool × Bool =>
      (if u.1 ≠ v.1 then (1 : ℝ) else 0) + (if u.2.1 ≠ v.2.1 then 1 else 0) + (if u.2.2 ≠ v.2.2 then 1 else 0)
    dH x z ≤ C * (dH x y + dH y z)

theorem target_bound : target_pred (1) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
