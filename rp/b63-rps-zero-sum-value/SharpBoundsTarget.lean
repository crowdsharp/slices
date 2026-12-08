module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/rp/b63-rps-zero-sum-value/ (exclude .lake/) -/


namespace SharpBounds

/-- Rock–Paper–Scissors minimax bound: against `q = (1/3, 1/3, 1/3)`, every mixed strategy `p` scores `≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p1 p2 p3 : ℝ, 0 ≤ p1 → 0 ≤ p2 → 0 ≤ p3 → p1 + p2 + p3 = 1 →
    p1 * ((1 : ℝ)/3 - 1/3) + p2 * ((1 : ℝ)/3 - 1/3) + p3 * ((1 : ℝ)/3 - 1/3) ≤ C

theorem target_bound : target_pred (0) := by
  dsimp only [target_pred]
  norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
