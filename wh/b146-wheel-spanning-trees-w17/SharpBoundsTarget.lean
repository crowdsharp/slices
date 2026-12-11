/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/wh/b146-wheel-spanning-trees-w17/ (exclude .lake/) -/

import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Wheel Graph Spanning Trees τ(W_17) (rim n = 17). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((1 + Real.sqrt 5) / 2) ^ (2 * 17) + ((1 - Real.sqrt 5) / 2) ^ (2 * 17) - 2)

private def lucasPair : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | n + 1 => ((lucasPair n).2, (lucasPair n).1 + (lucasPair n).2)

private theorem lucas_formula (n : ℕ) :
    ((lucasPair n).1 : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n ∧
    ((lucasPair n).2 : ℝ) = Real.goldenRatio ^ (n + 1) + Real.goldenConj ^ (n + 1) := by
  induction n with
  | zero =>
    constructor
    · simp [lucasPair]
      norm_num
    · simpa [lucasPair] using Real.goldenRatio_add_goldenConj.symm
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change (((lucasPair n).1 + (lucasPair n).2 : ℕ) : ℝ) =
      Real.goldenRatio ^ (n + 2) + Real.goldenConj ^ (n + 2)
    rw [Nat.cast_add, ih.1, ih.2,
      pow_add Real.goldenRatio n 2, pow_add Real.goldenConj n 2,
      Real.goldenRatio_sq, Real.goldenConj_sq,
      pow_succ Real.goldenRatio n, pow_succ Real.goldenConj n]
    ring

theorem target_bound : target_pred 12752041 := by
  unfold target_pred
  rw [← (lucas_formula (2 * 17)).1,
    show (lucasPair (2 * 17)).1 = 12752043 from rfl]
  norm_num

#print axioms target_bound

end SharpBounds
