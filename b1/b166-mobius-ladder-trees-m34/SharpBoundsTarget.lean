/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mo/b166-mobius-ladder-trees-m34/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Möbius Ladder Spanning Trees τ(M_{34}) (Möbius ladder M_{34}). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((17 : ℝ) / 2) * ((2 + Real.sqrt 3) ^ 17 + (2 - Real.sqrt 3) ^ 17 + 2)

private def ladderPair : ℕ → ℤ × ℤ
  | 0 => (2, 4)
  | n + 1 => ((ladderPair n).2, 4 * (ladderPair n).2 - (ladderPair n).1)

private theorem ladder_formula (n : ℕ) :
    ((ladderPair n).1 : ℝ) = (2 + Real.sqrt 3) ^ n + (2 - Real.sqrt 3) ^ n ∧
    ((ladderPair n).2 : ℝ) = (2 + Real.sqrt 3) ^ (n + 1) + (2 - Real.sqrt 3) ^ (n + 1) := by
  have hs : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha : (2 + Real.sqrt 3) ^ 2 = 4 * (2 + Real.sqrt 3) - 1 := by nlinarith only [hs]
  have hb : (2 - Real.sqrt 3) ^ 2 = 4 * (2 - Real.sqrt 3) - 1 := by nlinarith only [hs]
  induction n with
  | zero =>
    constructor <;> norm_num [ladderPair]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change (((4 * (ladderPair n).2 - (ladderPair n).1 : ℤ)) : ℝ) =
      (2 + Real.sqrt 3) ^ (n + 2) + (2 - Real.sqrt 3) ^ (n + 2)
    rw [Int.cast_sub, Int.cast_mul, ih.1, ih.2,
      pow_add (2 + Real.sqrt 3) n 2, pow_add (2 - Real.sqrt 3) n 2,
      ha, hb, pow_succ (2 + Real.sqrt 3) n, pow_succ (2 - Real.sqrt 3) n]
    norm_num only [Int.cast_ofNat]
    ring

theorem target_bound : target_pred 44929049811 := by
  unfold target_pred
  rw [← (ladder_formula 17).1,
    show (ladderPair 17).1 = 5285770564 from rfl]
  norm_num

#print axioms target_bound

end SharpBounds
