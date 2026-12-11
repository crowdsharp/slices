/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/su/b63-submodular-greedy-ratio/ (exclude .lake/) -/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Nemhauser–Wolsey–Fisher greedy submodular guarantee: `∀ k ≥ 1, C ≤ 1 - (1 - 1/k)^k` (`C = 1 - 1/e ≈ 0.632120`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → C ≤ 1 - (1 - 1 / (k : ℝ)) ^ k

theorem target_bound : target_pred (63212055882855767/100000000000000000) := by
  intro k hk
  have h := Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hk : (1 : ℝ) ≤ (k : ℝ))
  have hl : (27182818284590452353/10000000000000000000 : ℝ) ≤ Real.exp 1 := by
    have hp := (abs_le.mp Real.exp_one_near_20).1
    linarith only [hp]
  have hu : Real.exp (-1) ≤ (36787944117144233/100000000000000000 : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    apply (div_le_iff₀ (Real.exp_pos _)).2
    linarith only [hl]
  linarith only [h,hu]

#print axioms target_bound

end SharpBounds
