/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mo/b87-moon-moser-max-cliques/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Moon–Moser maximal clique exponential base `Real.rpow 3 (1 / 3) ≤ C` (`≈ 1.44225`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let b : ℝ := Real.rpow 3 (1 / 3)
  (∑ j ∈ Finset.range 23, (1 : ℕ)) = 23 ∧
  (b ≤ C)

theorem target_bound : target_pred (1442249570307408383/1000000000000000000) := by
  refine ⟨by simp, ?_⟩
  let s : ℝ := Real.rpow 3 (1/3)
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs : s^3 = 3 := by dsimp [s]; simpa [one_div] using (Real.rpow_inv_natCast_pow (x := 3) (n := 3) (by norm_num) (by decide))
  have hbound : s ≤ (1442249570307408383:ℝ)/1000000000000000000 := by
    apply (pow_le_pow_iff_left₀ hs0 (by norm_num) (by decide : 3 ≠ 0)).mp
    rw [hs]
    norm_num
  change s ≤ _
  linarith only [hbound]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
