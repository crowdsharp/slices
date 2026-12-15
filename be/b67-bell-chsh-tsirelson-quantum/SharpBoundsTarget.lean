/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b67-bell-chsh-tsirelson-quantum/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

private theorem tsirelson_value :
    3 * Real.cos (Real.pi / 4) - Real.cos (3 * (Real.pi / 4)) = 2 * Real.sqrt 2 := by
  rw [show 3 * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_four]
  ring

namespace SharpBounds

/-- Tsirelson's quantum CHSH correlation value `3*cos(π/4) - cos(3*π/4) ≥ C` (`2√2 ≈ 2.828427`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let θ : ℝ := Real.pi / 4
  (∑ j ∈ Finset.range 29, (1 : ℕ)) = 29 ∧
  (C ≤ 3 * Real.cos θ - Real.cos (3 * θ))

theorem target_bound : target_pred (282842712474619009760337 / 100000000000000000000000) := by
  refine ⟨by simp, ?_⟩
  change (282842712474619009760337 / 100000000000000000000000 : ℝ) ≤ 3 * Real.cos (Real.pi / 4) - Real.cos (3 * (Real.pi / 4))
  rw [tsirelson_value]
  have h := (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 282842712474619009760337 / 200000000000000000000000)
    (by norm_num : (0 : ℝ) ≤ 2)).2 (by norm_num)
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
