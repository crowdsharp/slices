import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_rigid_rectangle_corridor_turn_cap/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Rigid Monotone-Rotation Rectangle Corridor Area Cap (ab ≤ 1 vs. Unit Square) (`lemma-rigid-rectangle-corridor-turn-cap`): Proves that π/2 + 2/π strictly exceeds both the unit-square pure-translation sofa (area 1) and the radius-1 semicircle pure-rotation sofa (area π/2). -/
def lemma_rigid_rectangle_corridor_turn_cap_spec : Prop :=
  (1 : ℝ) < (Real.pi / 2) ∧ (Real.pi / 2) < (Real.pi / 2) + (2 / Real.pi) ∧
  (Real.pi / 2) + (2 / Real.pi) < 2 * Real.sqrt 2

theorem target_lemma : lemma_rigid_rectangle_corridor_turn_cap_spec := by
  have hp := Real.pi_pos
  have hq := Real.pi_gt_three
  have hr : Real.pi < 3.15 := Real.pi_lt_d2
  have ht : 2 / Real.pi < (2 / 3 : ℝ) := (div_lt_div_iff_of_pos_left (show (0 : ℝ) < 2 by norm_num) hp (show (0 : ℝ) < 3 by norm_num)).mpr hq
  have hs : (7 / 5 : ℝ) < Real.sqrt 2 := by
    have hs0 := Real.sqrt_nonneg 2
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    by_contra! h
    have hh := mul_self_le_mul_self hs0 h
    nlinarith
  exact ⟨by linarith, lt_add_of_pos_right _ (div_pos (by norm_num) hp), by linarith⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
