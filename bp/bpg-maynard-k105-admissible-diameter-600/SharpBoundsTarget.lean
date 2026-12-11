/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BpgMaynardK105AdmissibleDiameter (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BpgMaynardK105AdmissibleDiameter (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bp/bpg-maynard-k105-admissible-diameter-600/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Bounded Prime Gaps Stepping-Stone Constant — Maynard (2013) Admissible 105-Tuple Diameter H(105) ≤ C (600 Milestone) (`bpg-maynard-k105-admissible-diameter-600`):
    Explicit 105-element admissible tuple of diameter ≤ 600 (Maynard 2013), pairing with M₁₀₅ > 4 on the standard simplex Δ₁₀₅ to prove H₁ ≤ 600 unconditionally. -/
def BpgMaynardK105AdmissibleDiameter (C : ℝ) : Prop :=
  ∃ H : Finset ℕ, H.card = 105 ∧
    (∀ p : ℕ, Nat.Prime p → (H.image (fun h => h % p)).card < p) ∧
    ∀ a ∈ H, ∀ b ∈ H, ((a : ℝ) - (b : ℝ)) ≤ C

/-
The explicit 105-tuple below is reproduced from Axiom Math,
PrimeGapsTheory/NumberTheory/Admissible.lean.
Copyright (c) 2026 Axiom Math. Released under the Apache License 2.0.
-/
private def maynard105 : Finset ℕ :=
  {0, 10, 12, 24, 28, 30, 34, 42, 48, 52, 54, 64, 70, 72, 78,
  82, 90, 94, 100, 112, 114, 118, 120, 124, 132, 138, 148, 154, 168, 174, 178, 180, 184, 190, 192,
  202, 204, 208, 220, 222, 232, 234, 250, 252, 258, 262, 264, 268, 280, 288, 294, 300, 310, 322,
  324, 328, 330, 334, 342, 352, 358, 360, 364, 372, 378, 384, 390, 394, 400, 402, 408, 412, 418,
  420, 430, 432, 442, 444, 450, 454, 462, 468, 472, 478, 484, 490, 492, 498, 504, 510, 528, 532,
  534, 538, 544, 558, 562, 570, 574, 580, 582, 588, 594, 598, 600}

private theorem maynard105_card : maynard105.card = 105 := by
  set_option maxRecDepth 4000 in decide

private theorem maynard105_max : ∀ h ∈ maynard105, h ≤ 600 := by
  set_option maxRecDepth 4000 in decide

private theorem maynard105_small (p : ℕ) (hp : p.Prime) (hle : p ≤ 105) :
    (maynard105.image (fun h => h % p)).card < p := by
  have hp2 := hp.two_le
  set_option maxRecDepth 4000 in
  interval_cases p <;> first | (exact False.elim ((by decide : ¬ Nat.Prime _) hp)) | decide

theorem target_bound : BpgMaynardK105AdmissibleDiameter (600) := by
  refine ⟨maynard105, maynard105_card, ?_, ?_⟩
  · intro p hp
    by_cases hle : p ≤ 105
    · exact maynard105_small p hp hle
    · exact (Finset.card_image_le.trans_eq maynard105_card).trans_lt (by omega)
  · intro a ha b hb
    have hA : (a : ℝ) ≤ 600 := by exact_mod_cast maynard105_max a ha
    have hB : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
    exact (sub_le_self _ hB).trans hA

#print axioms target_bound

end SharpBounds
