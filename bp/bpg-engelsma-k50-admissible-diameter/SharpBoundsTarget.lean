/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BpgEngelsmaK50AdmissibleDiameter (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BpgEngelsmaK50AdmissibleDiameter (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bp/bpg-engelsma-k50-admissible-diameter/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Bounded Prime Gaps Landmark Constant — Minimal Admissible 50-Tuple Diameter H(50) ≤ C (Engelsma / Polymath8b: Exact 246) (`bpg-engelsma-k50-admissible-diameter`):
    Exact minimal diameter H(50) = 246 of a 50-element admissible integer tuple (Engelsma / Polymath8b 2014), providing the finite combinatorial input to the Maynard–Tao sieve. -/
def BpgEngelsmaK50AdmissibleDiameter (C : ℝ) : Prop :=
  ∃ H : Finset ℕ, H.card = 50 ∧
    (∀ p : ℕ, Nat.Prime p → (H.image (fun h => h % p)).card < p) ∧
    ∀ a ∈ H, ∀ b ∈ H, ((a : ℝ) - (b : ℝ)) ≤ C

/-
The explicit Engelsma tuple below is reproduced from Axiom Math,
PrimeGapsTheory/Gap246/Tuple/H50.lean.
Copyright (c) 2026 Axiom Math. Released under the Apache License 2.0.
-/
private def engelsma50 : Finset ℕ :=
  {0, 4, 6, 16, 30, 34, 36, 46, 48, 58, 60, 64, 70, 78, 84, 88, 90, 94, 100, 106,
   108, 114, 118, 126, 130, 136, 144, 148, 150, 156, 160, 168, 174, 178, 184, 190,
   196, 198, 204, 210, 214, 216, 220, 226, 228, 234, 238, 240, 244, 246}

private theorem engelsma50_card : engelsma50.card = 50 := by
  set_option maxRecDepth 4000 in decide

private theorem engelsma50_max : ∀ h ∈ engelsma50, h ≤ 246 := by
  set_option maxRecDepth 4000 in decide

private theorem engelsma50_small (p : ℕ) (hp : p.Prime) (hle : p ≤ 50) :
    (engelsma50.image (fun h => h % p)).card < p := by
  have hp2 := hp.two_le
  set_option maxRecDepth 4000 in
  interval_cases p <;> first | (exact False.elim ((by decide : ¬ Nat.Prime _) hp)) | decide

theorem target_bound : BpgEngelsmaK50AdmissibleDiameter (246) := by
  refine ⟨engelsma50, engelsma50_card, ?_, ?_⟩
  · intro p hp
    by_cases hle : p ≤ 50
    · exact engelsma50_small p hp hle
    · exact (Finset.card_image_le.trans_eq engelsma50_card).trans_lt (by omega)
  · intro a ha b hb
    have hA : (a : ℝ) ≤ 246 := by exact_mod_cast engelsma50_max a ha
    have hB : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
    exact (sub_le_self _ hB).trans hA

#print axioms target_bound

end SharpBounds
