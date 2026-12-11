/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-bpg-engelsma-50tuple-admissible-246/ -/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bounded Prime Gaps Landmark Lemma — Existence of an Admissible 50-Tuple of Diameter 246 (Engelsma / Polymath8b) (`lemma-bpg-engelsma-50tuple-admissible-246`):
    Constructs an explicit 50-element admissible tuple of nonnegative integers with diameter 246 (avoiding at least one residue class mod every prime p). -/
def engelsma_50tuple_admissible_246 : Prop :=
  ∃ H : Finset ℕ, H.card = 50 ∧
    (∀ p : ℕ, Nat.Prime p → (H.image (fun h => h % p)).card < p) ∧
    (∀ a ∈ H, a ≤ 246) ∧ 0 ∈ H ∧ 246 ∈ H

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

theorem target_lemma : engelsma_50tuple_admissible_246 := by
  refine ⟨engelsma50, engelsma50_card, ?_, engelsma50_max, ?_, ?_⟩
  · intro p hp
    by_cases hle : p ≤ 50
    · exact engelsma50_small p hp hle
    · exact (Finset.card_image_le.trans_eq engelsma50_card).trans_lt (by omega)
  · set_option maxRecDepth 4000 in decide
  · set_option maxRecDepth 4000 in decide

#print axioms target_lemma

end CrowdSharp.Lemmas
