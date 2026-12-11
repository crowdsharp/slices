/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.prob_pinsker_reciprocal_duality_2_half : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : prob_pinsker_reciprocal_duality_2_half := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-prob-pinsker-reciprocal-duality-2-half`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-prob-pinsker-reciprocal-duality-2-half/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pinsker KL-to-TV Reciprocal Identity: TV² ≤ (1/2) KL ⟺ KL ≥ 2 · TV²
CrowdSharp Structural Lemma `lemma-prob-pinsker-reciprocal-duality-2-half` (Probabilistic Combinatorics & Percolation — `summit-hoeffding-pinsker-concentration`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-prob-pinsker-reciprocal-duality-2-half`. -/
def prob_pinsker_reciprocal_duality_2_half : Prop :=
  ∀ d D : ℝ, (d ^ 2 ≤ ((1 : ℝ) / 2) * D ↔ 2 * d ^ 2 ≤ D)


theorem target_lemma : prob_pinsker_reciprocal_duality_2_half := by
  intro d D
  constructor <;> intro h <;> linarith

#print axioms target_lemma

end CrowdSharp.Lemmas
