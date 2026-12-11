/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.pnp_khrapchenko_parity_rectangle_bound : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : pnp_khrapchenko_parity_rectangle_bound := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pnp-khrapchenko-parity-rectangle-bound`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pnp-khrapchenko-parity-rectangle-bound/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Khrapchenko Parity Bipartition Edge-Density Identity
CrowdSharp Structural Lemma `lemma-pnp-khrapchenko-parity-rectangle-bound` (P vs. NP Buildup — `summit-pnp-circuit-formula-lbs`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pnp-khrapchenko-parity-rectangle-bound`. -/
def pnp_khrapchenko_parity_rectangle_bound : Prop :=
  ∀ n : ℕ, n ≥ 1 →
    (((n : ℝ) * (2 : ℝ) ^ (n - 1)) ^ 2) / ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (n - 1)) = (n : ℝ) ^ 2

theorem target_lemma : pnp_khrapchenko_parity_rectangle_bound := by
  intro n _
  have h : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
