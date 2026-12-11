/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.prob_fenchel_legendre_gaussian_conjugate : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : prob_fenchel_legendre_gaussian_conjugate := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-prob-fenchel-legendre-gaussian-conjugate`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-prob-fenchel-legendre-gaussian-conjugate/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Sub-Gaussian Fenchel–Legendre Optimal Tilt: At λ = t / V, −λ t + λ² V / 2 = −t² / (2 V)
CrowdSharp Structural Lemma `lemma-prob-fenchel-legendre-gaussian-conjugate` (Probabilistic Combinatorics & Percolation — `summit-concentration-toolkit`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-prob-fenchel-legendre-gaussian-conjugate`. -/
def prob_fenchel_legendre_gaussian_conjugate : Prop :=
  ∀ t V : ℝ, V ≠ 0 → -(t / V) * t + ((1 : ℝ) / 2) * ((t / V) ^ 2) * V = -(t ^ 2) / (2 * V)

theorem target_lemma : prob_fenchel_legendre_gaussian_conjugate := by
  intro t V hV
  field_simp
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
