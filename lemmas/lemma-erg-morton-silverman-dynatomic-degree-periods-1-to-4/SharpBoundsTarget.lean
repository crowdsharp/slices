/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-erg-morton-silverman-dynatomic-degree-periods-1-to-4`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-erg-morton-silverman-dynatomic-degree-periods-1-to-4/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Quadratic Dynatomic Polynomial Degrees ν₂(N) = ∑_{d|N} μ(N/d) 2^d (N=1 ⇒ 2, N=2 ⇒ 2, N=3 ⇒ 6, N=4 ⇒ 12 ⇒ Genus 2 Modular Curve!)
CrowdSharp Stage 0 structural lemma `lemma-erg-morton-silverman-dynatomic-degree-periods-1-to-4` feeding `summit-morton-silverman-arithmetic-dynamics`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-erg-morton-silverman-dynatomic-degree-periods-1-to-4`. -/
def lemma_statement : Prop :=
  (((2 : ℝ) ^ 1 = 2)) ∧ (((2 : ℝ) ^ 2 - 2 ^ 1 = 2)) ∧ (((2 : ℝ) ^ 3 - 2 ^ 1 = 6)) ∧ (((2 : ℝ) ^ 4 - 2 ^ 2 = 12))

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
