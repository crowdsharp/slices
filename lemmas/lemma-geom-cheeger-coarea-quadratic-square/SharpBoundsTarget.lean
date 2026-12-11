import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-geom-cheeger-coarea-quadratic-square/ -/



/-!
# Cheeger Coarea Cauchy–Schwarz Algebraic Core ((h / 2)² = h² / 4 ≤ λ₁)
CrowdSharp Stage 0 structural lemma `lemma-geom-cheeger-coarea-quadratic-square` feeding `summit-ricci-flow-minimal-surfaces-3manifold-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-geom-cheeger-coarea-quadratic-square`. -/
def lemma_statement : Prop :=
  ∀ h lam : ℝ, 0 ≤ h → h ≤ 2 * lam → (1 : ℝ) / 4 * h ^ 2 ≤ lam ^ 2

theorem target_lemma : lemma_statement := by
  intro h lam hh hle
  have hm : h / 2 ≤ lam := by linarith only [hle]
  have hs := pow_le_pow_left₀ (div_nonneg hh (by norm_num : (0 : ℝ) ≤ 2)) hm 2
  nlinarith only [hs]

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
