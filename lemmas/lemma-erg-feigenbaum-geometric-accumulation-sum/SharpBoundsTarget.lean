/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-erg-feigenbaum-geometric-accumulation-sum`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-erg-feigenbaum-geometric-accumulation-sum/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feigenbaum Geometric Bifurcation-Cascade Convergence Sum (∑_{k≥0} Δ₀ / δ^k = Δ₀ · δ / (δ − 1) < (4/3) Δ₀ Since δ > 4.6692 > 4)
CrowdSharp Stage 0 structural lemma `lemma-erg-feigenbaum-geometric-accumulation-sum` feeding `summit-chaos-sharkovskii-feigenbaum`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-erg-feigenbaum-geometric-accumulation-sum`. -/
def lemma_statement : Prop :=
  ∀ d : ℝ, (46692 : ℝ) / 10000 ≤ d → d / (d - 1) < (4 : ℝ) / 3

theorem target_lemma : lemma_statement := by
  intro d hd
  apply (div_lt_iff₀ (by linarith : 0 < d-1)).2
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma
