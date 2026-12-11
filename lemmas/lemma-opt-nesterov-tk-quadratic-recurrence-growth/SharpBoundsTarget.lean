/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-opt-nesterov-tk-quadratic-recurrence-growth/ -/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

/-!
# Nesterov Momentum Sequence Growth Inductive Step (t_{k+1}² − t_{k+1} = t_k² With t_k ≥ (k+1)/2 Forces t_{k+1} ≥ (k+2)/2 ⇒ t_k² ≥ (k+1)²/4!)
CrowdSharp Stage 0 structural lemma `lemma-opt-nesterov-tk-quadratic-recurrence-growth` feeding `summit-nesterov-accelerated-gradient`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-opt-nesterov-tk-quadratic-recurrence-growth`. -/
def lemma_statement : Prop :=
  ∀ k tk tk1 : ℝ, 0 ≤ k → (k + 1) / 2 ≤ tk → tk1 > 0 → tk1 ^ 2 - tk1 = tk ^ 2 → (k + 2) / 2 ≤ tk1

theorem target_lemma : lemma_statement := by
  intro k tk tk1 hk ht hpos hrec
  by_contra! h
  have hs : 0 ≤ (tk - (k + 1) / 2) * (tk + (k + 1) / 2) :=
    mul_nonneg (sub_nonneg.mpr ht) (by linarith)
  have hg : 0 < ((k + 2) / 2 - tk1) * ((k + 2) / 2 + tk1 - 1) :=
    mul_pos (sub_pos.mpr h) (by linarith)
  nlinarith only [hs, hg, hrec]

end SharpBounds

#print axioms SharpBounds.target_lemma
