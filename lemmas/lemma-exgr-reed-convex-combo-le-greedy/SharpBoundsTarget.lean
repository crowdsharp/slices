/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.exgr_reed_convex_combo_le_greedy : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : exgr_reed_convex_combo_le_greedy := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-exgr-reed-convex-combo-le-greedy`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-exgr-reed-convex-combo-le-greedy/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reed Convex Combination Dominates Greedy Δ + 1: ω ≤ Δ + 1 ∧ 0 ≤ ε ≤ 1 ⟹ (1 − ε)(Δ + 1) + ε ω ≤ Δ + 1
CrowdSharp Structural Lemma `lemma-exgr-reed-convex-combo-le-greedy` (Extremal & Ramsey Graph Theory — `summit-reed-omega-delta-chi-conjecture`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-reed-convex-combo-le-greedy`. -/
def exgr_reed_convex_combo_le_greedy : Prop :=
  ∀ Δ ω ε : ℝ, ω ≤ Δ + 1 → 0 ≤ ε → ε ≤ 1 → (1 - ε) * (Δ + 1) + ε * ω ≤ Δ + 1

theorem target_lemma : exgr_reed_convex_combo_le_greedy := by
  intro Δ ω ε hω hε _
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos hε (sub_nonpos.mpr hω)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
