/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0204_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0204_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0204-bulow-klemperer-auctions-vs-negotiat`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0204-bulow-klemperer-auctions-vs-negotiat/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0204-bulow-klemperer-auctions-vs-negotiat`) feeding `summit-bulow-klemperer-auctions-vs-negotiation` (Bulow–Klemperer Auctions vs. Negotiations Theorem ((N + 1)-Bidder No-Reserve Vickrey Beats N-Bidder Optimal Myerson)):
    Chen–Teboulle Three-Point Euclidean Bregman Identity (Step Ratio 41/6) -/
def w12_s0d_0204_spec : Prop :=
  ∀ (d : ℕ) (x y z : Fin d → ℝ),
    ((41 : ℝ) / (6 : ℝ)) * (∑ i : Fin d, (x i - y i) * (z i - y i)) =
      ((41 : ℝ) / (12 : ℝ)) * ((∑ i : Fin d, (x i - y i) ^ 2) + (∑ i : Fin d, (z i - y i) ^ 2) - (∑ i : Fin d, (x i - z i) ^ 2))

theorem target_lemma : w12_s0d_0204_spec := by
  intro d x y z
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, mul_add, mul_sub]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
