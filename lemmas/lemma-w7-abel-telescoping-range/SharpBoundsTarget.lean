/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_abel_telescoping_range_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_abel_telescoping_range_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-abel-telescoping-range`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-abel-telescoping-range/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Finite Telescoping Sum ∑_{k=0}^{n−1} (f(k + 1) − f(k)) = f(n) − f(0) (`lemma-w7-abel-telescoping-range`):
    Certifies finite telescoping over Finset.range n. -/
def lemma_w7_abel_telescoping_range_spec : Prop :=
  ∀ (n : ℕ) (f : ℕ → ℝ), (Finset.range n).sum (fun k => f (k + 1) - f k) = f n - f 0

theorem target_lemma : lemma_w7_abel_telescoping_range_spec := by
  intro n f
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

#print axioms target_lemma

end CrowdSharp.Lemmas
