/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_139_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_139_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-139-1-persistent-homology-bottleneck-w`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-139-1-persistent-homology-bottleneck-w/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-139-1-persistent-homology-bottleneck-w`) feeding `summit-w11-persistent-homology-bottleneck-wasserstein-stability-frontier` (Multiparameter Topological Persistence Interleaving & Stability Constant Frontier):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (38, 19)) -/
def w11_new_139_1_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (38 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (19 : ℝ) * eR i) →
    (57 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (722 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_new_139_1_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by linarith [(h i).1, (h i).2])

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
