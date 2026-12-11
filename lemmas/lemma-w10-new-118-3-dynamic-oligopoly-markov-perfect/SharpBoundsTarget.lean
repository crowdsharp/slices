/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_new_118_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_new_118_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-new-118-3-dynamic-oligopoly-markov-perfect`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-new-118-3-dynamic-oligopoly-markov-perfect/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-118-3-dynamic-oligopoly-markov-perfect`) feeding `summit-w10-dynamic-oligopoly-markov-perfect-welfare-frontier` (Dynamic Markov-Perfect Oligopoly & Supply-Function Equilibrium Welfare Frontier):
    Firm Non-Expansiveness & Proximal Resolvent Energy Identity (Step Ratio 10/24) -/
def w10_new_118_3_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (u i + ((10 : ℝ) / (24 : ℝ)) * v i) ^ 2) - (∑ i : Fin d, (u i) ^ 2) -
      (((10 : ℝ) / (24 : ℝ)) ^ 2) * (∑ i : Fin d, (v i) ^ 2) =
      ((20 : ℝ) / (24 : ℝ)) * (∑ i : Fin d, u i * v i)

theorem target_lemma : w10_new_118_3_spec := by
  intro d u v
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
