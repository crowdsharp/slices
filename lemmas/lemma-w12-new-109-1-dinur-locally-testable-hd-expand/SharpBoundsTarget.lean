/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_new_109_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_new_109_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-new-109-1-dinur-locally-testable-hd-expand`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-new-109-1-dinur-locally-testable-hd-expand/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-109-1-dinur-locally-testable-hd-expand`) feeding `summit-w12-PCP-dinur-locally-testable-hd-expander-rate-frontier` (Dinur–Evra–Livne–Lubotzky–Mozes c³-LTC Rate-Distance Trade-Off Constant Frontier):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (27/37, 10/37)) -/
def w12_new_109_1_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((27 : ℝ) / (37 : ℝ)) * (u i) ^ 2 + ((10 : ℝ) / (37 : ℝ)) * (v i) ^ 2 -
      (((27 : ℝ) / (37 : ℝ)) * u i + ((10 : ℝ) / (37 : ℝ)) * v i) ^ 2)) =
      ((270 : ℝ) / (1369 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_new_109_1_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
