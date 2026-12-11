/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0784_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0784_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0784-structural-complexity-ph-toda-mip`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0784-structural-complexity-ph-toda-mip/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0784-structural-complexity-ph-toda-mip`) feeding `summit-structural-complexity-ph-toda-mip` (Structural Complexity (Karp–Lipton, Toda PH ⊆ P^{#P}, IP = PSPACE, MIP* = RE, Schaefer) Summit):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (6/27, 21/27)) -/
def w12_s0d_0784_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((6 : ℝ) / (27 : ℝ)) * (u i) ^ 2 + ((21 : ℝ) / (27 : ℝ)) * (v i) ^ 2 -
      (((6 : ℝ) / (27 : ℝ)) * u i + ((21 : ℝ) / (27 : ℝ)) * v i) ^ 2)) =
      ((126 : ℝ) / (729 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0784_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
