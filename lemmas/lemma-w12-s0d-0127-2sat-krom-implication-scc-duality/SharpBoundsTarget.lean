/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0127_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0127_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0127-2sat-krom-implication-scc-duality`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0127-2sat-krom-implication-scc-duality/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0127-2sat-krom-implication-scc-duality`) feeding `summit-2sat-krom-implication-scc-duality` (Aspvall–Plass–Tarjan 2-SAT Krom Implication-Graph Reachability Duality Theorem):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (5/10, 5/10)) -/
def w12_s0d_0127_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((5 : ℝ) / (10 : ℝ)) * (u i) ^ 2 + ((5 : ℝ) / (10 : ℝ)) * (v i) ^ 2 -
      (((5 : ℝ) / (10 : ℝ)) * u i + ((5 : ℝ) / (10 : ℝ)) * v i) ^ 2)) =
      ((25 : ℝ) / (100 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0127_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
