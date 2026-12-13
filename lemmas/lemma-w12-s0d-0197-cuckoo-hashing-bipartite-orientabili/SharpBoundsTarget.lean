/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0197_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0197_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0197-cuckoo-hashing-bipartite-orientabili`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0197-cuckoo-hashing-bipartite-orientabili/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0197-cuckoo-hashing-bipartite-orientabili`) feeding `summit-cuckoo-hashing-bipartite-orientability` (Two-Choice Slot Assignment Injectivity & Subset-Density Equivalence (Hall's Marriage Corollary)):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (34/40, 6/40)) -/
def w12_s0d_0197_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((34 : ℝ) / (40 : ℝ)) * (u i) ^ 2 + ((6 : ℝ) / (40 : ℝ)) * (v i) ^ 2 -
      (((34 : ℝ) / (40 : ℝ)) * u i + ((6 : ℝ) / (40 : ℝ)) * v i) ^ 2)) =
      ((204 : ℝ) / (1600 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0197_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
