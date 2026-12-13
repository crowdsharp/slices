/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1259_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1259_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1259-meyniel-cop-number-conjecture`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1259-meyniel-cop-number-conjecture/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/- @donor: complete-clique-ordered-energy | Expansion of pairwise squared differences with a free scale over arbitrary finite subsets. -/
section CrowdSharpDonor

theorem clique_ordered_energy {ι : Type*} (s : Finset ι) (x : ι → ℝ) (c : ℝ) :
    c * (∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2) =
      (2 * c) * ((s.card : ℝ) * (∑ i ∈ s, (x i) ^ 2) - (∑ i ∈ s, x i) ^ 2) := by
  have expand (i j : ι) : (x i - x j) ^ 2 = x i ^ 2 + x j ^ 2 - 2 * x i * x j := by ring
  simp only [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

example (x : Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, (x i - x j) ^ 2) =
      2 * (3 * (∑ i : Fin 3, x i ^ 2) - (∑ i : Fin 3, x i) ^ 2) := by
  simpa using clique_ordered_energy Finset.univ x 1

end CrowdSharpDonor
/- @end_donor -/

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1259-meyniel-cop-number-conjecture`) feeding `summit-meyniel-cop-number-conjecture` (Meyniel's Conjecture on the Cop Number of Connected Graphs (c(G) = O(√n))):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 30/9) -/
def w10_s0b_1259_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((30 : ℝ) / (9 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((60 : ℝ) / (9 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w10_s0b_1259_spec := by
  intro n x
  have h := clique_ordered_energy Finset.univ x (30/9)
  norm_num at h ⊢
  exact h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
