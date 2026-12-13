/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0036_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0036_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0036-vizing-cartesian-domination`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0036-vizing-cartesian-domination/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/- @donor: finite-pairwise-square-trace | The sum of pairwise squared differences is twice the unnormalized variance. -/
theorem crowdsharp_pairwise_square_trace (n : ℕ) (x : Fin n → ℝ) :
    (∑ i, ∑ j, (x i - x j) ^ 2) =
      2 * ((n : ℝ) * (∑ i, (x i) ^ 2) - (∑ i, x i) ^ 2) := by
  have h (i : Fin n) : (∑ j, (x i - x j) ^ 2) =
      (n : ℝ) * (x i) ^ 2 - (2 * x i) * (∑ j, x j) + (∑ j, (x j) ^ 2) := by
    have hconst : (n : ℝ) * (x i) ^ 2 = ∑ _j : Fin n, (x i) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

example (x : Fin 8 → ℝ) :
    (∑ i, ∑ j, (x i - x j) ^ 2) = 2 * (8 * (∑ i, (x i) ^ 2) - (∑ i, x i) ^ 2) :=
  crowdsharp_pairwise_square_trace 8 x
/- @end_donor -/

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0036-vizing-cartesian-domination`) feeding `summit-vizing-cartesian-domination` (Vizing's Cartesian-Product Graph Domination Conjecture (γ(G □ H) ≥ γ(G) · γ(H))):
    Complete-Graph Pairwise Difference-Square Lagrange Trace Identity (Scale 37/2) -/
def w12_s0d_0036_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((37 : ℝ) / (2 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((74 : ℝ) / (2 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w12_s0d_0036_spec := by
  intro n x
  rw [crowdsharp_pairwise_square_trace n x]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
