/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1199_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1199_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1199-dvoretzky-almost-euclidean-sections`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1199-dvoretzky-almost-euclidean-sections/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- @donor: real-discrete-and-parallelogram-energy | Telescoping affine increments and weighted parallelogram identities in finite sums. -/
section CrowdSharpDonor

theorem crowdsharp_discrete_energy (N : ℕ) (u : ℕ → ℝ) (a c : ℝ) :
    (∑ j ∈ Finset.range N, a * (u (j+1) - u j) * (u (j+1) + u j + c)) =
      a * (u N ^ 2 - u 0 ^ 2 + c * (u N - u 0)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

theorem crowdsharp_parallelogram_sum {ι : Type*} (s : Finset ι) (u v : ι → ℝ) (a b : ℝ) :
    (∑ i ∈ s, ((a * u i + b * v i) ^ 2 + (a * u i - b * v i) ^ 2)) =
      2 * (∑ i ∈ s, (a ^ 2 * u i ^ 2 + b ^ 2 * v i ^ 2)) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem crowdsharp_parallelogram_separate {ι : Type*} (s : Finset ι) (u v : ι → ℝ) (a b : ℝ) :
    (∑ i ∈ s, (a * u i + b * v i) ^ 2) + (∑ i ∈ s, (a * u i - b * v i) ^ 2) =
      (2 * a ^ 2) * (∑ i ∈ s, u i ^ 2) + (2 * b ^ 2) * (∑ i ∈ s, v i ^ 2) := by
  rw [← Finset.sum_add_distrib, crowdsharp_parallelogram_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

example (u : ℕ → ℝ) :
    (∑ i ∈ Finset.range 3, (u (i+1) - u i) * (u (i+1) + u i)) = u 3 ^ 2 - u 0 ^ 2 := by
  simpa using crowdsharp_discrete_energy 3 u 1 0

end CrowdSharpDonor
/- @end_donor -/

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1199-dvoretzky-almost-euclidean-sections`) feeding `summit-dvoretzky-almost-euclidean-sections` (Dvoretzky's Theorem (Every n-Dimensional Normed Space Has a (1 + ε)-Euclidean Subspace of Dimension c ε² log n)):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 11, Offset 8) -/
def w10_s0b_1199_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (11 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (16 : ℝ))) =
      (11 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (16 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_1199_spec :=
  fun N u => crowdsharp_discrete_energy N u 11 16

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
