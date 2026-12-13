/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0258_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0258_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0258-goemans-williamson-sdp-maxcut-roundi`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0258-goemans-williamson-sdp-maxcut-roundi/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Fin

/- @donor: finite-three-point-bregman | Weighted Euclidean polarization in both signs over arbitrary finite sets. -/
section CrowdSharpDonor

theorem euclidean_three_point {ι : Type*} (s : Finset ι) (x y z : ι → ℝ) (a : ℝ) :
    a * (∑ i ∈ s, (x i - y i) * (z i - y i)) =
      (a / 2) * ((∑ i ∈ s, (x i-y i)^2) + (∑ i ∈ s, (z i-y i)^2) -
        (∑ i ∈ s, (x i-z i)^2)) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem euclidean_three_point_split {ι : Type*} (s : Finset ι) (x y z : ι → ℝ) (a : ℝ) :
    a * ((∑ i ∈ s, (x i-z i)^2) - (∑ i ∈ s, (x i-y i)^2) -
      (∑ i ∈ s, (y i-z i)^2)) =
      (2 * a) * (∑ i ∈ s, (x i-y i) * (y i-z i)) := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

example (x y z : Fin 2 → ℝ) :
    (∑ i : Fin 2, (x i-y i) * (z i-y i)) =
      (1/2 : ℝ) * ((∑ i : Fin 2, (x i-y i)^2) + (∑ i : Fin 2, (z i-y i)^2) -
        (∑ i : Fin 2, (x i-z i)^2)) := by
  simpa using euclidean_three_point Finset.univ x y z 1

end CrowdSharpDonor
/- @end_donor -/

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0258-goemans-williamson-sdp-maxcut-roundi`) feeding `summit-goemans-williamson-sdp-maxcut-rounding` (Goemans–Williamson Semidefinite Programming MAX-CUT Theorem (α_GW = min_θ (2/π) θ / (1 − cos θ) ≈ 0.878567)):
    Chen–Teboulle Three-Point Euclidean Bregman Identity (Step Ratio 13/8) -/
def w12_s0d_0258_spec : Prop :=
  ∀ (d : ℕ) (x y z : Fin d → ℝ),
    ((13 : ℝ) / (8 : ℝ)) * (∑ i : Fin d, (x i - y i) * (z i - y i)) =
      ((13 : ℝ) / (16 : ℝ)) * ((∑ i : Fin d, (x i - y i) ^ 2) + (∑ i : Fin d, (z i - y i) ^ 2) - (∑ i : Fin d, (x i - z i) ^ 2))

theorem target_lemma : w12_s0d_0258_spec := by
  intro d x y z
  have h := euclidean_three_point Finset.univ x y z (13 / 8)
  norm_num at h ⊢
  exact h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
