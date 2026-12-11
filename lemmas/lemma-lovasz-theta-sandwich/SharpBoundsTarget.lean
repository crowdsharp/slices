/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma_lovasz_theta_sandwich/ -/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Lovász Umbrella Inequality: α(G) ≤ ϑ(G) for Orthonormal Representations -/
noncomputable def lemma_lovasz_theta_sandwich_spec : Prop :=
  ∀ (n d : ℕ) (θ : ℝ) (c : Fin d → ℝ) (v : Fin n → Fin d → ℝ) (S : Finset (Fin n)),
    0 < θ →
    (∑ k : Fin d, (c k) ^ 2) = 1 →
    (∀ i ∈ S, (∑ k : Fin d, (v i k) ^ 2) = 1) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → (∑ k : Fin d, v i k * v j k) = 0) →
    (∀ i ∈ S, (1 : ℝ) / θ ≤ (∑ k : Fin d, c k * v i k) ^ 2) →
    (S.card : ℝ) ≤ θ

open scoped RealInnerProductSpace

theorem target_lemma : lemma_lovasz_theta_sandwich_spec := by
  classical
  intro n d θ c v S hθ hc hv horth hlower
  let w : S → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (v i.val)
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 c
  have hdot (a b : Fin d → ℝ) :
      ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫ = ∑ i : Fin d, a i * b i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have ho : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪WithLp.toLp 2 (v i.val), WithLp.toLp 2 (v j.val)⟫ = _
    rw [hdot]
    by_cases h : i = j
    · subst j
      simpa [pow_two] using hv i.val i.property
    · rw [if_neg h]
      exact horth i.val i.property j.val j.property (fun he => h (Subtype.ext he))
  have hx : ‖x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪WithLp.toLp 2 c, WithLp.toLp 2 c⟫ = 1
    rw [hdot]
    simpa only [pow_two] using hc
  have hsum : (∑ i : S, (1 : ℝ) / θ) ≤ 1 := by
    calc
      _ ≤ ∑ i : S, ‖⟪w i, x⟫‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        change (1 : ℝ) / θ ≤ ‖⟪WithLp.toLp 2 (v i.val), WithLp.toLp 2 c⟫‖ ^ 2
        rw [hdot, Real.norm_eq_abs, sq_abs]
        simpa [mul_comm] using hlower i.val i.property
      _ ≤ 1 := by simpa only [hx] using ho.sum_inner_products_le x (s := Finset.univ)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    mul_one_div] at hsum
  simpa only [one_mul] using (div_le_iff₀ hθ).mp hsum

#print axioms target_lemma

end CrowdSharp.Lemmas
