import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_030_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_030_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-030-3-petrov-paley-zygmund-anticoncent`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-030-3-petrov-paley-zygmund-anticoncent/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-030-3-petrov-paley-zygmund-anticoncent`) feeding `summit-w11-petrov-paley-zygmund-anticoncentration-m11` (Shifted Paley–Zygmund All-n Half-Mean Anti-Concentration Theorem (Second Moment M₂ = 11)):
    Weighted Empirical Bias–Variance L² Decomposition Identity (Precision 14/12) -/
def w11_new_030_3_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ) (θ : ℝ),
    (∑ i : Fin n, w i) = 1 →
    ((14 : ℝ) / (12 : ℝ)) * (∑ i : Fin n, w i * (x i - θ) ^ 2) =
      ((14 : ℝ) / (12 : ℝ)) * (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) +
      ((14 : ℝ) / (12 : ℝ)) * ((∑ j : Fin n, w j * x j) - θ) ^ 2

theorem target_lemma : w11_new_030_3_spec := by
  intro n w x θ hw
  let center : ℝ := ∑ i : Fin n, w i * x i
  have hcenter : (∑ i : Fin n, w i * (x i - center)) = 0 := by
    simp only [center, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul, sub_self]
  have hsum : (∑ i : Fin n, w i * (x i - θ)^2) =
      (∑ i : Fin n, w i * (x i - center)^2) + (center - θ)^2 := by
    calc
      _ = ∑ i : Fin n, (w i * (x i-center)^2 +
          (2*(center-θ)) * (w i*(x i-center)) + w i*(center-θ)^2) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by
        simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hcenter,hw,one_mul,mul_zero,add_zero]
  rw [hsum, mul_add]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
