import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_020_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_020_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-020-3-cantelli-onesided-chebyshev-tail`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-020-3-cantelli-onesided-chebyshev-tail/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-020-3-cantelli-onesided-chebyshev-tail`) feeding `summit-w11-cantelli-onesided-chebyshev-tail-t10` (Cantelli All-n One-Sided Chebyshev Tail Probability Theorem at Threshold t = 10σ):
    Weighted Empirical Bias–Variance L² Decomposition Identity (Precision 27/11) -/
def w11_new_020_3_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ) (θ : ℝ),
    (∑ i : Fin n, w i) = 1 →
    ((27 : ℝ) / (11 : ℝ)) * (∑ i : Fin n, w i * (x i - θ) ^ 2) =
      ((27 : ℝ) / (11 : ℝ)) * (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) +
      ((27 : ℝ) / (11 : ℝ)) * ((∑ j : Fin n, w j * x j) - θ) ^ 2

private theorem shiftedMoment {n : ℕ} (w x : Fin n → ℝ) (a : ℝ) :
    (∑ i, w i * (x i - a)^2) =
      (∑ i, w i * (x i)^2) - (2*a)*(∑ i, w i*x i) + a^2*(∑ i, w i) := by
  calc
    _ = ∑ i, (w i*(x i)^2 - (2*a)*(w i*x i) + a^2*w i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem target_lemma : w11_new_020_3_spec := by
  intro n w x θ hm
  let m : ℝ := ∑ i : Fin n, w i * x i
  change _ * (∑ i, w i * (x i - θ)^2) = _ * (∑ i, w i * (x i - m)^2) + _ * (m-θ)^2
  have ha := shiftedMoment w x θ
  have hb := shiftedMoment w x m
  rw [hm, mul_one] at ha hb
  rw [ha, hb]
  dsimp only [m]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
