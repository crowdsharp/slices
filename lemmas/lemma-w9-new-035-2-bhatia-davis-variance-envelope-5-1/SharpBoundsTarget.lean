import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-035-2-bhatia-davis-variance-envelope-5-1`) feeding `summit-w9-bhatia-davis-variance-envelope-5-11` (Bhatia–Davis All-n Exact Mean-Zero Variance Envelope on Asymmetric Support [−5, 11]):
    Discrete Second-Moment Paley–Zygmund & Centered Variance Identity (Shift μ_0 = 36/20) -/
def w9_new_035_2_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) ≤
      (∑ i : Fin n, w i * (x i - ((36 : ℝ) / (20 : ℝ))) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
private theorem centered_identity {n : ℕ} (w x : Fin n → ℝ)
    (hw : (∑ i, w i) = 1) (c : ℝ) :
    (∑ i, w i * (x i-c)^2) =
      (∑ i, w i*(x i)^2) - (∑ i, w i*x i)^2 + ((∑ i, w i*x i)-c)^2 := by
  calc
    _ = ∑ i, (w i*(x i)^2 - (2*c)*(w i*x i) + c^2*w i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, mul_one]
      ring

theorem target_lemma : w9_new_035_2_spec := by
  intro n w x _ hw
  rw [centered_identity w x hw (∑ i, w i*x i), centered_identity w x hw (36/20 : ℝ)]
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
