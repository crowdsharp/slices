import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0090-hardy-hilbert-carleman`) feeding `summit-hardy-hilbert-carleman` (Sharp Discrete Hardy, Hilbert, Carleman & Wirtinger Constants):
    Discrete Second-Moment Paley–Zygmund & Centered Variance Identity (Shift μ_0 = 17/4) -/
def w9_s0_0090_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) ≤
      (∑ i : Fin n, w i * (x i - ((17 : ℝ) / (4 : ℝ))) ^ 2)

theorem target_lemma : w9_s0_0090_spec := by
  intro n w x _ hw

  let m := ∑ i : Fin n, w i*x i
  have he (t : ℝ) : (∑ i : Fin n, w i*(x i-t)^2) =
      (∑ i : Fin n, w i*(x i)^2)-2*t*m+t^2 := by
    calc
      _ = ∑ i : Fin n, (w i*(x i)^2 - (2*t)*(w i*x i) + t^2*w i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
          ← Finset.mul_sum,hw,mul_one,m]

  change (∑ i : Fin n, w i*(x i-m)^2) ≤ ∑ i : Fin n, w i*(x i-17/4)^2
  rw [he m,he (17/4)]
  nlinarith only [sq_nonneg (m-17/4)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
