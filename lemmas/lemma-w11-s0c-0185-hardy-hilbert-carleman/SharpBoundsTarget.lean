import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0185-hardy-hilbert-carleman`) feeding `summit-hardy-hilbert-carleman` (Sharp Discrete Hardy, Hilbert, Carleman & Wirtinger Constants):
    Weighted Empirical Bias–Variance L² Decomposition Identity (Precision 14/6) -/
def w11_s0c_0185_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ) (θ : ℝ),
    (∑ i : Fin n, w i) = 1 →
    ((14 : ℝ) / (6 : ℝ)) * (∑ i : Fin n, w i * (x i - θ) ^ 2) =
      ((14 : ℝ) / (6 : ℝ)) * (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) +
      ((14 : ℝ) / (6 : ℝ)) * ((∑ j : Fin n, w j * x j) - θ) ^ 2

theorem target_lemma : w11_s0c_0185_spec := by
  intro n w x θ hw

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

  change (14/6:ℝ)*(∑ i : Fin n, w i*(x i-θ)^2) =
    (14/6:ℝ)*(∑ i : Fin n, w i*(x i-m)^2)+(14/6:ℝ)*(m-θ)^2
  rw [he θ,he m]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
