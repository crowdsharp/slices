import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.Basic

set_option maxHeartbeats 400000


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1188-w16-moment-tail-k3`) feeding `summit-w16-moment-tail-k3` (Third-Moment Concentration Tail 1/(1 + k³) Positivity & Unit-Ceiling Summit):
    Weighted Empirical Bias–Variance L² Decomposition Identity (Precision 28/29) -/
def w11_s0c_1188_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ) (θ : ℝ),
    (∑ i : Fin n, w i) = 1 →
    ((28 : ℝ) / (29 : ℝ)) * (∑ i : Fin n, w i * (x i - θ) ^ 2) =
      ((28 : ℝ) / (29 : ℝ)) * (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) +
      ((28 : ℝ) / (29 : ℝ)) * ((∑ j : Fin n, w j * x j) - θ) ^ 2

theorem target_lemma : w11_s0c_1188_spec := by
  intro n w x θ hw
  let m := ∑ i, w i * x i
  have shifted (a : ℝ) :
      (∑ i, w i * (x i - a)^2) = (∑ i, w i * (x i)^2) - (2*a)*m + a^2 := by
    calc
      _ = ∑ i, (w i * (x i)^2 - (2*a)*(w i*x i) + a^2*w i) :=
        Finset.sum_congr rfl (fun _ _ => by ring1)
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, mul_one, m]
  change _ * (∑ i, w i * (x i - θ)^2) = _ * (∑ i, w i * (x i - m)^2) + _ * (m-θ)^2
  simp only [shifted]
  ring1

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
