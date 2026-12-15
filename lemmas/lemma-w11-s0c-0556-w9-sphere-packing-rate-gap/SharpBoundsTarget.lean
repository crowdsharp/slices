import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0556-w9-sphere-packing-rate-gap`) feeding `summit-w9-sphere-packing-rate-gap` (Asymptotic Hamming Sphere-Packing Rate Ceiling 1 - H₂(δ/2) Summit):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (41, 14)) -/
def w11_s0c_0556_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((41 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((14 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((41 : ℝ) * a₁ i) ^ 2 / ((14 : ℝ) * b₁ i) + ((41 : ℝ) * a₂ i) ^ 2 / ((14 : ℝ) * b₂ i)))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_s0c_0556_spec := by
  intro n a₁ a₂ b₁ b₂ h
  apply Finset.sum_le_sum
  intro i _
  let a : ℝ := a₁ i
  let b : ℝ := a₂ i
  let u : ℝ := b₁ i
  let v : ℝ := b₂ i
  have hu : 0 < u := (h i).1
  have hv : 0 < v := (h i).2
  have huv := add_pos hu hv
  change (41*(a+b))^2/(14*(u+v)) ≤ (41*a)^2/(14*u)+(41*b)^2/(14*v)
  apply sub_nonneg.mp
  have he : (41*a)^2/(14*u)+(41*b)^2/(14*v)-(41*(a+b))^2/(14*(u+v)) =
      (41*(a*v-b*u))^2/(14*u*v*(u+v)) := by
    field_simp [hu.ne',hv.ne',huv.ne']
    ring
  rw [he]
  positivity
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
