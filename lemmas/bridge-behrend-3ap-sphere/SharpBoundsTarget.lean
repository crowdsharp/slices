import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Strict convexity of Euclidean spheres: if x + z = 2y and ‖x‖² = ‖y‖² = ‖z‖², then x = y = z. -/
def bridge_behrend_sphere_spec : Prop :=
  ∀ (d : ℕ) (x y z : Fin d → ℝ),
    (∀ i, x i + z i = 2 * y i) →
    (∑ i, (x i) ^ 2) = (∑ i, (y i) ^ 2) →
    (∑ i, (z i) ^ 2) = (∑ i, (y i) ^ 2) →
    ∀ i, x i = y i

theorem target_lemma : bridge_behrend_sphere_spec := by
  intro d x y z hxy hx hz i
  have hi (j) : (x j - y j)^2 + (x j - y j)^2 = (x j)^2 + (z j)^2 - (y j)^2 - (y j)^2 := by
    have hj : z j = 2*y j-x j := by linarith [hxy j]
    rw [hj]
    ring
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hi j)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hx, hz] at hs
  have hb := Finset.single_le_sum (s := Finset.univ) (f := fun j => (x j-y j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith only [hs,hb,sq_nonneg (x i-y i)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
