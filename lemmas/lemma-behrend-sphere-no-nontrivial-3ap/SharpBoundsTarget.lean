import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Behrend Equal-Norm Sphere 3-AP Exclusion Lemma (x + z = 2y ∧ ‖x‖₂² = ‖y‖₂² = ‖z‖₂² ⟹ x = y = z) (`lemma-behrend-sphere-no-nontrivial-3ap`): Proves Behrend's 1946 geometric core via the parallelogram law: any arithmetic progression x, y, z ∈ ℝ^d lying on a common L² sphere ∑ v_i² = R satisfies ∑ (x_i − z_i)² = 2R + 2R − 4R = 0, forcing x = y = z. -/
def lemma_behrend_sphere_no_nontrivial_3ap_spec : Prop :=
  ∀ {d : ℕ} (R : ℝ) (x y z : Fin d → ℝ),
    (∑ i : Fin d, (x i) ^ 2 = R) →
    (∑ i : Fin d, (y i) ^ 2 = R) →
    (∑ i : Fin d, (z i) ^ 2 = R) →
    (∀ i : Fin d, x i + z i = 2 * y i) →
    x = y ∧ y = z

theorem target_lemma : lemma_behrend_sphere_no_nontrivial_3ap_spec := by
  intro d R x y z hx hy hz hxy
  have hleft : x = y := by
    funext i
    have hxs : (∑ j, (x j)^2) = ∑ j, (y j)^2 := hx.trans hy.symm
    have hzs : (∑ j, (z j)^2) = ∑ j, (y j)^2 := hz.trans hy.symm
    have hi (j) : (x j - y j)^2 + (x j - y j)^2 = (x j)^2 + (z j)^2 - (y j)^2 - (y j)^2 := by
      have hj : z j = 2*y j-x j := by linarith [hxy j]
      rw [hj]
      ring
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hi j)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hxs, hzs] at hs
    have hb := Finset.single_le_sum (s := Finset.univ) (f := fun j => (x j-y j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith only [hs,hb,sq_nonneg (x i-y i)]
  refine ⟨hleft, ?_⟩
  funext i
  have he := hxy i
  rw [hleft] at he
  linarith only [he]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
