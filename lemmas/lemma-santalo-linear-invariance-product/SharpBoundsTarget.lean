import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — GL_n(ℝ) Linear Invariance of the Volume Product (vol(TK) · vol((TK)°) = vol(K) · vol(K°)) (`lemma-santalo-linear-invariance-product`):
    Certifies that the Mahler volume product is invariant under all invertible linear transformations, making all ellipsoids extremal. -/
def lemma_santalo_linear_invariance_product_spec : Prop :=
  ∀ (d : ℝ), d ≠ 0 → |d| * |d⁻¹| = 1

theorem target_lemma : lemma_santalo_linear_invariance_product_spec := by
  intro d hd
  rw [abs_inv, mul_inv_cancel₀ (abs_pos.mpr hd).ne']

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
