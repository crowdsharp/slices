import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — Product of 1-Bounded Multiplicative Values Remains 1-Bounded (|a b| ≤ 1) (`lemma-w8-elliott-unit-disk-product`):
    Certifies the trivial upper bound 1 on normalized multiplicative correlation sums. -/
def lemma_w8_elliott_unit_disk_product_spec : Prop :=
  ∀ (a b : ℝ), |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1

theorem target_lemma : lemma_w8_elliott_unit_disk_product_spec := by
  intro a b ha hb
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul ha hb (abs_nonneg b) zero_le_one

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
