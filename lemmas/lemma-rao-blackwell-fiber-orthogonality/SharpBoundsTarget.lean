import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Fiber Conditional-Mean Orthogonality (∑_{y ∈ F} p_y = M > 0 & m = (∑_{y ∈ F} δ_y p_y)/M ⟹ ∑_{y ∈ F} (δ_y − m) p_y = 0) (`lemma-rao-blackwell-fiber-orthogonality`): Proves that on every nonzero-probability fiber F = S⁻¹(s), the residual δ − E[δ | F] has zero weighted sum, annihilating the cross term against any fiber-constant function. -/
def lemma_rao_blackwell_fiber_orthogonality_spec : Prop :=
  ∀ {Ω : Type} (F : Finset Ω) (p δ : Ω → ℝ),
    F.sum p ≠ 0 →
    let m : ℝ := (F.sum (fun y => δ y * p y)) / (F.sum p)
    F.sum (fun y => (δ y - m) * p y) = 0

theorem target_lemma : lemma_rao_blackwell_fiber_orthogonality_spec := by
  intro Ω F p δ nz
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  field_simp <;> simp

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
