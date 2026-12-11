import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- MSS Univariate Barrier Potential Φ(u) = ∑ 1/(u − λ_j) Convexity & Rank-1 Shift Identity (`lemma-mss-barrier-function-single-step-shift`): Proves the exact algebraic resolvent shift identity 1/(u − λ) − 1/(u + δ − λ) = δ / ((u − λ)(u + δ − λ)) > 0 driving MSS barrier-function root control. -/
def lemma_mss_barrier_function_single_step_shift_spec : Prop :=
  ∀ (u δ r : ℝ),
    r < u → 0 < δ →
    (1 / (u - r)) - (1 / (u + δ - r)) = δ / ((u - r) * (u + δ - r)) ∧
    0 < (1 / (u - r)) - (1 / (u + δ - r))

theorem target_lemma : lemma_mss_barrier_function_single_step_shift_spec := by
  intro u δ r hr hδ
  have hu := sub_pos.mpr hr
  have hv : 0 < u+δ-r := by linarith
  have eq : 1/(u-r)-1/(u+δ-r)=δ/((u-r)*(u+δ-r)) := by
    field_simp
    <;> ring
  exact ⟨eq,eq.symm ▸ div_pos hδ (mul_pos hu hv)⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
