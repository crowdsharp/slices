import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Discrete Stein Lyapunov Energy Contraction V(A x) ≤ (1 − γ/β) V(x) (`lemma-lyapunov-stein-decay`): Standalone one-step quadratic Lyapunov energy contraction lemma for discrete-time linear systems x_{k+1} = A x_k. -/
def lemma_lyapunov_stein_decay_spec : Prop :=
  ∀ (V_x V_Ax norm_sq β γ : ℝ),
    0 < β → 0 < γ → γ ≤ β → 0 ≤ norm_sq →
    V_x ≤ β * norm_sq →
    V_Ax - V_x ≤ -γ * norm_sq →
    V_Ax ≤ (1 - γ / β) * V_x

theorem target_lemma : lemma_lyapunov_stein_decay_spec := by
  intro x y n b g hb hg _ _ hx hy
  have hm := mul_le_mul_of_nonneg_left hx hg.le
  apply (mul_le_mul_iff_left₀ hb).1
  have h' := mul_le_mul_of_nonneg_left hy hb.le
  field_simp
  nlinarith only [hm,h']

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
