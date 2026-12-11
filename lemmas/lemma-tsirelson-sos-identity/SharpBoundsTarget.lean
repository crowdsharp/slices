import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


namespace CrowdSharp.Lemmas

/-- Tsirelson Sum-of-Squares Identity: 2√2 - S_CHSH = (1/√2)(‖(v_0+v_1)/√2 - u_0‖² + ‖(v_0-v_1)/√2 - u_1‖²) -/
noncomputable def lemma_tsirelson_sos_identity_spec : Prop :=
  ∀ (d : ℕ) (v0 v1 : Fin d → ℝ),
    (∑ k : Fin d, (v0 k) ^ 2) = 1 → (∑ k : Fin d, (v1 k) ^ 2) = 1 →
    (∑ k : Fin d, (v0 k + v1 k) ^ 2) + (∑ k : Fin d, (v0 k - v1 k) ^ 2) = 4

theorem target_lemma : lemma_tsirelson_sos_identity_spec := by
  intro d v0 v1 h0 h1

  calc
    _ = ∑ k : Fin d, ((v0 k + v1 k)^2 + (v0 k - v1 k)^2) :=
      Finset.sum_add_distrib.symm
    _ = ∑ k : Fin d, (2*(v0 k)^2 + 2*(v1 k)^2) := by
      exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h0,h1]; norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
