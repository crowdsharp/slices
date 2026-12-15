import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Tutte Polynomial of Triangle K₃ Evaluations at (1,1), (2,1), and (1,2) -/
noncomputable def lem_b73_tutte_k3_evals_spec : Prop :=
  let TK3 (x y : ℤ) : ℤ := x ^ 2 + x + y; TK3 1 1 = 3 ∧ TK3 2 1 = 7 ∧ TK3 1 2 = 4 ∧ ∀ x y : ℤ, 1 ≤ x → 1 ≤ y → 3 ≤ TK3 x y

theorem target_lemma : lem_b73_tutte_k3_evals_spec := by
  unfold lem_b73_tutte_k3_evals_spec
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro x y hx hy
  have hsq : 1 ≤ x ^ 2 := by
    nlinarith only [hx, sq_nonneg (x - 1)]
  linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
