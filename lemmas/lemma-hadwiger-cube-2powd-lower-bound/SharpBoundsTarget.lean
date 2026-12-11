import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Hypercube [−1, 1]^d Exact 2^d Open-Interior Covering Lower Bound (`lemma-hadwiger-cube-2powd-lower-bound`): Proves that covering the d-cube [−1, 1]^d by open translates t_i + (−1, 1)^d requires at least 2^d translates because no open cube of side 2 can contain two vertices in {−1, +1}^d. -/
def lemma_hadwiger_cube_2powd_lower_bound_spec : Prop :=
  ∀ (d M : ℕ) (t : Fin M → Fin d → ℝ),
    (∀ x : Fin d → ℝ, (∀ j : Fin d, |x j| ≤ 1) →
      ∃ i : Fin M, ∀ j : Fin d, |x j - t i j| < 1) →
    2 ^ d ≤ M

theorem target_lemma : lemma_hadwiger_cube_2powd_lower_bound_spec := by
  classical
  intro d M t cover
  let v (b : Fin d → Bool) (j : Fin d) : ℝ := if b j then 1 else -1
  have h (b : Fin d → Bool) := cover (v b) (fun j => by cases e : b j <;> simp [v,e])
  choose f hf using h
  have hi : Function.Injective f := by
    intro a b hab
    funext j
    have ha := abs_lt.mp (hf a j)
    have hb := abs_lt.mp (hf b j)
    rw [hab] at ha
    cases ea : a j <;> cases eb : b j <;> simp [v,ea,eb] at ha hb ⊢ <;> linarith
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hi

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
