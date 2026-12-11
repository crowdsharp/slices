import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Firm Nonexpansiveness Equivalence with Nonexpansive Cayley Reflection (‖(2p−x) − (2q−y)‖₂² ≤ ‖x − y‖₂²) (`lemma-firmly-nonexpansive-cayley-reflection`): Algebraic polarization identity ‖2(p−q) − (x−y)‖₂² = 4‖p−q‖₂² − 4⟨p−q, x−y⟩ + ‖x−y‖₂² proves the Cayley reflector R = 2P − I is 1-Lipschitz iff P is firmly nonexpansive. -/
def lemma_firmly_nonexpansive_cayley_reflection_spec : Prop :=
  ∀ (d : ℕ) (x y p q : Fin d → ℝ),
    ((∑ j : Fin d, (p j - q j) ^ 2) ≤ ∑ j : Fin d, (p j - q j) * (x j - y j)) ↔
    ((∑ j : Fin d, ((2 * p j - x j) - (2 * q j - y j)) ^ 2) ≤ ∑ j : Fin d, (x j - y j) ^ 2)

private theorem reflect_sq {d : ℕ} (x y p q : Fin d → ℝ) :
    (∑ j, ((2*p j-x j)-(2*q j-y j))^2) =
      4*(∑ j,(p j-q j)^2) - 4*(∑ j,(p j-q j)*(x j-y j)) + ∑ j,(x j-y j)^2 := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem target_lemma : lemma_firmly_nonexpansive_cayley_reflection_spec := by
  intro d x y p q
  rw [reflect_sq]
  constructor <;> intro h <;> linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
