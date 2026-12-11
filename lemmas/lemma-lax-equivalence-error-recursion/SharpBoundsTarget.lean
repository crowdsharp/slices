import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Lax–Richtmyer Nonexpansive Operator Global Error Accumulation Lemma (`lemma-lax-equivalence-error-recursion`): Standalone stability + consistency ⇒ convergence error induction for time-stepping PDE discretizations. -/
def lemma_lax_equivalence_error_recursion_spec : Prop :=
  ∀ (err : ℕ → ℝ) (δ : ℝ),
    0 ≤ δ → err 0 = 0 → (∀ k : ℕ, err (k + 1) ≤ err k + δ) →
    ∀ n : ℕ, err n ≤ (n : ℝ) * δ

theorem target_lemma : lemma_lax_equivalence_error_recursion_spec := by
  intro err d _ h0 h n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    push_cast
    linarith only [ih,h n]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
