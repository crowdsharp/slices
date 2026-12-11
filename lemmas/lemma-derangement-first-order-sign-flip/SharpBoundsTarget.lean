import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Derangement First-Order Sign-Flip Reduction (d_{n+2} − (n+2) d_{n+1} = −(d_{n+1} − (n+1) d_n)) (`lemma-derangement-first-order-sign-flip`): Reduces the two-term Montmort recurrence d_{n+2} = (n + 1)(d_{n+1} + d_n) in one ring step to Euler's single-term recurrence d_n − n d_{n−1} = (−1)^n. -/
def lemma_derangement_first_order_sign_flip_spec : Prop :=
  ∀ (n d0 d1 : ℤ),
    (n + 1) * (d1 + d0) - (n + 2) * d1 = -(d1 - (n + 1) * d0)

theorem target_lemma : lemma_derangement_first_order_sign_flip_spec := by
  intro n d0 d1
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
