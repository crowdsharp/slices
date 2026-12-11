import Mathlib.Algebra.Order.Ring.Nat

namespace CrowdSharp.Lemmas

/-- Exact algebraic descent threshold for a k-step Collatz parity vector with o odd steps and affine offset c. -/
def bridge_collatz_descent_spec : Prop :=
  ∀ (n k o c : ℕ), 3 ^ o < 2 ^ k →
    c < (2 ^ k - 3 ^ o) * n →
    3 ^ o * n + c < 2 ^ k * n

theorem target_lemma : bridge_collatz_descent_spec := by
  intro n k o c h hk
  have he := Nat.sub_add_cancel (Nat.le_of_lt h)
  have ht := congrArg (fun a : ℕ => a*n) he
  rw [Nat.add_mul] at ht
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
