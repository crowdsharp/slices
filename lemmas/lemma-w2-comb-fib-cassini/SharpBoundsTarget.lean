import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Cassini's Fibonacci Identity F_{n+1}² - F_n F_{n+2} = (-1)^n. -/
noncomputable def lemma_w2_comb_fib_cassini_spec : Prop :=
  ∀ n : ℕ, ((Nat.fib (n + 1) : ℤ) ^ 2 - (Nat.fib n : ℤ) * (Nat.fib (n + 2) : ℤ)) = (-1 : ℤ) ^ n

theorem target_lemma : lemma_w2_comb_fib_cassini_spec := by
  intro n
  induction n with
  | zero => simp [Nat.fib_add_two]
  | succ n ih =>
    change (Nat.fib (n + 2) : ℤ)^2 -
      (Nat.fib (n+1) : ℤ) * (Nat.fib (n+3) : ℤ) = (-1 : ℤ)^(n+1)
    have h2 : (Nat.fib (n+2) : ℤ) =
        (Nat.fib n : ℤ) + (Nat.fib (n+1) : ℤ) := by
      rw [Nat.fib_add_two, Nat.cast_add]
    have h3 : (Nat.fib (n+3) : ℤ) =
        (Nat.fib (n+1) : ℤ) + (Nat.fib (n+2) : ℤ) := by
      change (Nat.fib ((n+1)+2) : ℤ) = _
      rw [Nat.fib_add_two, Nat.cast_add]
    rw [h3]
    calc
      _ = -((Nat.fib (n+1) : ℤ)^2 -
          (Nat.fib n : ℤ) * (Nat.fib (n+2) : ℤ)) := by rw [h2]; ring
      _ = _ := by rw [ih, pow_succ]; ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
