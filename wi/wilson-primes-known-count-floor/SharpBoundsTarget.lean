import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Certified Count of Distinct Wilson Primes (|{5, 13, 563}| = C = 3; Conjectured ∞) (`wilson-primes-known-count-floor`):
    Number of certified Wilson primes known as of Dec 2026: p ∈ {5, 13, 563} (none else below 2 × 10¹³). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ C ≤ 3 ∧ Nat.Prime 5 ∧ Nat.Prime 13 ∧ Nat.Prime 563

end SharpBounds

namespace SharpBounds
private def factorialMod (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | n+1 => ((n+1)*factorialMod m n) % m

private theorem factorialMod_eq (m n : ℕ) : factorialMod m n = n.factorial % m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [factorialMod,ih,Nat.factorial_succ,Nat.mul_mod_mod]

set_option maxRecDepth 4096 in
private theorem factorialResidue563 : factorialMod 316969 562 = 316968 := rfl

theorem wilson563 : (563 : ℕ)^2 ∣ (Nat.factorial 562 + 1) := by
  have h : Nat.factorial 562 % 316969 = 316968 := (factorialMod_eq _ _).symm.trans factorialResidue563
  change 316969 ∣ Nat.factorial 562 + 1
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,h]

theorem target_bound : target_pred (3) := by
  norm_num [target_pred]
end SharpBounds

#print axioms SharpBounds.target_bound

#print axioms SharpBounds.wilson563
