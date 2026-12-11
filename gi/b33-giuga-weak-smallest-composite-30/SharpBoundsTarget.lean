import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace SharpBounds

/-- Smallest Composite Weak Giuga Number n Satisfying ∑_{k=1}^{n−1} k^{φ(n)} ≡ −1 (mod n) / p | (n/p − 1) (`min {n >= 4 composite squarefree : forall p | n, p | (n/p - 1)} = C = 30`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ n : ℕ, 4 ≤ n → ¬ n.Prime → Squarefree n → (n : ℝ) < C → ¬ (∀ p ∈ n.primeFactors, p ∣ (n / p - 1))) ∧ ∃ n : ℕ, 4 ≤ n ∧ ¬ n.Prime ∧ Squarefree n ∧ (n : ℝ) ≤ C ∧ ∀ p ∈ n.primeFactors, p ∣ (n / p - 1)

end SharpBounds

namespace SharpBounds

private theorem noEarlier :
    ∀ n : Fin 30, 4 ≤ n.val → ¬ n.val.Prime → Squarefree n.val →
      ¬ (∀ p ∈ n.val.primeFactors, p ∣ (n.val/p-1)) := by
  decide +kernel

theorem target_bound : target_pred (30 : ℝ) := by
  constructor
  · intro n h₄ hp hs hlt
    have hN : n < 30 := by exact_mod_cast hlt
    exact noEarlier ⟨n,hN⟩ h₄ hp hs
  · have hsf : Squarefree (30 : ℕ) := by
      change Squarefree (2 * (3 * 5))
      exact (Nat.squarefree_mul (by decide)).mpr
        ⟨Nat.prime_two.squarefree, (Nat.squarefree_mul (by decide)).mpr
          ⟨Nat.prime_three.squarefree, (by norm_num : Nat.Prime 5).squarefree⟩⟩
    refine ⟨30,by decide,by decide,hsf,le_rfl,?_⟩
    decide +kernel

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
