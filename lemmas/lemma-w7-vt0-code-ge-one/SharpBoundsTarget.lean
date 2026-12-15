import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Varshamov–Tenengolts Non-Emptiness |VT₀(n)| ≥ 1. -/
noncomputable def lemma_w7_vt0_code_ge_one_spec : Prop :=
  ∀ n : ℕ, 1 ≤ (∑ d ∈ Finset.filter (fun d => d % 2 = 1) (Nat.divisors (n + 1)), Nat.totient d * 2 ^ ((n + 1) / d)) / (2 * (n + 1))

theorem target_lemma : lemma_w7_vt0_code_ge_one_spec := by
  intro n
  have hPow (k : ℕ) : 2*(k+1) ≤ 2^(k+1) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k.succ+1 = (k+1)+1 by omega, pow_succ]
      omega
  have hOne : 1 ∈ (Nat.divisors (n+1)).filter (fun d => d % 2 = 1) :=
    Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (by omega), rfl⟩
  have hsum := Finset.single_le_sum (f := fun d : ℕ => Nat.totient d * 2 ^ ((n+1)/d))
    (fun a _ => Nat.zero_le _) hOne
  refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
  simp only [one_mul]
  exact (hPow n).trans (by simpa using hsum)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
