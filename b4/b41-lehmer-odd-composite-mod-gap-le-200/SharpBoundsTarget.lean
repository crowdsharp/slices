import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
open Classical

namespace SharpBounds

/-- Minimum Totient Remainder min_{9≤n≤200 Odd Composite} ((n − 1) mod φ(n)) ≥ C (`min_{9 <= n <= 200 odd, not Prime(n)} ((n - 1) mod phi(n)) >= C  (1 -> sharp 2)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n ∈ (Finset.Icc 9 200).filter (fun n => n % 2 = 1 ∧ ¬ Nat.Prime n), C ≤ (((n - 1) % Nat.totient n : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2/1) := by
  have hc : ∀ i : Fin 201, 9 ≤ i.val → i.val % 2 = 1 → ¬ Nat.Prime i.val →
      2 ≤ (i.val-1) % i.val.totient := by decide +kernel
  intro n hn
  obtain ⟨hi,ho,hp⟩ := Finset.mem_filter.mp hn
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  simpa only [div_one] using (show (2:ℝ) ≤ ((n-1)%n.totient : ℕ) by exact_mod_cast hc ⟨n,by omega⟩ hl ho hp)
end SharpBounds
#print axioms SharpBounds.target_bound
