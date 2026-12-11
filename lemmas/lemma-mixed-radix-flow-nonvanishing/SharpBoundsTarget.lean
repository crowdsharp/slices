import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Mixed-Radix Flow Non-Vanishing & Range Lemma (|a| < k₁, |b| < k₂, (a,b) ≠ (0,0) ⟹ 0 < |k₂ a + b| < k₁ k₂) (`lemma-mixed-radix-flow-nonvanishing`): If a = 0 then k₂ a + b = b ≠ 0; if |a| ≥ 1 then |k₂ a| ≥ k₂ > k₂ − 1 ≥ |b|, preventing cancellation while |k₂ a + b| ≤ k₂(k₁ − 1) + (k₂ − 1) = k₁ k₂ − 1. -/
def lemma_mixed_radix_flow_nonvanishing_spec : Prop :=
  ∀ (k₁ k₂ : ℕ) (a b : ℤ),
    2 ≤ k₁ → 2 ≤ k₂ →
    |a| < (k₁ : ℤ) → |b| < (k₂ : ℤ) → (a ≠ 0 ∨ b ≠ 0) →
    ((k₂ : ℤ) * a + b ≠ 0) ∧ (|(k₂ : ℤ) * a + b| < ((k₁ * k₂ : ℕ) : ℤ))

theorem target_lemma : lemma_mixed_radix_flow_nonvanishing_spec := by
  intro k l a b hk hl ha hb hh
  have hl' : 0≤(l:ℤ) := Int.natCast_nonneg _
  have hu : |a|≤(k:ℤ)-1 := by omega
  constructor
  · intro bad
    by_cases az : a=0
    · simp [az] at bad
      exact hh.elim (fun h => h az) (fun h => h bad)
    · have lo : (1:ℤ)≤|a| := by have := abs_pos.mpr az; omega
      have ht : (l:ℤ)*a = -b := by omega
      have hm := congrArg abs ht
      rw [abs_mul,abs_of_nonneg hl',abs_neg] at hm
      have hlow := mul_le_mul_of_nonneg_left lo hl'
      linarith
  · push_cast
    have t := abs_add_le ((l:ℤ)*a) b
    rw [abs_mul,abs_of_nonneg hl'] at t
    nlinarith only [t,hb,mul_le_mul_of_nonneg_left hu hl']

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
