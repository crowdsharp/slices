import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

namespace SharpBounds

/-- Elementary Sidon difference-counting bound: `choose |A| 2 ≤ C * (N - 1)` for Sidon `A ⊆ Icc 1 N` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (N : ℕ) (A : Finset ℕ), 2 ≤ N → A ⊆ Finset.Icc 1 N →
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a < b → c < d → b - a = d - c → a = c ∧ b = d) →
    (Nat.choose A.card 2 : ℝ) ≤ C * ((N - 1 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num,?_⟩
  intro N A hN hA sidon
  let P := (A.product A).filter (fun p => p.1 < p.2)
  have hc : P.card = A.card.choose 2 := by apply Finset.card_product_filter_lt
  have hcard : P.card ≤ (Finset.Icc 1 (N-1)).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ×ℕ => p.2-p.1)
    · intro p hp
      have h := Finset.mem_filter.mp hp
      have h₁ := Finset.mem_Icc.mp (hA (Finset.mem_product.mp h.1).1)
      have h₂ := Finset.mem_Icc.mp (hA (Finset.mem_product.mp h.1).2)
      change p.2-p.1 ∈ Finset.Icc 1 (N-1)
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro p hp q hq he
      obtain ⟨hpm,hplt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqm,hqlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp hpm
      obtain ⟨hq₁,hq₂⟩ := Finset.mem_product.mp hqm
      obtain ⟨h₁,h₂⟩ := sidon p.1 hp₁ p.2 hp₂ q.1 hq₁ q.2 hq₂ hplt hqlt he
      exact Prod.ext h₁ h₂
  have hsize : (Finset.Icc 1 (N-1)).card = N-1 := by rw [Nat.card_Icc]; omega
  rw [hc,hsize] at hcard
  rw [one_mul]
  exact_mod_cast hcard

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
