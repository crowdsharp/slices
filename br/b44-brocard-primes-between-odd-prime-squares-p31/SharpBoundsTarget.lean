import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Brocard Consecutive Odd-Prime-Square Floor min_{3≤p<q≤31 Consec. Primes} #{p² < r < q² Prime} ≥ C (`min_{3 <= p < q <= 31 consecutive primes} |{p^2 < r < q^2 : r prime}| >= C  (4 -> sharp 5)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p ∈ Finset.Icc 3 29, ∀ q ∈ Finset.Icc (p + 1) 31, Nat.Prime p → Nat.Prime q → (∀ m ∈ Finset.Icc (p + 1) (q - 1), ¬ Nat.Prime m) → C ≤ ((((Finset.Icc (p ^ 2 + 1) (q ^ 2 - 1)).filter Nat.Prime).card : ℕ) : ℝ)

end SharpBounds
namespace SharpBounds
private def witnesses : ℕ → Finset ℕ
  | 3 => {11, 13, 17, 19, 23}
  | 5 => {29, 31, 37, 41, 43}
  | 7 => {53, 59, 61, 67, 71}
  | 11 => {127, 131, 137, 139, 149}
  | 13 => {173, 179, 181, 191, 193}
  | 17 => {293, 307, 311, 313, 317}
  | 19 => {367, 373, 379, 383, 389}
  | 23 => {541, 547, 557, 563, 569}
  | 29 => {853, 857, 859, 863, 877}
  | _ => ∅

set_option maxRecDepth 65536 in
theorem target_bound : target_pred 5 := by
  have cert : ∀ p ∈ Finset.Icc 3 29, Nat.Prime p → (witnesses p).card = 5 ∧
      ∀ r ∈ witnesses p, p^2+1 ≤ r ∧ r ≤ (p+2)^2-1 ∧ Nat.Prime r := by decide +kernel
  intro p hp q hq pp pq _
  obtain ⟨hp₀,_⟩ := Finset.mem_Icc.mp hp
  obtain ⟨hq₀,_⟩ := Finset.mem_Icc.mp hq
  obtain ⟨u,hu⟩ := pp.odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := pq.odd_of_ne_two (by omega)
  have hstep : p+2 ≤ q := by omega
  obtain ⟨sz,mem⟩ := cert p hp pp
  have sub : witnesses p ⊆ ((Finset.Icc (p^2+1) (q^2-1)).filter Nat.Prime) := by
    intro r hr
    obtain ⟨hl,hu,prime⟩ := mem r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hu.trans (Nat.sub_le_sub_right (Nat.pow_le_pow_left hstep _) _)⟩,prime⟩
  have hc := Finset.card_le_card sub
  rw [sz] at hc
  exact_mod_cast hc
end SharpBounds
#print axioms SharpBounds.target_bound
