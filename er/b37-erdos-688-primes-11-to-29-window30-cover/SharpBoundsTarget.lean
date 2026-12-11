import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Card

open Classical

namespace SharpBounds

/-- Maximum Covered Count in [1, 30] by Single Residue Classes Modulo Primes p ∈ [11, 29]: ≥ C (`max_{(a_p)} |{m in [1, 30] : exists p in [11, 29] prime, m == a_p (mod p)}| >= C  (greedy 13, disjoint optimum 14)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ f : ℕ → ℕ, C ≤ ((((Finset.Icc 1 30).filter (fun m => ∃ p ∈ (Finset.Icc 11 29).filter Nat.Prime, m % p = f p % p)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
private def offsets (p : ℕ) : ℕ := if p = 11 then 2 else if p = 13 then 3 else if p = 17 then 4 else if p = 19 then 6 else if p = 23 then 5 else if p = 29 then 1 else 0

theorem target_bound : target_pred (14 : ℝ) := by
  refine ⟨offsets, ?_⟩
  let W := ({1, 2, 3, 4, 5, 6, 13, 16, 21, 24, 25, 28, 29, 30} : Finset ℕ)
  have hw : W.card = 14 := by decide +kernel
  suffices h : W ⊆ ((Finset.Icc 1 30).filter
    (fun m => ∃ p ∈ (Finset.Icc 11 29).filter Nat.Prime, m % p = offsets p % p)) by
    have hh := Finset.card_le_card h
    rw [hw] at hh
    exact_mod_cast hh
  intro m hm
  simp only [W,Finset.mem_insert,Finset.mem_singleton] at hm
  simp only [Finset.mem_filter]
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, 29, by decide, by decide⟩
  · exact ⟨by decide, 11, by decide, by decide⟩
  · exact ⟨by decide, 13, by decide, by decide⟩
  · exact ⟨by decide, 17, by decide, by decide⟩
  · exact ⟨by decide, 23, by decide, by decide⟩
  · exact ⟨by decide, 19, by decide, by decide⟩
  · exact ⟨by decide, 11, by decide, by decide⟩
  · exact ⟨by decide, 13, by decide, by decide⟩
  · exact ⟨by decide, 17, by decide, by decide⟩
  · exact ⟨by decide, 11, by decide, by decide⟩
  · exact ⟨by decide, 19, by decide, by decide⟩
  · exact ⟨by decide, 23, by decide, by decide⟩
  · exact ⟨by decide, 13, by decide, by decide⟩
  · exact ⟨by decide, 29, by decide, by decide⟩
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
