import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime

open Classical

namespace SharpBounds

/-- Maximum Minimal Prime-Producing Exponent max_{1 ≤ k ≤ 25 Odd} min{n ≥ 1 : k·2^n − 1 Prime} ≤ C (`max_{1 <= k <= 25 odd} min{n >= 1 : Prime(k * 2^n - 1)} <= C  (10 -> sharp 4)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ k ∈ (Finset.Icc 1 25).filter (fun k => k % 2 = 1), ∃ n : ℕ, 1 ≤ n ∧ Nat.Prime (k * 2 ^ n - 1) ∧ (n : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4) := by
  intro k hk
  obtain ⟨mem,odd⟩ := Finset.mem_filter.mp hk
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp mem
  have dis : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15 ∨ k = 17 ∨ k = 19 ∨ k = 21 ∨ k = 23 ∨ k = 25 := by omega
  rcases dis with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,by decide,by norm_num,by exact_mod_cast (show (2:ℕ) ≤ 4 by decide)⟩
  · exact ⟨1,by decide,by norm_num,by exact_mod_cast (show (1:ℕ) ≤ 4 by decide)⟩
  · exact ⟨2,by decide,by norm_num,by exact_mod_cast (show (2:ℕ) ≤ 4 by decide)⟩
  · exact ⟨1,by decide,by norm_num,by exact_mod_cast (show (1:ℕ) ≤ 4 by decide)⟩
  · exact ⟨1,by decide,by norm_num,by exact_mod_cast (show (1:ℕ) ≤ 4 by decide)⟩
  · exact ⟨2,by decide,by norm_num,by exact_mod_cast (show (2:ℕ) ≤ 4 by decide)⟩
  · exact ⟨3,by decide,by norm_num,by exact_mod_cast (show (3:ℕ) ≤ 4 by decide)⟩
  · exact ⟨1,by decide,by norm_num,by exact_mod_cast (show (1:ℕ) ≤ 4 by decide)⟩
  · exact ⟨2,by decide,by norm_num,by exact_mod_cast (show (2:ℕ) ≤ 4 by decide)⟩
  · exact ⟨1,by decide,by norm_num,by exact_mod_cast (show (1:ℕ) ≤ 4 by decide)⟩
  · exact ⟨1,by decide,by norm_num,by exact_mod_cast (show (1:ℕ) ≤ 4 by decide)⟩
  · exact ⟨4,by decide,by norm_num,by exact_mod_cast (show (4:ℕ) ≤ 4 by decide)⟩
  · exact ⟨3,by decide,by norm_num,by exact_mod_cast (show (3:ℕ) ≤ 4 by decide)⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
