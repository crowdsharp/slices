import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Exact shifted-prime covering cutoff `p_min = 2` on `[1, 7]` vs obstruction on `[1, 9]` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  (∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 7, ∃ p ∈ (Finset.Icc 2 7).filter (fun p => Nat.Prime p ∧ C ≤ (p : ℝ)), m % p = a p % p) ∧
  (∀ p0 : ℕ, C < (p0 : ℝ) → ¬ (∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 9, ∃ p ∈ (Finset.Icc p0 9).filter Nat.Prime, m % p = a p % p))

end SharpBounds

namespace SharpBounds
private def offsets (p : ℕ) : ℕ := if p=3 then 1 else if p=7 then 3 else 0

private theorem uncovered :
    ∀ a : Fin 3, ∀ b : Fin 5, ∀ c : Fin 7, ∃ i : Fin 9,
      ((i:ℕ)+1) % 3 ≠ (a:ℕ) ∧
      ((i:ℕ)+1) % 5 ≠ (b:ℕ) ∧
      ((i:ℕ)+1) % 7 ≠ (c:ℕ) := by
  decide +kernel

theorem target_bound : target_pred (2 : ℝ) := by
  constructor
  · refine ⟨offsets, ?_⟩
    have hc : ∀ i : Fin 7, ∃ p ∈ (Finset.Icc 2 7).filter Nat.Prime,
        ((i:ℕ)+1) % p = offsets p % p := by decide +kernel
    intro m hm
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hm
    have he : m-1+1=m := by omega
    have hm' := hc ⟨m-1, by omega⟩
    simp only [he] at hm'
    obtain ⟨p,hp,hmod⟩ := hm'
    refine ⟨p,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      (Finset.mem_filter.mp hp).2,?_⟩,hmod⟩
    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  · intro p₀ hp₀ h
    have hp₂ : 2 < p₀ := by exact_mod_cast hp₀
    obtain ⟨a,ha⟩ := h
    obtain ⟨i,hi₃,hi₅,hi₇⟩ := uncovered
      ⟨a 3 % 3, Nat.mod_lt _ (by decide)⟩
      ⟨a 5 % 5, Nat.mod_lt _ (by decide)⟩
      ⟨a 7 % 7, Nat.mod_lt _ (by decide)⟩
    obtain ⟨p,hp,he⟩ := ha ((i:ℕ)+1) (Finset.mem_Icc.mpr ⟨by omega,by have := i.isLt; omega⟩)
    obtain ⟨hp',hppr⟩ := Finset.mem_filter.mp hp
    have haux : p ∈ (Finset.Icc 3 9).filter Nat.Prime := by
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hp'
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hu⟩,hppr⟩
    have hc : ((Finset.Icc 3 9).filter Nat.Prime) = ({3,5,7} : Finset ℕ) := by decide +kernel
    rw [hc] at haux
    simp only [Finset.mem_insert,Finset.mem_singleton] at haux
    rcases haux with rfl | rfl | rfl
    · exact hi₃ he
    · exact hi₅ he
    · exact hi₇ he
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
