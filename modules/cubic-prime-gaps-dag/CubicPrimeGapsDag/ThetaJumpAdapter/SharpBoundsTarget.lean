import CubicPrimeGapsDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CubicPrimeGapsDag.ThetaJumpAdapter
open CubicPrimeGapsDag.Specs
open scoped Classical

theorem theta_jump_adapter_ok : ThetaJumpAdapterSpec := by
  intro n hn
  let lo := n ^ 3
  let hi := (n + 1) ^ 3 - 1
  let s := (Finset.Icc 1 lo).filter Nat.Prime
  let t := (Finset.Icc 1 hi).filter Nat.Prime
  have hcubes : lo < (n + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by decide)
  have hsub : s ⊆ t := by
    intro p hp
    simp only [s, t, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, by dsimp [hi]; omega⟩, hp.2⟩
  have hgap (p : ℕ) : p ∈ t \ s ↔ lo < p ∧ p < (n + 1)^3 ∧ Nat.Prime p := by
    simp only [s, t, hi, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, hp⟩, hnot⟩
      refine ⟨?_, by omega, hp⟩
      by_contra h
      exact hnot ⟨⟨h₁, Nat.le_of_not_gt h⟩, hp⟩
    · rintro ⟨h₁, h₂, hp⟩
      refine ⟨⟨⟨hp.one_lt.le, by omega⟩, hp⟩, ?_⟩
      exact fun h => (not_le_of_gt h₁) h.1.2
  change (∑ p ∈ s, Real.log (p : ℝ)) < (∑ p ∈ t, Real.log (p : ℝ)) ↔ _
  rw [← Finset.sum_sdiff hsub (f := fun p : ℕ => Real.log (p : ℝ))]
  constructor
  · intro h
    have hne : (t \ s).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      simp [he] at h
    obtain ⟨p, hp⟩ := hne
    exact ⟨p, (hgap p).mp hp⟩
  · rintro ⟨p, hp⟩
    have hlog (q : ℕ) (hq : q ∈ t \ s) : 0 < Real.log (q : ℝ) :=
      Real.log_pos (by exact_mod_cast ((hgap q).mp hq).2.2.one_lt)
    have hpos := Finset.sum_pos' (fun q hq => (hlog q hq).le)
      ⟨p, (hgap p).mpr hp, hlog p ((hgap p).mpr hp)⟩
    exact lt_add_of_pos_left _ hpos

#print axioms theta_jump_adapter_ok
end CubicPrimeGapsDag.ThetaJumpAdapter
