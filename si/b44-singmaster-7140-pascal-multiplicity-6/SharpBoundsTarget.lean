import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

open Classical

namespace SharpBounds

/-- Smallest Pascal Entry t > 3,003 With Multiplicity N(t) ≥ 6: t ≤ C (7,140 = C(120, 2) = C(36, 3)) (`min{t > 3003 : |{(n,k) : 1 <= k < n <= t, C(n,k) = t}| >= 6} <= C  (10000 -> sharp 7140)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ t ∈ Finset.Icc 3004 10000, 6 ≤ (((Finset.Icc 2 t).sum (fun n => ((Finset.Icc 1 (n - 1)).filter (fun k => Nat.choose n k = t)).card)) : ℕ) ∧ ((t : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

private theorem count_witnesses {t : ℕ} {s : Finset (Σ _ : ℕ, ℕ)} (hc : 6 ≤ s.card)
    (hs : ∀ p ∈ s, 2 ≤ p.1 ∧ p.1 ≤ t ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1-1 ∧ Nat.choose p.1 p.2 = t) :
    6 ≤ ∑ n ∈ Finset.Icc 2 t, ((Finset.Icc 1 (n-1)).filter (fun k => Nat.choose n k = t)).card := by
  rw [← Finset.card_sigma]
  refine hc.trans (Finset.card_le_card ?_)
  intro p hp
  rcases hs p hp with ⟨hn, hn', hk, hk', he⟩
  exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hn, hn'⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hk'⟩, he⟩⟩

theorem target_bound : target_pred (7140 : ℝ) := by
  let witnesses : Finset (Σ _ : ℕ, ℕ) := {⟨36, 3⟩, ⟨36, 33⟩, ⟨120, 2⟩, ⟨120, 118⟩, ⟨7140, 1⟩, ⟨7140, 7139⟩}
  have hs : ∀ p ∈ witnesses, 2 ≤ p.1 ∧ p.1 ≤ 7140 ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1-1 ∧
      Nat.choose p.1 p.2 = 7140 := by
    intro p hp
    simp only [witnesses, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      change Nat.choose 36 3 = 7140
      rw [Nat.choose_eq_fast_choose]
      decide
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      change Nat.choose 36 33 = 7140
      rw [show (33:ℕ)=36-3 by decide, Nat.choose_symm (by decide : 3≤36)]
      rw [Nat.choose_eq_fast_choose]
      decide
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      change Nat.choose 120 2 = 7140
      rw [Nat.choose_eq_fast_choose]
      decide
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      change Nat.choose 120 118 = 7140
      rw [show (118:ℕ)=120-2 by decide, Nat.choose_symm (by decide : 2≤120)]
      rw [Nat.choose_eq_fast_choose]
      decide
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      change Nat.choose 7140 1 = 7140
      rw [Nat.choose_eq_fast_choose]
      decide
    · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      change Nat.choose 7140 7139 = 7140
      rw [show (7139:ℕ)=7140-1 by decide, Nat.choose_symm (by decide : 1≤7140)]
      rw [Nat.choose_eq_fast_choose]
      decide
  have hcard : witnesses.card = 6 := by decide
  exact ⟨7140, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, count_witnesses hcard.ge hs, by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
