import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Classical

namespace SharpBounds

/-- Per-Row Binomial Multiplicity Cap #{0 ≤ k ≤ n : C(n, k) = t} ≤ C for Every Fixed Row n ≥ 1 and Target t ≥ 2 (`For every n >= 1 and t >= 2, #{0 <= k <= n : Nat.choose n k = t} <= C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n t : ℕ), 1 ≤ n → 2 ≤ t → (((Finset.Icc 0 n).filter (fun k => Nat.choose n k = t)).card : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

private theorem half_step {n k : ℕ} (h : 2*(k+1) ≤ n) :
    Nat.choose n k < Nat.choose n (k+1) := by
  have hpos := Nat.choose_pos (show k ≤ n by omega)
  have hlt := Nat.mul_lt_mul_of_pos_left (show k+1 < n-k by omega) hpos
  rw [← Nat.choose_succ_right_eq] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

private theorem half_strict {n a b : ℕ} (hab : a < b) (hb : 2*b ≤ n) :
    Nat.choose n a < Nat.choose n b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hs := half_step hb
    by_cases h : a=b
    · simpa [h] using hs
    · exact (ih (by omega) (by omega)).trans hs

theorem target_bound : target_pred (2 : ℝ) := by
  intro n t _ _
  let S := (Finset.Icc 0 n).filter (fun k => Nat.choose n k = t)
  let side : ℕ → Bool := fun k => decide (2*k ≤ n)
  have hinj : (S : Set ℕ).InjOn side := by
    intro a ha b hb he
    have ha' := Finset.mem_filter.mp (show a ∈ S from ha)
    have hb' := Finset.mem_filter.mp (show b ∈ S from hb)
    have haₙ := (Finset.mem_Icc.mp ha'.1).2
    have hbₙ := (Finset.mem_Icc.mp hb'.1).2
    have eq_half {u v : ℕ} (hu : 2*u ≤ n) (hv : 2*v ≤ n)
        (huv : Nat.choose n u = Nat.choose n v) : u=v := by
      rcases lt_trichotomy u v with h | h | h
      · exact ((half_strict h hv).ne huv).elim
      · exact h
      · exact ((half_strict h hu).ne huv.symm).elim
    by_cases h : 2*a ≤ n
    · have h' : 2*b ≤ n := by simpa [side,h,eq_comm] using he
      exact eq_half h h' (ha'.2.trans hb'.2.symm)
    · have h' : ¬ 2*b ≤ n := by simpa [side,h,eq_comm] using he
      have hm : n-a=n-b := eq_half (by omega) (by omega)
        ((Nat.choose_symm haₙ).trans (ha'.2.trans (hb'.2.symm.trans (Nat.choose_symm hbₙ).symm)))
      omega
  have hc : S.card ≤ 2 := by
    simpa using Finset.card_le_card_of_injOn side
      (show Set.MapsTo side (S : Set ℕ) (Finset.univ : Finset Bool) from fun k _ => Finset.mem_univ _)
      hinj
  exact_mod_cast hc

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
