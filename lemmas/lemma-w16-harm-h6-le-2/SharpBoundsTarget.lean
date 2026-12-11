import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- H_n^(6) ≤ 2 -/
noncomputable def lemma_w16_harm_h6_le_2_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 6) ≤ 2

theorem target_lemma : lemma_w16_harm_h6_le_2_spec := by
  have step (t : ℝ) (ht : 1 ≤ t) :
      1/(t+1)^6 + 1/(t+1) ≤ 1/t := by
    have hp : 0 < t := by linarith
    have hq : 0 < t+1 := by linarith
    have hh : t*(t+1) ≤ (t+1)^6 := by
      calc
        t*(t+1) ≤ (t+1)^2 := by nlinarith
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 6)
    calc
      _ ≤ 1/(t*(t+1))+1/(t+1) := add_le_add (one_div_le_one_div_of_le (mul_pos hp hq) hh) le_rfl
      _ = 1/t := by field_simp; ring
  have aux (j : ℕ) : (∑ k ∈ Finset.Icc 1 (j+1), (1:ℝ)/(k:ℝ)^6) + 1/((j:ℝ)+1) ≤ 2 := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j.succ+1)]
      push_cast
      have hs := step ((j:ℝ)+1) (by have := Nat.cast_nonneg (α:=ℝ) j; linarith)
      linarith only [ih,hs]
  intro n
  cases n with
  | zero => norm_num
  | succ j => exact (le_add_of_nonneg_right (by positivity)).trans (aux j)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
