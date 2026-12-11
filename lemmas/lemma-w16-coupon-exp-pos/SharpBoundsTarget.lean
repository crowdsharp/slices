import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- E[T_n] > 0 -/
noncomputable def lemma_w16_coupon_exp_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)

theorem target_lemma : lemma_w16_coupon_exp_pos_spec := by
  intro n hn
  have h := Finset.single_le_sum (s:=Finset.Icc 1 n) (f:=fun k : ℕ => (1:ℝ)/(k:ℝ))
    (fun k _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩)
  norm_num only [Nat.cast_one,div_one] at h
  have lower : (n:ℝ) ≤ (n:ℝ) * ∑ k ∈ Finset.Icc 1 n, (1:ℝ)/(k:ℝ) := by
    simpa using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)
  exact lt_of_lt_of_le (by exact_mod_cast (show 0<n by omega)) lower

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
