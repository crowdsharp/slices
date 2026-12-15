import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Carmichael Pseudoprime Witness n = 1729 ≤ C (Carmichael absolute Fermat pseudoprime n = 1729). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ¬Nat.Prime 1729 ∧ (∀ a : ZMod 1729, a ^ 1729 = a) ∧ (1729 : ℝ) ≤ C

theorem target_bound : target_pred (1729) := by
  unfold target_pred
  refine ⟨by norm_num, ?_, by norm_num⟩
  have merge {r s : ℕ} (hcop : r.Coprime s)
      (hr : ∀ x : ZMod r, x ^ 1729 = x) (hs : ∀ x : ZMod s, x ^ 1729 = x) :
      ∀ x : ZMod (r * s), x ^ 1729 = x := by
    intro x
    apply (ZMod.chineseRemainder hcop).injective
    rw [map_pow]
    exact Prod.ext (hr _) (hs _)
  have hp7 : ∀ x : ZMod 7, x ^ 1729 = x := by
    letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    intro x
    by_cases hx : x = 0
    · simp only [hx, zero_pow (by decide : (1729 : ℕ) ≠ 0)]
    · have h := ZMod.pow_card_sub_one_eq_one hx
      rw [show (1729 : ℕ) = (7 - 1) * 288 + 1 by norm_num, pow_succ, pow_mul, h, one_pow, one_mul]
  have hp13 : ∀ x : ZMod 13, x ^ 1729 = x := by
    letI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    intro x
    by_cases hx : x = 0
    · simp only [hx, zero_pow (by decide : (1729 : ℕ) ≠ 0)]
    · have h := ZMod.pow_card_sub_one_eq_one hx
      rw [show (1729 : ℕ) = (13 - 1) * 144 + 1 by norm_num, pow_succ, pow_mul, h, one_pow, one_mul]
  have hp19 : ∀ x : ZMod 19, x ^ 1729 = x := by
    letI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    intro x
    by_cases hx : x = 0
    · simp only [hx, zero_pow (by decide : (1729 : ℕ) ≠ 0)]
    · have h := ZMod.pow_card_sub_one_eq_one hx
      rw [show (1729 : ℕ) = (19 - 1) * 96 + 1 by norm_num, pow_succ, pow_mul, h, one_pow, one_mul]
  exact merge (r := 7) (s := 13 * 19) (by decide) hp7
    (merge (r := 13) (s := 19) (by decide) hp13 hp19)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
