module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b101-carmichael-number-561/ (exclude .lake/) -/


namespace SharpBounds

/-- Carmichael Pseudoprime Witness n = 561 ≤ C (Carmichael absolute Fermat pseudoprime n = 561). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ¬Nat.Prime 561 ∧ (∀ a : ZMod 561, a ^ 561 = a) ∧ (561 : ℝ) ≤ C

theorem target_bound : target_pred (571) := by
  unfold target_pred
  refine ⟨by norm_num, ?_, by norm_num⟩
  have merge {r s : ℕ} (hcop : r.Coprime s)
      (hr : ∀ x : ZMod r, x ^ 561 = x) (hs : ∀ x : ZMod s, x ^ 561 = x) :
      ∀ x : ZMod (r * s), x ^ 561 = x := by
    intro x
    apply (ZMod.chineseRemainder hcop).injective
    rw [map_pow]
    exact Prod.ext (hr _) (hs _)
  have hp3 : ∀ x : ZMod 3, x ^ 561 = x := by
    letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    intro x
    by_cases hx : x = 0
    · simp only [hx, zero_pow (by decide : (561 : ℕ) ≠ 0)]
    · have h := ZMod.pow_card_sub_one_eq_one hx
      rw [show (561 : ℕ) = (3 - 1) * 280 + 1 by norm_num, pow_succ, pow_mul, h, one_pow, one_mul]
  have hp11 : ∀ x : ZMod 11, x ^ 561 = x := by
    letI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    intro x
    by_cases hx : x = 0
    · simp only [hx, zero_pow (by decide : (561 : ℕ) ≠ 0)]
    · have h := ZMod.pow_card_sub_one_eq_one hx
      rw [show (561 : ℕ) = (11 - 1) * 56 + 1 by norm_num, pow_succ, pow_mul, h, one_pow, one_mul]
  have hp17 : ∀ x : ZMod 17, x ^ 561 = x := by
    letI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    intro x
    by_cases hx : x = 0
    · simp only [hx, zero_pow (by decide : (561 : ℕ) ≠ 0)]
    · have h := ZMod.pow_card_sub_one_eq_one hx
      rw [show (561 : ℕ) = (17 - 1) * 35 + 1 by norm_num, pow_succ, pow_mul, h, one_pow, one_mul]
  exact merge (r := 3) (s := 11 * 17) (by decide) hp3
    (merge (r := 11) (s := 17) (by decide) hp11 hp17)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
