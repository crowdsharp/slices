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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b101-carmichael-number-1105/ (exclude .lake/) -/


namespace SharpBounds

/-- Carmichael Pseudoprime Witness n = 1105 ≤ C (Carmichael absolute Fermat pseudoprime n = 1105). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ¬Nat.Prime 1105 ∧ (∀ a : ZMod 1105, a ^ 1105 = a) ∧ (1105 : ℝ) ≤ C

theorem target_bound : target_pred (1115) := by
  unfold target_pred
  refine ⟨by norm_num, ?_, by norm_num⟩
  have merge {r s : ℕ} (hcop : r.Coprime s)
      (hr : ∀ x : ZMod r, x ^ 1105 = x) (hs : ∀ x : ZMod s, x ^ 1105 = x) :
      ∀ x : ZMod (r * s), x ^ 1105 = x := by
    intro x
    apply (ZMod.chineseRemainder hcop).injective
    rw [map_pow]
    exact Prod.ext (hr _) (hs _)
  have hp5 : ∀ x : ZMod 5, x ^ 1105 = x := by
    letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    intro x
    by_cases hx : x = 0
    · simp only [hx, zero_pow (by decide : (1105 : ℕ) ≠ 0)]
    · have h := ZMod.pow_card_sub_one_eq_one hx
      rw [show (1105 : ℕ) = (5 - 1) * 276 + 1 by norm_num, pow_succ, pow_mul, h, one_pow, one_mul]
  have hp13 : ∀ x : ZMod 13, x ^ 1105 = x := by
    letI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    intro x
    by_cases hx : x = 0
    · simp only [hx, zero_pow (by decide : (1105 : ℕ) ≠ 0)]
    · have h := ZMod.pow_card_sub_one_eq_one hx
      rw [show (1105 : ℕ) = (13 - 1) * 92 + 1 by norm_num, pow_succ, pow_mul, h, one_pow, one_mul]
  have hp17 : ∀ x : ZMod 17, x ^ 1105 = x := by
    letI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    intro x
    by_cases hx : x = 0
    · simp only [hx, zero_pow (by decide : (1105 : ℕ) ≠ 0)]
    · have h := ZMod.pow_card_sub_one_eq_one hx
      rw [show (1105 : ℕ) = (17 - 1) * 69 + 1 by norm_num, pow_succ, pow_mul, h, one_pow, one_mul]
  exact merge (r := 5) (s := 13 * 17) (by decide) hp5
    (merge (r := 13) (s := 17) (by decide) hp13 hp17)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
