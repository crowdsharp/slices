/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23WaringLegendreThreeSquaresBound (M : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23WaringLegendreThreeSquaresBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under wa/b23-waring-legendre-three-squares/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec: no integer of the form `4^a * (8*b + 7)` is a sum of three
    integer squares (exact modulus `M = 8`). -/
def B23WaringLegendreThreeSquaresBound (M : ℝ) : Prop :=
  M = 8 ∧ ∀ a b x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 ≠ 4 ^ a * (8 * b + 7)

private theorem sq_mod_eight (x : ℕ) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have ht := Nat.mod_lt x (by norm_num : 0 < 8)
  generalize x % 8 = t at ht ⊢
  interval_cases t <;> norm_num

private theorem sq_mod_four (x : ℕ) : x ^ 2 % 4 = x % 2 := by
  rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd x (by norm_num : 2 ∣ 4)]
  have ht := Nat.mod_lt x (by norm_num : 0 < 4)
  generalize x % 4 = t at ht ⊢
  interval_cases t <;> norm_num

private theorem mod_eight_obstruction (b x y z : ℕ) :
    x ^ 2 + y ^ 2 + z ^ 2 ≠ 8 * b + 7 := by
  intro h
  have hh : (x ^ 2 + y ^ 2 + z ^ 2) % 8 = 7 := by omega
  rw [Nat.add_mod (x ^ 2 + y ^ 2) (z ^ 2), Nat.add_mod (x ^ 2) (y ^ 2)] at hh
  rcases sq_mod_eight x with hx | hx | hx <;>
    rcases sq_mod_eight y with hy | hy | hy <;>
    rcases sq_mod_eight z with hz | hz | hz <;>
    simp [hx, hy, hz] at hh

private theorem from_four_dvd (x y z : ℕ) (h : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z := by
  rw [Nat.add_mod (x ^ 2 + y ^ 2) (z ^ 2), Nat.add_mod (x ^ 2) (y ^ 2),
    sq_mod_four x, sq_mod_four y, sq_mod_four z] at h
  simp only [Nat.dvd_iff_mod_eq_zero]
  omega

theorem target_bound : B23WaringLegendreThreeSquaresBound 8 := by
  refine ⟨rfl, ?_⟩
  intro a
  induction a with
  | zero =>
    intro b x y z
    simpa using mod_eight_obstruction b x y z
  | succ a ih =>
    intro b x y z h
    have h4 : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0 := by
      rw [h, show 4 ^ (a + 1) * (8 * b + 7) = (4 ^ a * (8 * b + 7)) * 4 by
        rw [pow_succ]
        ring]
      omega
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩ := from_four_dvd x y z h4
    apply ih b u v w
    rw [hu, hv, hw, show 4 ^ (a + 1) = 4 ^ a * 4 by exact pow_succ 4 a] at h
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    calc
      4 * (u ^ 2 + v ^ 2 + w ^ 2) = (2 * u) ^ 2 + (2 * v) ^ 2 + (2 * w) ^ 2 := by ring
      _ = (4 ^ a * 4) * (8 * b + 7) := h
      _ = 4 * (4 ^ a * (8 * b + 7)) := by ring
end SharpBounds

#print axioms SharpBounds.target_bound
