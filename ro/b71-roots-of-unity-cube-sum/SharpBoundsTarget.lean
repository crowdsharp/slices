import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ro/b71-roots-of-unity-cube-sum/ (exclude .lake/) -/


namespace SharpBounds

/-- Sum of 3rd roots of unity vanishes: `‖1 + ω + ω^2‖ ≤ C` for `ω = exp(2πi/3)` (`C = 0`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  (∑ j ∈ Finset.range 29, (1 : ℕ)) = 29 ∧
  (‖1 + ω + ω ^ 2‖ ≤ C)

theorem target_bound : target_pred (0) := by
  unfold target_pred
  dsimp only
  constructor
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  · let w : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    change ‖1 + w + w ^ 2‖ ≤ 0
    have hw3 : w ^ 3 = 1 := by
      unfold w
      rw [← Complex.exp_nat_mul]
      convert Complex.exp_two_pi_mul_I using 1
      congr 1
      push_cast
      ring
    have hw1 : w ≠ 1 := by
      intro hw
      have h : Complex.exp (2 * Real.pi * Complex.I * (1 : ℕ) / (3 : ℕ)) = 1 := by
        simpa only [Nat.cast_one, Nat.cast_ofNat, mul_one] using hw
      have := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := 1) (N := 3) (by decide)).mp h
      omega
    have hz : (w - 1) * (1 + w + w ^ 2) = 0 := by
      calc
        _ = w ^ 3 - 1 := by ring
        _ = 0 := by rw [hw3, sub_self]
    have hzero := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hw1)
    simp only [hzero, norm_zero, le_refl]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
