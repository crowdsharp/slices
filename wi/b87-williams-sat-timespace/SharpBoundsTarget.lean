import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Ring.RingNF

/- @donor: cos-pi-over-seven-algebraic-lower-bound | Certifies rational lower bounds for twice cos(pi/7) via its cubic equation. -/
namespace SharpBounds.CosPiSeven

theorem lower_bound (q : ℝ) (_hq : 3 / 2 ≤ q) (hqpoly : q ^ 3 - q ^ 2 - 2 * q + 1 ≤ 0) :
    q ≤ 2 * Real.cos (Real.pi / 7) := by
  let w := Real.pi / 7
  let t := 2 * Real.cos w
  have hw_nonneg : 0 ≤ w := div_nonneg Real.pi_pos.le (by norm_num)
  have hw_le : w ≤ 4 / 7 := div_le_div_of_nonneg_right Real.pi_lt_four.le (by norm_num)
  have hwsq : w ^ 2 ≤ (4 / 7 : ℝ) ^ 2 := pow_le_pow_left₀ hw_nonneg hw_le _
  have ht : 3 / 2 ≤ t := by
    dsimp [t]
    linarith [Real.one_sub_sq_div_two_le_cos (x := w)]
  have hcos : Real.cos (4 * w) = -Real.cos (3 * w) := by
    rw [show 4 * w = Real.pi - 3 * w by dsimp [w]; ring, Real.cos_pi_sub]
  rw [show 4 * w = 2 * (2 * w) by ring, Real.cos_two_mul, Real.cos_two_mul, Real.cos_three_mul] at hcos
  have hquartic : (t + 2) * (t ^ 3 - t ^ 2 - 2 * t + 1) = 0 := by
    dsimp [t]
    nlinarith only [hcos]
  have htpoly : t ^ 3 - t ^ 2 - 2 * t + 1 = 0 :=
    (mul_eq_zero.mp hquartic).resolve_left (by linarith)
  change q ≤ t
  by_contra! hlt
  have hcross : 0 ≤ (q - 1) * (t - 1) := mul_nonneg (by linarith) (by linarith)
  have hfactor : 0 < q ^ 2 + q * t + t ^ 2 - q - t - 2 := by
    nlinarith [sq_nonneg (q - 1), sq_nonneg (t - 1)]
  have hdiff := mul_pos (sub_pos.mpr hlt) hfactor
  nlinarith only [hdiff, hqpoly, htpoly]

example : (18019377 / 10000000 : ℝ) ≤ 2 * Real.cos (Real.pi / 7) :=
  lower_bound _ (by norm_num) (by norm_num)

end SharpBounds.CosPiSeven
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under wi/b87-williams-sat-timespace/ (exclude .lake/) -/


namespace SharpBounds

/-- Ryan Williams (2008) unconditional SAT time-space exponent `2 * Real.cos (Real.pi / 7) ≥ C` (`≈ 1.801938`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let c : ℝ := 2 * Real.cos (Real.pi / 7)
  (∑ j ∈ Finset.range 31, (1 : ℕ)) = 31 ∧
  (C ≤ c)

theorem target_bound : target_pred (18019377/10000000) := by
  refine ⟨?_, SharpBounds.CosPiSeven.lower_bound _ (by norm_num) (by norm_num)⟩
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, mul_one]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
