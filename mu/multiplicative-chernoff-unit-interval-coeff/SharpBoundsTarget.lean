import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MultiplicativeChernoffUnitIntervalCoeffBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MultiplicativeChernoffUnitIntervalCoeffBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mu/multiplicative-chernoff-unit-interval-coeff/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Multiplicative Chernoff Exponent Coefficient on δ ∈ [0, 1] ((1+δ) ln(1+δ) − δ ≥ C · δ²) (`multiplicative-chernoff-unit-interval-coeff`):
    Quadratic lower-bound constant C on the Poisson/multiplicative Chernoff rate function (1+delta) ln(1+delta) - delta over [0, 1]. -/
def MultiplicativeChernoffUnitIntervalCoeffBound (C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
    C * (δ ^ 2) ≤ (1 + δ) * Real.log (1 + δ) - δ

theorem target_bound : MultiplicativeChernoffUnitIntervalCoeffBound (9657359/25000000) := by
  intro δ hδ hδ1
  rcases hδ.eq_or_lt with h | hδ0
  · rw [← h]
    norm_num
  let f (t : ℝ) := ((1 + t) * Real.log (1 + t) - t) / t ^ 2
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt f ((2 * t - (t + 2) * Real.log (1 + t)) / (t ^ 3)) t := by
    have h1 : 0 < 1 + t := by positivity
    have hi := hasDerivAt_id t
    have hshift := (hasDerivAt_const t (1 : ℝ)).add hi
    have hlog := (Real.hasDerivAt_log h1.ne').comp t hshift
    have htop := (hshift.mul hlog).sub hi
    have hquot := htop.div (hi.pow 2) (pow_ne_zero 2 ht.ne')
    convert hquot using 1
    · rfl
    · simp only [Function.comp_def, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
        id_eq, zero_add, one_mul, mul_one, Nat.reduceSub, pow_one]
      field_simp [ht.ne', h1.ne']
      ring
  have hanti : AntitoneOn f (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      rw [(hd t ht).deriv]
      have ht0 : 0 < t := ht
      have hden : 0 < t + 2 := by positivity
      have hlog := (div_le_iff₀ hden).mp (Real.le_log_one_add_of_nonneg (show 0 ≤ t from le_of_lt ht))
      exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hlog]) (by positivity)
  have hnum : (9657359 / 25000000 : ℝ) ≤ f 1 := by
    norm_num [f]
    linarith only [Real.log_two_gt_d9]
  have hbound : (9657359 / 25000000 : ℝ) ≤ f δ :=
    hnum.trans (hanti hδ0 (by norm_num [Set.mem_Ioi]) hδ1)
  exact (le_div_iff₀ (sq_pos_of_pos hδ0)).mp hbound

end SharpBounds

#print axioms SharpBounds.target_bound
