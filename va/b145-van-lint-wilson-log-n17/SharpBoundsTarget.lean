import Mathlib.Analysis.Complex.ExponentialBounds

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under va/b145-van-lint-wilson-log-n17/ (exclude .lake/) -/


namespace SharpBounds

/-- Van Lint–Wilson Log Latin-Square Bound (n = 17) (n = 17). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ j ∈ Finset.Icc 1 17, Real.log ((Nat.factorial j : ℕ) : ℝ) / (j : ℝ)

private noncomputable def expansion (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 11, t ^ (2*i+1) / (2*(i:ℝ)+1)

private theorem logLower (m j : ℕ) (t L : ℝ) (h0 : 0 ≤ t) (h1 : t < 1)
    (hfac : (2:ℝ)^j * ((1+t)/(1-t)) ≤ (m:ℝ))
    (hnum : L ≤ j * (0.6931471803:ℝ) + 2*expansion t) :
    L ≤ Real.log (m:ℝ) := by
  have hL := Real.sum_range_le_log_div h0 h1 11
  push_cast at hL
  have jL := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j)
  have ht : 0 < (1+t)/(1-t) := div_pos (by linarith) (by linarith)
  have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^j * ((1+t)/(1-t))) hfac
  rw [Real.log_mul (by positivity) ht.ne', Real.log_pow] at hlog
  unfold expansion at hnum
  linarith only [hL,jL,hnum,hlog]


private theorem logFactorial2 : (6931471803/10000000000:ℝ) ≤ Real.log (2:ℝ) := by
  linarith only [Real.log_two_gt_d9]

private theorem logFactorial3 : (447939867177/250000000000:ℝ) ≤ Real.log (6:ℝ) := by
  apply logLower 6 2 (1/5 : ℝ) (447939867177/250000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem logFactorial4 : (794513457327/250000000000:ℝ) ≤ Real.log (24:ℝ) := by
  apply logLower 24 4 (1/5 : ℝ) (794513457327/250000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem logFactorial5 : (2393745870611/500000000000:ℝ) ≤ Real.log (120:ℝ) := by
  apply logLower 120 6 (7/23 : ℝ) (2393745870611/500000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem logFactorial6 : (657925120967/100000000000:ℝ) ≤ Real.log (720:ℝ) := by
  apply logLower 720 9 (13/77 : ℝ) (657925120967/100000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem logFactorial7 : (4262580678973/500000000000:ℝ) ≤ Real.log (5040:ℝ) := by
  apply logLower 5040 12 (59/571 : ℝ) (4262580678973/500000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem logFactorial8 : (5302301449423/500000000000:ℝ) ≤ Real.log (40320:ℝ) := by
  apply logLower 40320 15 (59/571 : ℝ) (5302301449423/500000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem logFactorial9 : (6400913737701/500000000000:ℝ) ≤ Real.log (362880:ℝ) := by
  apply logLower 362880 18 (787/4883 : ℝ) (6400913737701/500000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem logFactorial10 : (236006446369/15625000000:ℝ) ≤ Real.log (3628800:ℝ) := by
  apply logLower 3628800 21 (5983/22367 : ℝ) (236006446369/15625000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem logFactorial11 : (28003692543/1600000000:ℝ) ≤ Real.log (39916800:ℝ) := by
  apply logLower 39916800 25 (24853/286997 : ℝ) (28003692543/1600000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem logFactorial12 : (19987214488383/1000000000000:ℝ) ≤ Real.log (479001600:ℝ) := by
  apply logLower 479001600 28 (205631/729919 : ℝ) (19987214488383/1000000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem logFactorial13 : (4510432768961/200000000000:ℝ) ≤ Real.log (6227020800:ℝ) := by
  apply logLower 6227020800 32 (1886771/10275379 : ℝ) (4510432768961/200000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem logFactorial14 : (1259561058669/50000000000:ℝ) ≤ Real.log (87178291200:ℝ) := by
  apply logLower 87178291200 36 (9013093/76121957 : ℝ) (1259561058669/50000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem logFactorial15 : (27899271373443/1000000000000:ℝ) ≤ Real.log (1307674368000:ℝ) := by
  apply logLower 1307674368000 40 (101641963/1175383787 : ℝ) (27899271373443/1000000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem logFactorial16 : (30671860094643/1000000000000:ℝ) ≤ Real.log (20922789888000:ℝ) := by
  apply logLower 20922789888000 44 (101641963/1175383787 : ℝ) (30671860094643/1000000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem logFactorial17 : (33505073437659/1000000000000:ℝ) ≤ Real.log (355687428096000:ℝ) := by
  apply logLower 355687428096000 48 (2264784283/19444653467 : ℝ) (33505073437659/1000000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

theorem target_bound : target_pred (21807406739/1000000000) := by
  unfold target_pred
  have h : Finset.Icc (1:ℕ) 17 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17} : Finset ℕ) := by decide +kernel
  rw [h]
  norm_num [Finset.sum_insert, Finset.sum_singleton, Nat.factorial_succ, Real.log_one]
  linarith only [logFactorial2, logFactorial3, logFactorial4, logFactorial5, logFactorial6, logFactorial7, logFactorial8, logFactorial9, logFactorial10, logFactorial11, logFactorial12, logFactorial13, logFactorial14, logFactorial15, logFactorial16, logFactorial17]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
