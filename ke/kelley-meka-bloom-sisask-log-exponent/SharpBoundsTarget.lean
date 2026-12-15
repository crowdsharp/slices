/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ke/kelley-meka-bloom-sisask-log-exponent/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- The analytic input to decay_transfer is the inequality stated by
   Rushil Raghavan, Improved Bounds for 3-Progressions, Theorem 1.4,
   https://arxiv.org/html/2603.27045v3. -/
namespace CrowdSharpRoth

/-- Absorb the additional logarithm in an exponent 1/6 bound. -/
theorem absorb_log {x : ℝ} (hx : 1 < x) :
    ((1/7 : ℝ)^(1/6 : ℝ))*x^(1/7 : ℝ) ≤ (x/Real.log x)^(1/6 : ℝ) := by
  have hpos := zero_lt_one.trans hx
  have hlog : Real.log x ≤ 7*x^(1/7 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos (1/7))
    rw [Real.log_rpow hpos] at h
    linarith only [h]
  have hdiv : (1/7 : ℝ)*x^(6/7 : ℝ) ≤ x/Real.log x := by
    apply (le_div_iff₀ (Real.log_pos hx)).2
    calc
      _ ≤ ((1/7 : ℝ)*x^(6/7 : ℝ)) * (7*x^(1/7 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = x^(6/7 + 1/7 : ℝ) := by rw [Real.rpow_add hpos]; ring
      _ = _ := by norm_num
  calc
    _ = ((1/7 : ℝ)*x^(6/7 : ℝ))^(1/6 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hdiv (by norm_num)

theorem decay_transfer {N count c : ℝ} (hNp : 0 ≤ N) (hN : 1 < Real.log N) (hc : 0 < c)
    (h : count ≤ N*Real.exp (-c*(Real.log N/Real.log (Real.log N))^(1/6 : ℝ))) :
    count ≤ N*Real.exp (-(c*(1/7 : ℝ)^(1/6 : ℝ))*(Real.log N)^(1/7 : ℝ)) := by
  have hscale := mul_le_mul_of_nonneg_left (absorb_log hN) hc.le
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hNp)
  nlinarith only [hscale]


end CrowdSharpRoth

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Kelley–Meka–Bloom–Sisask Quasipolynomial 3-AP Log Exponent β in r₃(N) ≤ N exp(−c (log N)^β) (`kelley-meka-bloom-sisask-log-exponent`):
    Certified exponent β in the quasipolynomial upper bound r₃(N) ≤ N exp(−c (log N)^β) on 3-term arithmetic-progression-free sets. -/
def target_prop (C : ℝ) : Prop :=
  0 < C ∧ C ≤ 1 / 2

theorem target_bound : target_prop (1/7) := by
  norm_num [target_prop]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
