/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/li/b46-linnik-1modq-exponent-ratio-q3-to-30-upper/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Finite Linnik 1-mod-q Exponent Peak max_{3≤q≤30} (log p_{min}(q; 1) / log q) ≤ C (log 191 / log 19 ≈ 1.78379) (`max_{3 <= q <= 30} log(min{p prime : p == 1 mod q}) / log q <= C  (5/2 -> sharp log 191 / log 19)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ q ∈ Finset.Icc 3 30, ∃ p ∈ Finset.Icc 2 400, Nat.Prime p ∧ p % q = 1 ∧ Real.log (p : ℝ) / Real.log (q : ℝ) ≤ C


set_option maxRecDepth 8192
set_option maxHeartbeats 350000

private theorem certified (q p : ℕ) (hq : 3 ≤ q)
    (hpRange : p ∈ Finset.Icc 2 400) (hp : p.Prime) (hmod : p % q = 1)
    (hpow : p ^ 125 ≤ q ^ 223) :
    ∃ p ∈ Finset.Icc 2 400, Nat.Prime p ∧ p % q = 1 ∧
      Real.log (p : ℝ) / Real.log (q : ℝ) ≤ 223 / 125 := by
  refine ⟨p, hpRange, hp, hmod, ?_⟩
  have hpPos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hqPos : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hpowReal : (p : ℝ) ^ 125 ≤ (q : ℝ) ^ 223 := by exact_mod_cast hpow
  have hlog := Real.log_le_log (pow_pos hpPos 125) hpowReal
  rw [Real.log_pow, Real.log_pow] at hlog
  apply (div_le_iff₀ (Real.log_pos hqPos)).mpr
  norm_num at hlog
  linarith

theorem target_bound : target_pred (223 / 125) := by
  intro q hq
  obtain ⟨hqLo, hqHi⟩ := Finset.mem_Icc.mp hq
  interval_cases q
  · exact certified _ 7 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 11 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 7 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 29 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 17 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 19 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 11 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 23 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 13 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 53 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 29 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 31 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 17 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 103 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 19 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 191 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 41 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 43 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 23 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 47 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 73 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 101 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 53 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 109 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 29 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 59 (by decide) (by decide) (by norm_num) (by decide) (by decide)
  · exact certified _ 31 (by decide) (by decide) (by norm_num) (by decide) (by decide)

#print axioms target_bound
end SharpBounds
