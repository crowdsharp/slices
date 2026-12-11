import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-bqp-tsirelson-exceeds-classical/ -/



/-!
# Tsirelson Quantum Value Strictly Exceeds Classical CHSH Ceiling: 2 < 2√2 < 4
CrowdSharp Structural Lemma `lemma-bqp-tsirelson-exceeds-classical` (BQP & Quantum Complexity — `summit-bell-tsirelson-nonlocality`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-bqp-tsirelson-exceeds-classical`. -/
def bqp_tsirelson_exceeds_classical : Prop :=
  (2 : ℝ) < 2 * Real.sqrt 2 ∧ 2 * Real.sqrt 2 < 4

theorem target_lemma : bqp_tsirelson_exceeds_classical := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hroot : (1 : ℝ) < Real.sqrt 2 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (x := 1) zero_le_one h12
  have hupper : Real.sqrt 2 < 2 := Real.sqrt_lt_self_iff.mpr h12
  have hpos : (0 : ℝ) < 2 := by norm_num
  constructor
  · simpa only [mul_one] using mul_lt_mul_of_pos_left hroot hpos
  · rw [show (4 : ℝ) = 2 * 2 by norm_num]
    exact mul_lt_mul_of_pos_left hupper hpos

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
