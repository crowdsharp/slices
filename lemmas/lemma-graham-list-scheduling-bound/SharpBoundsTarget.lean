import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_graham_list_scheduling_bound/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Graham's (2 − 1/m) Parallel Machine List-Scheduling Inequality (`lemma-graham-list-scheduling-bound`): Standalone Graham 1966 work-conservation inequality proving greedy list scheduling never exceeds (2 − 1/m) OPT. -/
def lemma_graham_list_scheduling_bound_spec : Prop :=
  ∀ (m : ℕ) (s_last p_last sum_other OPT : ℝ),
    1 ≤ m → 0 ≤ p_last → p_last ≤ OPT →
    sum_other + p_last ≤ (m : ℝ) * OPT →
    (m : ℝ) * s_last ≤ sum_other →
    s_last + p_last ≤ (2 - (1 : ℝ) / (m : ℝ)) * OPT

theorem target_lemma : lemma_graham_list_scheduling_bound_spec := by
  intro m s p other opt hm _ hp hsum hstart
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith only [hm₁]
  apply (mul_le_mul_iff_of_pos_right hm₀).mp
  have hscale : (2 - (1 : ℝ) / (m : ℝ)) * opt * m =
      (m : ℝ) * opt + ((m : ℝ) - 1) * opt := by
    field_simp [hm₀.ne']
    ring
  rw [hscale]
  have hproc := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hm₁)
  nlinarith only [hsum, hstart, hproc]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
