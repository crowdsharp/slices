/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_banach_aposteriori_error/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Banach Contraction A-Posteriori Stopping Certificate ‖x_k − x*‖ ≤ (q/(1 − q))‖x_k − x_{k−1}‖ (`lemma-banach-aposteriori-error`): Standalone observable stopping-criterion lemma bounding true distance to x* purely from consecutive step displacement. -/
def lemma_banach_aposteriori_error_spec : Prop :=
  ∀ (q dist_Tx_xs dist_x_xs dist_Tx_x : ℝ),
    0 ≤ q → q < 1 →
    dist_Tx_xs ≤ q * dist_x_xs →
    dist_x_xs ≤ dist_Tx_x + dist_Tx_xs →
    dist_Tx_xs ≤ (q / (1 - q)) * dist_Tx_x

theorem target_lemma : lemma_banach_aposteriori_error_spec := by
  intro q dist_Tx_xs dist_x_xs dist_Tx_x hq hq1 hc ht
  have hp : 0 < 1-q := sub_pos.mpr hq1
  have hb : (1-q)*dist_Tx_xs ≤ q*dist_Tx_x := by
    nlinarith [mul_le_mul_of_nonneg_left ht hq]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hp).2 (by simpa [mul_comm] using hb)

#print axioms target_lemma

end CrowdSharp.Lemmas
