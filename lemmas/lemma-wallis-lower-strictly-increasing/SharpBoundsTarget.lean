/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_wallis_lower_strictly_increasing_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_wallis_lower_strictly_increasing_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-wallis-lower-strictly-increasing`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-wallis-lower-strictly-increasing/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Wallis Lower Product Strict Increase (W_n < W_{n+1} for All n ≥ 1) (`lemma-wallis-lower-strictly-increasing`): Proves that the lower Wallis partial products W_n = ∏_{k=1}^n 4k²/(4k² − 1) form a strictly increasing positive sequence. -/
def lemma_wallis_lower_strictly_increasing_spec : Prop :=
  ∀ (k : ℕ) (W : ℝ), 1 ≤ k → 0 < W →
    W < W * ((4 * (k : ℝ) ^ 2) / (4 * (k : ℝ) ^ 2 - 1))


private theorem wallisFactor_gt_one {x : ℝ} (hx : 1 ≤ x) :
    1 < (4 * x ^ 2) / (4 * x ^ 2 - 1) := by
  have hx2 : 1 ≤ x ^ 2 := by
    simpa only [one_pow] using (sq_le_sq₀ zero_le_one (by linarith : 0 ≤ x)).mpr hx
  have hden : 0 < 4 * x ^ 2 - 1 := by linarith
  apply (lt_div_iff₀ hden).2
  linarith

theorem target_lemma : lemma_wallis_lower_strictly_increasing_spec := by
  intro k W hk hW
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  simpa only [mul_one] using mul_lt_mul_of_pos_left (wallisFactor_gt_one hk') hW

#print axioms target_lemma

end CrowdSharp.Lemmas
