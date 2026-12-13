import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_shearer_lll_le_inv_d_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_shearer_lll_le_inv_d_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-shearer-lll-le-inv-d`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-shearer-lll-le-inv-d/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Shearer LLL Upper Bound p_c(d) ≤ 1/d. -/
noncomputable def lemma_w8_shearer_lll_le_inv_d_spec : Prop :=
  ∀ d : ℕ, 2 ≤ d → (((d - 1) ^ (d - 1) : ℕ) : ℝ) / ((d ^ d : ℕ) : ℝ) ≤ (1 : ℝ) / (d : ℝ)

theorem target_lemma : lemma_w8_shearer_lll_le_inv_d_spec := by
  intro d hd
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hp0 : (0:ℝ) < (d^d : ℕ) := by
    exact_mod_cast (Nat.pow_pos (show 0 < d by omega) : 0 < d^d)
  apply (div_le_div_iff₀ hp0 hd0).2
  have hp : (d-1)^(d-1) * d ≤ d^d := by
    calc
      _ ≤ d^(d-1)*d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
      _ = d^d := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1≤d)]
  simpa only [one_mul] using (show (((d - 1) ^ (d - 1) : ℕ) : ℝ) * (d : ℝ) ≤
    (d^d : ℕ) by exact_mod_cast hp)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
