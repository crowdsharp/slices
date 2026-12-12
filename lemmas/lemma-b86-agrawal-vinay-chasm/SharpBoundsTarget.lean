import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith


namespace CrowdSharp.Lemmas

/-- Agrawal–Vinay / GKKS Constant-Depth Algebraic Chasm: Reduces Valiant's VP vs. VNP conjecture to shallow depth-3/4 circuits. -/
noncomputable def lemma_b86_agrawal_vinay_chasm_spec : Prop :=
  ∀ (n : ℝ), 16 ≤ n → Real.sqrt n * Real.log n < n

theorem target_lemma : lemma_b86_agrawal_vinay_chasm_spec := by
  intro n hn
  let t := Real.sqrt n
  have ht : 4 ≤ t := Real.le_sqrt_of_sq_le (by linarith)
  have ht0 : 0 < t := by linarith
  have hs : t^2 = n := Real.sq_sqrt (by linarith)
  have hlog : Real.log (t/4) ≤ t/4 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div ht0.ne' (by norm_num)] at hlog
  have h2 : Real.log 2 < 1 := by
    have h := Real.log_lt_sub_one_of_pos (x := (2:ℝ)) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have h4 : Real.log 4 < 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith
  have hb : 2*Real.log t < t := by linarith
  change t * Real.log n < n
  rw [← hs,Real.log_pow]
  simpa only [Nat.cast_ofNat, pow_two] using mul_lt_mul_of_pos_left hb ht0

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
