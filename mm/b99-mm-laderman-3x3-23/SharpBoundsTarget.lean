import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mm/b99-mm-laderman-3x3-23/ (exclude .lake/) -/


namespace SharpBounds

/-- Laderman 3×3 Matrix Multiplication Exponent log₃(23) ≤ C (≈ 2.8540) (Explicit matrix-multiplication tensor rank bound log_3(23)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  Real.log (23 : ℝ) / Real.log (3 : ℝ) ≤ C

theorem target_bound : target_pred (528/185) := by
  unfold target_pred
  have hnat : (23 : ℕ) ^ 185 ≤ 3 ^ 528 := by
    set_option maxRecDepth 4096 in
      set_option exponentiation.threshold 1024 in decide +kernel
  have hpow : (23 : ℝ) ^ (185 : ℕ) ≤ (3 : ℝ) ^ (528 : ℕ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).2 hnat
  have hlog := Real.log_le_log (pow_pos (show 0 < (23 : ℝ) by norm_num) _) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  apply (div_le_iff₀ (Real.log_pos (by norm_num))).2
  linarith only [hlog]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
