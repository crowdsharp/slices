import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.SplayPotentialAmortizedCoeffBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : SplayPotentialAmortizedCoeffBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sp/splay-potential-amortized-coeff/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Sleator–Tarjan Splay Rotation Potential Multiplier (2 + r(y) + r'(z) − r(x) − r(y) ≤ C · (r'(x) − r(x)) on Zig-Zag, C = 3) (`splay-potential-amortized-coeff`):
    Exact sharp amortized potential multiplier C = 3 in Sleator and Tarjan's Splay Access Lemma. -/
def SplayPotentialAmortizedCoeffBound (C : ℝ) : Prop :=
  ∀ sx sy sy' sz' sx' : ℝ,
    0 < sx → sx ≤ sy → 0 < sy' → sy' ≤ sx' → 0 < sz' → sx + sz' ≤ sx' →
    let r := fun u : ℝ => Real.log u / Real.log 2
    2 + r sy' + r sz' - r sx - r sy ≤ C * (r sx' - r sx)

private theorem splay_log_bound (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : a+b ≤ s) :
    Real.log a + Real.log b ≤ 2 * Real.log s - 2 * Real.log 2 := by
  have hs0 : 0 < s := by linarith
  have hp : a*b ≤ (s/2)*(s/2) := by
    nlinarith [sq_nonneg (a-b), mul_self_le_mul_self (show 0 ≤ a+b by linarith) hs]
  have hl := Real.log_le_log (mul_pos ha hb) hp
  have hd : s/2 ≠ 0 := ne_of_gt (div_pos hs0 (by norm_num))
  rw [Real.log_mul ha.ne' hb.ne', Real.log_mul hd hd, Real.log_div hs0.ne' (by norm_num)] at hl
  linarith

theorem target_bound : SplayPotentialAmortizedCoeffBound (3) := by
  intro sx sy sy' sz' sx' hx hxy hy' hys hz' hxs
  dsimp only
  have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have h₁ := Real.log_le_log hx hxy
  have h₂ := Real.log_le_log hy' hys
  have h₃ := splay_log_bound sx sz' sx' hx hz' hxs
  have h : 2 * Real.log 2 + Real.log sy' + Real.log sz' - Real.log sx - Real.log sy ≤
      3 * (Real.log sx' - Real.log sx) := by linarith
  have h' := (div_le_div_iff_of_pos_right hlog).mpr h
  convert h' using 1 <;> field_simp

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
