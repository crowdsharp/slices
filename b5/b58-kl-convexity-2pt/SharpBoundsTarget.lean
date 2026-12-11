import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kl/b58-kl-convexity-2pt/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Joint Convexity of KL Divergence:
    `D_KL(λ P1 + (1-λ) P2 ‖ λ Q1 + (1-λ) Q2) ≤ C · (λ D_KL(P1 ‖ Q1) + (1-λ) D_KL(P2 ‖ Q2))` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p1 p2 q1 q2 : Fin n → ℝ) (lam : ℝ),
    0 < lam → lam < 1 →
    (∀ i, 0 < p1 i) → (∀ i, 0 < p2 i) → (∀ i, 0 < q1 i) → (∀ i, 0 < q2 i) →
    (∑ i : Fin n, (lam * p1 i + (1 - lam) * p2 i) *
      Real.log ((lam * p1 i + (1 - lam) * p2 i) / (lam * q1 i + (1 - lam) * q2 i))) ≤
      C * (lam * (∑ i : Fin n, p1 i * Real.log (p1 i / q1 i)) +
           (1 - lam) * (∑ i : Fin n, p2 i * Real.log (p2 i / q2 i)))

private theorem log_ratio_lower (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x-y ≤ x*Real.log (x/y) := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [Real.log_div hy.ne' hx.ne'] at h
  have he : x*(y/x-1) = y-x := by field_simp [hx.ne'] <;> ring
  rw [he] at h
  rw [Real.log_div hx.ne' hy.ne']
  linarith only [h]

private theorem log_merge (x y a b : ℝ)
    (hx : 0<x) (hy : 0<y) (ha : 0<a) (hb : 0<b) :
    (x+y)*Real.log ((x+y)/(a+b)) ≤ x*Real.log (x/a)+y*Real.log (y/b) := by
  let t := (x+y)/(a+b)
  have hpos : 0<t := div_pos (add_pos hx hy) (add_pos ha hb)
  have hx' := log_ratio_lower x (a*t) hx (mul_pos ha hpos)
  have hy' := log_ratio_lower y (b*t) hy (mul_pos hb hpos)
  rw [Real.log_div hx.ne' (mul_pos ha hpos).ne',Real.log_mul ha.ne' hpos.ne'] at hx'
  rw [Real.log_div hy.ne' (mul_pos hb hpos).ne',Real.log_mul hb.ne' hpos.ne'] at hy'
  have hnorm : (a+b)*t = x+y := by
    unfold t
    rw [mul_div_cancel₀ _ (add_pos ha hb).ne']
  change (x+y)*Real.log t ≤ _
  rw [Real.log_div hx.ne' ha.ne',Real.log_div hy.ne' hb.ne']
  linarith only [hx',hy',hnorm]

theorem target_bound : target_pred (1) := by
  intro n p1 p2 q1 q2 lam h₀ h₁ hp1 hp2 hq1 hq2
  rw [one_mul,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hm : 0 < 1-lam := by linarith
  have h := log_merge (lam*p1 i) ((1-lam)*p2 i) (lam*q1 i) ((1-lam)*q2 i)
    (mul_pos h₀ (hp1 i)) (mul_pos hm (hp2 i)) (mul_pos h₀ (hq1 i)) (mul_pos hm (hq2 i))
  rw [mul_div_mul_left _ _ h₀.ne',mul_div_mul_left _ _ hm.ne'] at h
  simpa only [mul_assoc] using h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
