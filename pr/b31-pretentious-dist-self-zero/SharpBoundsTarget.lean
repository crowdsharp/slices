module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b31-pretentious-dist-self-zero/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Universal upper coefficient `C` (`C = 2` exact) for pretentious distance `∑_{p ≤ x} (1 - Re(f(p) conj(g(p)))) / p ≤ C · ∑_{p ≤ x} 1/p`. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (x : ℕ) (f g : ℕ → ℂ), 2 ≤ x → (∀ p, ‖f p‖ ≤ 1) → (∀ p, ‖g p‖ ≤ 1) →
    (∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, (1 - (f p * starRingEnd ℂ (g p)).re) / (p : ℝ)) ≤
      C * (∑ p ∈ (Finset.Icc 1 x).filter Nat.Prime, (p : ℝ)⁻¹)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (2) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro x f g _ hf hg
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun p hp => ?_)
  have hn : ‖f p * starRingEnd ℂ (g p)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul_of_nonneg_right (hf p) (norm_nonneg _)).trans (by simpa only [one_mul] using hg p)
  have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans hn)).1
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by linarith only [hr]) (by positivity)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
