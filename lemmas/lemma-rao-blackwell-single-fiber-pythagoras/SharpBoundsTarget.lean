import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_rao_blackwell_single_fiber_pythagoras/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Single-Fiber Pythagorean Variance Decomposition (∑_{y ∈ F} (δ_y − μ)² p_y = (m − μ)² M + ∑_{y ∈ F} (δ_y − m)² p_y) (`lemma-rao-blackwell-single-fiber-pythagoras`): Proves the exact Pythagorean decomposition of squared error around μ into between-fiber variance (m − μ)² M and within-fiber variance ∑ (δ_y − m)² p_y. -/
def lemma_rao_blackwell_single_fiber_pythagoras_spec : Prop :=
  ∀ {Ω : Type} (F : Finset Ω) (p δ : Ω → ℝ) (mu : ℝ),
    F.sum p ≠ 0 →
    let m : ℝ := (F.sum (fun y => δ y * p y)) / (F.sum p)
    F.sum (fun y => (δ y - mu) ^ 2 * p y) =
      (m - mu) ^ 2 * (F.sum p) + F.sum (fun y => (δ y - m) ^ 2 * p y)

private theorem weighted_residual_zero {Ω : Type} (F : Finset Ω) (p δ : Ω → ℝ)
    (h : F.sum p ≠ 0) :
    (∑ y ∈ F, (δ y - ((∑ z ∈ F, δ z * p z) / F.sum p)) * p y) = 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, div_mul_cancel₀ _ h, sub_self]

private theorem weighted_fiber_decomposition {Ω : Type} (F : Finset Ω) (p δ : Ω → ℝ)
    (mu : ℝ) (h : F.sum p ≠ 0) :
    let m := (∑ y ∈ F, δ y * p y) / F.sum p
    (∑ y ∈ F, (δ y - mu) ^ 2 * p y) =
      (m - mu) ^ 2 * (F.sum p) + ∑ y ∈ F, (δ y - m) ^ 2 * p y := by
  intro m
  calc
    _ = ∑ y ∈ F, ((m - mu) ^ 2 * p y + (δ y - m) ^ 2 * p y +
        (2 * (m - mu)) * ((δ y - m) * p y)) := by
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by
      have hz : (∑ y ∈ F, (δ y - m) * p y) = 0 := weighted_residual_zero F p δ h
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero]

theorem target_lemma : lemma_rao_blackwell_single_fiber_pythagoras_spec := by
  intro Ω F p δ mu h m
  exact weighted_fiber_decomposition F p δ mu h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
