/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-neyman-pearson-likelihood-ratio-ump`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-neyman-pearson-likelihood-ratio-ump/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Neyman–Pearson Fundamental Likelihood-Ratio Optimality Lemma (`summit-neyman-pearson-likelihood-ratio-ump`):
    Jerzy Neyman & Egon S. Pearson (Phil. Trans. R. Soc. A 1933) proved the bedrock theorem of statistical hypothesis testing: among ALL randomized tests φ : Ω → [0, 1] of significance level E_{P₀}[φ] ≤ α between simple hypotheses P₀ and P₁, any likelihood-ratio threshold test φ★ (φ★ = 1 when p₁ > k p₀, φ★ = 0 when p₁ < k p₀, with E_{P₀}[φ★] = α) maximizes statistical power E_{P₁}[φ]!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-neyman-pearson-likelihood-ratio-ump/`. -/
def target_conjecture : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (p0 p1 φStar φ : Ω → ℝ) (k : ℝ),
    0 ≤ k →
    (∀ x : Ω, 0 ≤ φ x ∧ φ x ≤ 1) →
    (∀ x : Ω, 0 ≤ φStar x ∧ φStar x ≤ 1) →
    (∀ x : Ω, k * p0 x < p1 x → φStar x = 1) →
    (∀ x : Ω, p1 x < k * p0 x → φStar x = 0) →
    (∑ x : Ω, φ x * p0 x) ≤ (∑ x : Ω, φStar x * p0 x) →
    (∑ x : Ω, φ x * p1 x) ≤ (∑ x : Ω, φStar x * p1 x)

theorem target_theorem : target_conjecture := by
  intro Ω _ p0 p1 φStar φ k hk hφ hStar hhigh hlow hsize
  have hpoint (x : Ω) : 0 ≤ (φStar x - φ x) * (p1 x - k * p0 x) := by
    rcases lt_trichotomy (k * p0 x) (p1 x) with h | h | h
    · rw [hhigh x h]
      exact mul_nonneg (sub_nonneg.mpr (hφ x).2) (sub_nonneg.mpr h.le)
    · rw [← h, sub_self, mul_zero]
    · rw [hlow x h]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(hφ x).1]) (sub_nonpos.mpr h.le)
  have hsum : 0 ≤ ∑ x : Ω, (φStar x - φ x) * (p1 x - k * p0 x) :=
    Finset.sum_nonneg fun x _ => hpoint x
  have hrewrite : (∑ x : Ω, (φStar x - φ x) * (p1 x - k * p0 x)) =
      ((∑ x : Ω, φStar x * p1 x) - (∑ x : Ω, φ x * p1 x)) -
      k * ((∑ x : Ω, φStar x * p0 x) - (∑ x : Ω, φ x * p0 x)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hrewrite] at hsum
  have hnon := mul_nonneg hk (sub_nonneg.mpr hsize)
  linarith

#print axioms target_theorem

end SharpBounds
