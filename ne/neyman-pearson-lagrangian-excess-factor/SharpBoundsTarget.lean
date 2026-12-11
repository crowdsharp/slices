import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.NeymanPearsonLagrangianExcessFactor (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : NeymanPearsonLagrangianExcessFactor (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ne/neyman-pearson-lagrangian-excess-factor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Neyman–Pearson Power-vs.-Size Lagrangian Slope ((E₁[φ★] − E₁[φ]) ≥ C · k (E₀[φ★] − E₀[φ]), Sharp C = 1) (`neyman-pearson-lagrangian-excess-factor`):
    Largest universal constant C ≤ 1 such that E₁[φ★] − E₁[φ] ≥ C · k · (E₀[φ★] − E₀[φ]) for every test φ with E₀[φ] ≤ E₀[φ★]. -/
def NeymanPearsonLagrangianExcessFactor (C : ℝ) : Prop :=
  0 < C ∧
  ∀ {Ω : Type} [Fintype Ω] (p0 p1 φStar φ : Ω → ℝ) (k : ℝ),
    0 ≤ k →
    (∀ x : Ω, 0 ≤ φ x ∧ φ x ≤ 1) →
    (∀ x : Ω, 0 ≤ φStar x ∧ φStar x ≤ 1) →
    (∀ x : Ω, k * p0 x < p1 x → φStar x = 1) →
    (∀ x : Ω, p1 x < k * p0 x → φStar x = 0) →
    (∑ x : Ω, φ x * p0 x) ≤ (∑ x : Ω, φStar x * p0 x) →
    C * k * ((∑ x : Ω, φStar x * p0 x) - (∑ x : Ω, φ x * p0 x)) ≤
      (∑ x : Ω, φStar x * p1 x) - (∑ x : Ω, φ x * p1 x)

private theorem threshold_product_nonneg (p0 p1 a b k : ℝ) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (h₁ : k * p0 < p1 → a = 1) (h₀ : p1 < k * p0 → a = 0) :
    0 ≤ (a - b) * (p1 - k * p0) := by
  rcases lt_trichotomy (k * p0) p1 with h | h | h
  · rw [h₁ h]
    exact mul_nonneg (sub_nonneg.mpr hb₁) (sub_nonneg.mpr h.le)
  · rw [h, sub_self, mul_zero]
  · rw [h₀ h]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hb) (sub_nonpos.mpr h.le)

theorem target_bound : NeymanPearsonLagrangianExcessFactor (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro Ω _ p0 p1 a b k _ hb _ h₁ h₀ _
  rw [one_mul, ← sub_nonneg]
  have hsum : 0 ≤ ∑ x : Ω, (a x - b x) * (p1 x - k * p0 x) :=
    Finset.sum_nonneg fun x _ => threshold_product_nonneg _ _ _ _ _ (hb x).1 (hb x).2 (h₁ x) (h₀ x)
  convert hsum using 1
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
