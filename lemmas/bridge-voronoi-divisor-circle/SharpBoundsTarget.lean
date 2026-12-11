/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-voronoi-divisor-circle/ -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Truncated Voronoï balance lemma: for every `x ≥ 1` and truncation parameter `N ≥ 1`, balancing
    an oscillatory main-sum bound `A · x^{1/4} · N^{1/4}` against truncation error `B · x^{1/2} · N^{-1/2}`
    at `N = ⌈x^{1/3}⌉` yields the `x^{1/3}` Voronoï–Sierpiński exponent bound. -/
def bridge_voronoi_balance_spec : Prop :=
  ∀ (x A B : ℝ), 1 ≤ x → 0 ≤ A → 0 ≤ B →
    let N : ℝ := x ^ ((1 : ℝ) / 3)
    A * x ^ ((1 : ℝ) / 4) * N ^ ((1 : ℝ) / 4) + B * x ^ ((1 : ℝ) / 2) * N ^ (-(1 : ℝ) / 2) =
      (A + B) * x ^ ((1 : ℝ) / 3)

theorem target_lemma : bridge_voronoi_balance_spec := by
  intro x A B hx _ _
  dsimp only
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have h₁ : x ^ ((1 : ℝ) / 4) * (x ^ ((1 : ℝ) / 3)) ^ ((1 : ℝ) / 4) =
      x ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_mul hx₀.le, ← Real.rpow_add hx₀]
    congr 1
    norm_num
  have h₂ : x ^ ((1 : ℝ) / 2) * (x ^ ((1 : ℝ) / 3)) ^ (-(1 : ℝ) / 2) =
      x ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_mul hx₀.le, ← Real.rpow_add hx₀]
    congr 1
    norm_num
  rw [mul_assoc, h₁, mul_assoc B, h₂, add_mul]

#print axioms target_lemma

end CrowdSharp.Lemmas
