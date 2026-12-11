import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.PentagonTensorSquareChromaticFloor (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : PentagonTensorSquareChromaticFloor (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pe/pentagon-tensor-square-chromatic-exact/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Exact Chromatic Number of the Pentagon Tensor Square C₅ × C₅ (χ(C₅ × C₅) = 3) (`pentagon-tensor-square-chromatic-exact`):
    Exact lower bound C = 3 on the number of colors needed to properly color C₅ × C₅. -/
def PentagonTensorSquareChromaticFloor (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (k : ℕ) (c : Fin 5 × Fin 5 → Fin k),
    (∀ p q : Fin 5 × Fin 5,
      (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) → c p ≠ c q) →
    C ≤ (k : ℝ)

theorem target_bound : PentagonTensorSquareChromaticFloor (3) := by
  refine ⟨by norm_num, ?_⟩
  intro k c hc
  by_contra! hk
  have hkn : k < 3 := by exact_mod_cast hk
  let w (i : Fin 5) : ℕ := (c (i, i)).val
  have hne (i : Fin 5) : w i ≠ w (i + 1) := fun h =>
    hc (i, i) (i + 1, i + 1) ⟨Or.inl rfl, Or.inl rfl⟩ (Fin.ext h)
  have edge (i : Fin 5) : w i + w (i + 1) = 1 := by
    have h₁ := (c (i, i)).isLt
    have h₂ := (c (i + 1, i + 1)).isLt
    change w i < k at h₁
    change w (i + 1) < k at h₂
    have hd := hne i
    omega
  have e₀ := edge 0
  have e₁ := edge 1
  have e₂ := edge 2
  have e₃ := edge 3
  have e₄ := edge 4
  change w 0 + w 1 = 1 at e₀
  change w 1 + w 2 = 1 at e₁
  change w 2 + w 3 = 1 at e₂
  change w 3 + w 4 = 1 at e₃
  change w 4 + w 0 = 1 at e₄
  omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
