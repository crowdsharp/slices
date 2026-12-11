/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BulowKlempererN1ToN2UniformGain (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BulowKlempererN1ToN2UniformGain (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bu/bulow-klemperer-n1-to-n2-uniform-gain/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Bulow–Klemperer Uniform[0, 1] Gain of 2-Bidder Vickrey over 1-Bidder Optimal Reserve (1/3 − 1/4 = 1/12) (`bulow-klemperer-n1-to-n2-uniform-gain`):
    Largest constant C ≤ 1/12 such that 1/3 − r(1 − r) ≥ C for every 1-bidder reserve price r ∈ [0, 1]. -/
def BulowKlempererN1ToN2UniformGain (C : ℝ) : Prop :=
  0 < C ∧
  ∀ r : ℝ, 0 ≤ r → r ≤ 1 → C ≤ (1 / 3 : ℝ) - r * (1 - r)

theorem target_bound : BulowKlempererN1ToN2UniformGain (1/12) := by
  refine ⟨by norm_num,?_⟩
  intro r _ _
  nlinarith only [sq_nonneg (r-(1/2:ℝ))]

theorem coefficient_ceiling (C : ℝ) (h : BulowKlempererN1ToN2UniformGain C) : C ≤ 1/12 := by
  have h' := h.2 (1/2) (by norm_num) (by norm_num)
  norm_num at h' ⊢
  exact h'

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
