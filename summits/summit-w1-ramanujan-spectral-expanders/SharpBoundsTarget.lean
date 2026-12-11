/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-w1-ramanujan-spectral-expanders/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Grand Problem Specification: Alon–Boppana, Ramanujan 2√(d-1) & Spectral Gap Expanders Summit -/
noncomputable def target_conjecture : Prop :=
  ∀ d : ℕ, 2 ≤ d → (2 : ℝ) * Real.sqrt ((d : ℝ) - 1) ≤ (d : ℝ)

theorem target_theorem : target_conjecture := by
  intro d hd
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h : 0 ≤ (d : ℝ) - 1 := by linarith
  apply le_of_sq_le_sq _ (by linarith)
  nlinarith only [Real.sq_sqrt h, sq_nonneg ((d : ℝ) - 2)]

#print axioms target_theorem

end SharpBounds
