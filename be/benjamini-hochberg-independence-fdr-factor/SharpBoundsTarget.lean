/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BenjaminiHochbergIndependenceFdrBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BenjaminiHochbergIndependenceFdrBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/benjamini-hochberg-independence-fdr-factor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Benjamini–Hochberg Independent-Null Exact FDR Multiplier (FDR ≤ C · (m₀ / m) α, Sharp C = 1) (`benjamini-hochberg-independence-fdr-factor`):
    Smallest universal constant C ≥ 1 bounding ∑_{i ∈ H₀} (1/k_i)·(k_i α / m) by C · (|H₀| / m) · α across all k_i ≥ 1. -/
def BenjaminiHochbergIndependenceFdrBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (m : ℕ), 1 ≤ m →
    ∀ (H0 : Finset (Fin m)) (k : Fin m → ℕ) (α : ℝ),
      0 ≤ α → (∀ i ∈ H0, 1 ≤ k i) →
      (H0.sum (fun i => (1 / (k i : ℝ)) * (((k i : ℝ) / (m : ℝ)) * α))) ≤
        C * ((H0.card : ℝ) / (m : ℝ)) * α

theorem target_bound : BenjaminiHochbergIndependenceFdrBound 1 := by
  refine ⟨by norm_num,?_⟩
  intro m hm H k α hα hk
  have he : ∀ i ∈ H, (1/(k i:ℝ))*(((k i:ℝ)/(m:ℝ))*α) = α/(m:ℝ) := by
    intro i hi
    have hn : (k i:ℝ) ≠ 0 := by
      exact_mod_cast (show k i ≠ 0 by have := hk i hi; omega)
    field_simp [hn]
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]
  apply le_of_eq
  ring

theorem coefficient_floor (C : ℝ) (h : BenjaminiHochbergIndependenceFdrBound C) : 1 ≤ C := by
  have he := h.2 1 (by decide) ({0}:Finset (Fin 1)) (fun _ => 1) 1 (by norm_num) (by simp)
  simpa using he

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
