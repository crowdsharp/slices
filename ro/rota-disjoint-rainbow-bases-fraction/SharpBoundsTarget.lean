import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.RotaDisjointRainbowBasesFractionBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : RotaDisjointRainbowBasesFractionBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ro/rota-disjoint-rainbow-bases-fraction/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Rota Pairwise-Disjoint Rainbow Transversal Bases Fraction (k ≥ 1 + C · (n − 1)) (`rota-disjoint-rainbow-bases-fraction`):
    Linear interpolation constant C in k ≥ 1 + C(n − 1) pairwise-disjoint rainbow bases. -/
def RotaDisjointRainbowBasesFractionBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (B : Fin n → Fin n → Fin n → ℝ),
    1 ≤ n →
    (∀ r : Fin n, Matrix.det (B r) ≠ 0) →
    ∃ (k : ℕ) (cols : Fin k → Fin n → Fin n),
      1 + C * ((n : ℝ) - 1) ≤ (k : ℝ) ∧
      (∀ r : Fin n, Function.Injective (fun c : Fin k => cols c r)) ∧
      (∀ c : Fin k, Matrix.det (fun (r j : Fin n) => B r (cols c r) j) ≠ 0)

private theorem singleRainbow (n : ℕ) (B : Fin n → Fin n → Fin n → ℝ)
    (hB : ∀ r : Fin n, Matrix.det (B r) ≠ 0) :
    ∃ pick : Fin n → Fin n, Matrix.det (fun (r j : Fin n) => B r (pick r) j) ≠ 0 := by
  classical
  by_contra h
  have hz (pick : Fin n → Fin n) : (Matrix.det (fun r j => B r (pick r) j)) = 0 := by
    by_contra hz
    exact h ⟨pick, hz⟩
  let M (r : Fin n) : Matrix (Fin n) (Fin n) ℝ := B r
  let X (r i : Fin n) : Fin n → ℝ := ((M r)⁻¹ r i) • B r i
  have hid : (fun r : Fin n => ∑ i : Fin n, X r i) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    funext r j
    have he := Matrix.nonsing_inv_mul (M r) (isUnit_iff_ne_zero.mpr (hB r))
    have hcoord := congrArg (fun K : Matrix (Fin n) (Fin n) ℝ => K r j) he
    change ((M r)⁻¹ * M r) r j = (1 : Matrix (Fin n) (Fin n) ℝ) r j at hcoord
    rw [Matrix.mul_apply] at hcoord
    simpa only [X, M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcoord
  let f := (Matrix.detRowAlternating : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ).toMultilinearMap
  have hlin := f.map_sum X
  rw [hid] at hlin
  change Matrix.det (1 : Matrix (Fin n) (Fin n) ℝ) = ∑ pick : Fin n → Fin n, f (fun r => X r (pick r)) at hlin
  rw [Matrix.det_one] at hlin
  have hterm (pick : Fin n → Fin n) : f (fun r => X r (pick r)) = 0 := by
    change (f fun r => ((M r)⁻¹ r (pick r)) • B r (pick r)) = 0
    rw [f.map_smul_univ]
    change _ • Matrix.det (fun r j => B r (pick r) j) = 0
    rw [hz pick, smul_zero]
  simp only [hterm, Finset.sum_const_zero, one_ne_zero] at hlin

theorem target_bound : RotaDisjointRainbowBasesFractionBound (0) := by
  intro n B _ hB
  obtain ⟨pick, hpick⟩ := singleRainbow n B hB
  refine ⟨1, fun _ => pick, ?_, ?_, fun _ => hpick⟩
  · simp only [zero_mul, add_zero, Nat.cast_one, le_rfl]
  · intro r a b _
    exact (Fin.eq_zero a).trans (Fin.eq_zero b).symm

end SharpBounds

#print axioms SharpBounds.target_bound
