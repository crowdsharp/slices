import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_rota_basis_n2_and_single_rainbow/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Rota's Basis Conjecture in Dimension 2 & Universal Single Rainbow Basis Theorem (`lemma-rota-basis-n2-and-single-rainbow`): Proves n = 2 via the 2D Plücker determinant identity det[u₁,v₁]det[u₂,v₂] − det[u₁,v₂]det[u₂,v₁] = −det(U)det(V) ≠ 0, plus quotient induction for 1 rainbow basis for all n. -/
def lemma_rota_basis_n2_and_single_rainbow_spec : Prop :=
  (∀ B : Fin 2 → Fin 2 → Fin 2 → ℝ,
    (∀ r : Fin 2, Matrix.det (B r) ≠ 0) →
    ∃ σ : Fin 2 → Equiv.Perm (Fin 2),
      ∀ c : Fin 2, Matrix.det (fun (r j : Fin 2) => B r (σ r c) j) ≠ 0) ∧
  (∀ (n : ℕ) (B : Fin n → Fin n → Fin n → ℝ),
    1 ≤ n →
    (∀ r : Fin n, Matrix.det (B r) ≠ 0) →
    ∃ pick : Fin n → Fin n,
      Matrix.det (fun (r j : Fin n) => B r (pick r) j) ≠ 0)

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

theorem target_lemma : lemma_rota_basis_n2_and_single_rainbow_spec := by
  constructor
  · intro B hB
    let D (i j : Fin 2) := B 0 i 0 * B 1 j 1 - B 0 i 1 * B 1 j 0
    let M (r : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ := B r
    have hd : D 0 0 * D 1 1 - D 0 1 * D 1 0 =
        (Matrix.det (B 0)) * (Matrix.det (B 1)) := by
      change _ = (M 0).det * (M 1).det
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [D, M]
      ring
    have hgood (σ : Fin 2 → Equiv.Perm (Fin 2)) (c : Fin 2) (hc : D (σ 0 c) (σ 1 c) ≠ 0) :
        Matrix.det (fun (r j : Fin 2) => B r (σ r c) j) ≠ 0 := by
      let T : Matrix (Fin 2) (Fin 2) ℝ := fun r j => B r (σ r c) j
      have he : T.det = D (σ 0 c) (σ 1 c) := Matrix.det_fin_two T
      exact fun h => hc (he.symm.trans h)
    by_cases h : D 0 0 * D 1 1 ≠ 0
    · obtain ⟨h₀,h₁⟩ := mul_ne_zero_iff.mp h
      refine ⟨fun _ => Equiv.refl _, ?_⟩
      intro c
      apply hgood
      fin_cases c
      · exact h₀
      · exact h₁
    · have hoff : D 0 1 * D 1 0 ≠ 0 := by
        intro hz
        rw [not_not.mp h, hz, sub_self] at hd
        exact (mul_ne_zero (hB 0) (hB 1)) hd.symm
      obtain ⟨h₀,h₁⟩ := mul_ne_zero_iff.mp hoff
      let σ (r : Fin 2) : Equiv.Perm (Fin 2) := if r = 0 then Equiv.refl _ else Equiv.swap 0 1
      refine ⟨σ, ?_⟩
      intro c
      apply hgood
      fin_cases c
      · simpa [σ] using h₀
      · simpa [σ] using h₁
  · intro n B _ hB
    exact singleRainbow n B hB

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
