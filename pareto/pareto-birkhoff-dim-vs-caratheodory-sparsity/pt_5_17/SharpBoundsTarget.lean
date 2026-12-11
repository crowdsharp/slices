/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-birkhoff-dim-vs-caratheodory-sparsity/ -/

import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Doubly Stochastic Matrix Order n vs. Birkhoff–Carathéodory Permutation Sparsity K(n) = (n − 1)² + 1 (`pareto-birkhoff-dim-vs-caratheodory-sparsity`):
    2D doubly stochastic matrix order n vs. guaranteed permutation decomposition support count K. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 2 ≤ y ∧
  ∃ (n K : ℕ), 2 ≤ n ∧ n ≤ 8 ∧ x ≤ (n : ℝ) ∧ (K : ℝ) ≤ y ∧
    ∀ (M : Fin n → Fin n → ℝ),
      (∀ i j : Fin n, 0 ≤ M i j) →
      (∀ i : Fin n, ∑ j : Fin n, M i j = 1) →
      (∀ j : Fin n, ∑ i : Fin n, M i j = 1) →
      ∃ (w : Fin K → ℝ) (σ : Fin K → Equiv.Perm (Fin n)),
        (∀ r : Fin K, 0 ≤ w r) ∧ (∑ r : Fin K, w r = 1) ∧
        (∀ i j : Fin n, M i j = ∑ r : Fin K, w r * (if σ r i = j then 1 else 0))

private def crop : Matrix (Fin 5) (Fin 5) ℝ →ₗ[ℝ] (Fin 4 × Fin 4 → ℝ) where
  toFun M p := M p.1.castSucc p.2.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem sameMargins {M N : Matrix (Fin 5) (Fin 5) ℝ}
    (hR : ∀ i, ∑ j, M i j = ∑ j, N i j)
    (hC : ∀ j, ∑ i, M i j = ∑ i, N i j) (he : crop M = crop N) : M = N := by
  have hEntry (i j : Fin 4) : M i.castSucc j.castSucc = N i.castSucc j.castSucc :=
    congrFun he (i,j)
  have hRight (i : Fin 4) : M i.castSucc (Fin.last 4) = N i.castSucc (Fin.last 4) := by
    have h := hR i.castSucc
    rw [Fin.sum_univ_castSucc (fun j : Fin 5 => M i.castSucc j),
      Fin.sum_univ_castSucc (fun j : Fin 5 => N i.castSucc j)] at h
    simp_rw [hEntry] at h
    linarith
  have hBottom (j : Fin 4) : M (Fin.last 4) j.castSucc = N (Fin.last 4) j.castSucc := by
    have h := hC j.castSucc
    rw [Fin.sum_univ_castSucc (fun i : Fin 5 => M i j.castSucc),
      Fin.sum_univ_castSucc (fun i : Fin 5 => N i j.castSucc)] at h
    simp_rw [hEntry] at h
    linarith
  have hCorner : M (Fin.last 4) (Fin.last 4) = N (Fin.last 4) (Fin.last 4) := by
    have h := hR (Fin.last 4)
    rw [Fin.sum_univ_castSucc (fun j : Fin 5 => M (Fin.last 4) j),
      Fin.sum_univ_castSucc (fun j : Fin 5 => N (Fin.last 4) j)] at h
    simp_rw [hBottom] at h
    linarith
  ext i j
  rcases Fin.eq_castSucc_or_eq_last i with ⟨a,rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨b,rfl⟩ | rfl
    · exact hEntry a b
    · exact hRight a
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨b,rfl⟩ | rfl
    · exact hBottom b
    · exact hCorner

theorem target_point : pareto_pred 5 17 := by
  classical
  refine ⟨by norm_num, by norm_num, 5, 17, by decide, by decide, by norm_num, by norm_num, ?_⟩
  intro M hM hR hC
  let E := Fin 4 × Fin 4 → ℝ
  let Perm := Equiv.Perm (Fin 5)
  let P : Set (Matrix (Fin 5) (Fin 5) ℝ) := Set.range (fun σ : Perm => σ.permMatrix ℝ)
  have hStoch : M ∈ doublyStochastic ℝ (Fin 5) :=
    mem_doublyStochastic_iff_sum.mpr ⟨hM,hR,hC⟩
  have hset : (doublyStochastic ℝ (Fin 5) : Set (Matrix (Fin 5) (Fin 5) ℝ)) = convexHull ℝ P :=
    doublyStochastic_eq_convexHull_permMatrix
  have inHull : (M : Matrix (Fin 5) (Fin 5) ℝ) ∈ convexHull ℝ P := by
    rw [← hset]
    exact hStoch
  have hCrop : crop M ∈ convexHull ℝ (crop '' P) := by
    rw [← crop.image_convexHull]
    exact ⟨M, inHull, rfl⟩
  obtain ⟨ι, hι, z, w, hz, hAff, hw, hsum, he⟩ := eq_pos_convex_span_of_mem_convexHull hCrop
  let _ : Fintype ι := hι
  have hcard : Fintype.card ι ≤ 17 := by
    have hv : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range z)) ≤
        Module.finrank ℝ (Fin 4 × Fin 4 → ℝ) := Submodule.finrank_le _
    have h := hAff.card_le_finrank_succ.trans (Nat.add_le_add_right hv 1)
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] using h
  have hRep (i : ι) : ∃ σ : Perm, crop (σ.permMatrix ℝ) = z i := by
    obtain ⟨X, hX, hX'⟩ := hz ⟨i, rfl⟩
    obtain ⟨σ, rfl⟩ := hX
    exact ⟨σ, hX'⟩
  choose σ hσ using hRep
  let N : Matrix (Fin 5) (Fin 5) ℝ := ∑ i, w i • (σ i).permMatrix ℝ
  have hN : N ∈ doublyStochastic ℝ (Fin 5) := by
    change N ∈ (doublyStochastic ℝ (Fin 5) : Set (Matrix (Fin 5) (Fin 5) ℝ))
    rw [hset]
    exact mem_convexHull_of_exists_fintype w (fun i => (σ i).permMatrix ℝ)
      (fun i => (hw i).le) hsum (fun i => ⟨σ i,rfl⟩) rfl
  have hEqualCrop : crop N = crop M := by
    dsimp only [N]
    rw [map_sum]
    simp_rw [map_smul, hσ]
    exact he
  have hNM : N = M := sameMargins
    (fun i => (sum_row_of_mem_doublyStochastic hN i).trans (hR i).symm)
    (fun j => (sum_col_of_mem_doublyStochastic hN j).trans (hC j).symm) hEqualCrop
  let e : ι ↪ Fin 17 := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
  let W : Fin 17 → ℝ := Function.extend e w (fun _ => 0)
  let S : Fin 17 → Perm := Function.extend e σ (fun _ => Equiv.refl _)
  have wAt (i : ι) : W (e i) = w i := Function.Injective.extend_apply e.injective _ _ _
  have sAt (i : ι) : S (e i) = σ i := Function.Injective.extend_apply e.injective _ _ _
  have wOutside (r : Fin 17) (hr : ¬ ∃ i, e i=r) : W r=0 :=
    Function.extend_apply' _ _ _ hr
  have hPad (g : Perm → ℝ) : (∑ r, W r * g (S r)) = ∑ i, w i * g (σ i) := by
    calc
      _ = ∑ r ∈ Finset.univ.map e, W r * g (S r) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro r _ hr
        rw [wOutside r (fun ⟨i,hi⟩ => hr (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)), zero_mul]
      _ = _ := by
        rw [Finset.sum_map]
        simp_rw [wAt,sAt]
  refine ⟨W,S,?_,?_,?_⟩
  · intro r
    by_cases hr : ∃ i, e i=r
    · obtain ⟨i,rfl⟩ := hr
      rw [wAt]
      exact (hw i).le
    · rw [wOutside r hr]
  · have hW : (∑ r, W r) = ∑ i, w i := by simpa only [mul_one] using hPad (fun _ => 1)
    exact hW.trans hsum
  · intro i j
    rw [hPad (fun σ => if σ i=j then 1 else 0), ← hNM]
    simp [N, Matrix.sum_apply, Matrix.smul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

#print axioms target_point

end CrowdSharp.Pareto
