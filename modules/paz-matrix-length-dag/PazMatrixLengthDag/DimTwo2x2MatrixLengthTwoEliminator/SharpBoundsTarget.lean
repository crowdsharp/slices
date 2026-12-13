import PazMatrixLengthDag.Specs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open scoped Classical

namespace PazMatrixLengthDag.DimTwo2x2MatrixLengthTwoEliminator

private theorem stabilize : Specs.OneStepSpanStabilizationAdapterSpec := by
  intro n m L A hnext
  let small := {M : Matrix (Fin n) (Fin n) ℝ | ∃ (k : ℕ) (u : Fin k → Fin m),
    k ≤ L ∧ M = (List.ofFn (fun t : Fin k => A (u t))).prod}
  let W := Submodule.span ℝ small
  have hmul (i : Fin m) (B : Matrix (Fin n) (Fin n) ℝ) (hB : B ∈ W) :
      A i * B ∈ W := by
    change B ∈ Submodule.span ℝ small at hB
    induction hB using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨k, u, hk, rfl⟩ := hB
      let w : Fin (k + 1) → Fin m := Fin.cons i u
      have hword : (List.ofFn (fun t : Fin (k + 1) => A (w t))).prod =
          A i * (List.ofFn (fun t : Fin k => A (u t))).prod := by
        rw [List.ofFn_succ, List.prod_cons]
        simp [w]
      rw [← hword]
      by_cases hlt : k < L
      · exact Submodule.subset_span ⟨k + 1, w, by omega, rfl⟩
      · obtain rfl : k = L := by omega
        exact hnext w
    | zero => simp
    | add X Y _ _ hX hY =>
      rw [Matrix.mul_add]
      exact W.add_mem hX hY
    | smul c X _ hX =>
      rw [Matrix.mul_smul]
      exact W.smul_mem c hX
  have hall (k : ℕ) (w : Fin k → Fin m) :
      (List.ofFn (fun t : Fin k => A (w t))).prod ∈ W := by
    induction k with
    | zero => exact Submodule.subset_span ⟨0, w, Nat.zero_le _, rfl⟩
    | succ k ih =>
      rw [List.ofFn_succ, List.prod_cons]
      exact hmul (w 0) _ (ih (fun j => w j.succ))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro M ⟨k, w, rfl⟩
    exact hall k w
  · apply Submodule.span_mono
    rintro M ⟨k, w, _, rfl⟩
    exact ⟨k, w, rfl⟩

theorem paz_n2_len2_ok : PazMatrixLengthDag.Specs.DimTwo2x2MatrixLengthTwoEliminatorSpec := by
  intro n m A hn hfull
  subst n
  classical
  let W (L : ℕ) := Submodule.span ℝ {M : Matrix (Fin 2) (Fin 2) ℝ |
    ∃ (k : ℕ) (w : Fin k → Fin m), k ≤ L ∧
      M = (List.ofFn (fun t : Fin k => A (w t))).prod}
  have hmono : Monotone W := by
    intro L L' hLL
    apply Submodule.span_mono
    rintro M ⟨k, w, hk, rfl⟩
    exact ⟨k, w, hk.trans hLL, rfl⟩
  have hsteps (L : ℕ) (he : W L = W (L + 1)) : W L = ⊤ := by
    have hstep := stabilize 2 m L A (fun w => by
      change (List.ofFn (fun t : Fin (L + 1) => A (w t))).prod ∈ W L
      rw [he]
      exact Submodule.subset_span ⟨L + 1, w, le_rfl, rfl⟩)
    exact hstep.symm.trans hfull
  have hstrict (L : ℕ) (h : W L ≠ ⊤) : W L < W (L + 1) :=
    lt_of_le_of_ne (hmono (Nat.le_succ _)) (fun he => h (hsteps L he))
  have hdim : Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ) = 4 := by
    norm_num [Module.finrank_matrix]
  let I : Matrix (Fin 2) (Fin 2) ℝ := 1
  let V₀ := Submodule.span ℝ ({I} : Set (Matrix (Fin 2) (Fin 2) ℝ))
  have hI (k : ℕ) : I ∈ W k :=
    Submodule.subset_span ⟨0, Fin.elim0, Nat.zero_le k, by simp [I]⟩
  have hz : W 0 = V₀ := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro B ⟨k, w, hk, rfl⟩
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      have he : (List.ofFn (fun t : Fin 0 => A (w t))).prod = I := by simp [I]
      rw [he]
      exact Submodule.subset_span (by simp)
    · apply Submodule.span_le.mpr
      intro B hB
      rw [Set.mem_singleton_iff.mp hB]
      exact hI 0
  change W 2 = ⊤
  by_contra hbad
  have h₁ : W 1 ≠ ⊤ := fun he => hbad (top_le_iff.mp (he ▸ hmono (by decide : 1 ≤ 2)))
  have h₀ : W 0 ≠ ⊤ := fun he => h₁ (top_le_iff.mp (he ▸ hmono (by decide : 0 ≤ 1)))
  have hd12 := Submodule.finrank_lt_finrank_of_lt (hstrict 1 h₁)
  have hd23 := Submodule.finrank_lt_finrank_of_lt (hstrict 2 hbad)
  change Module.finrank ℝ (W 1) < Module.finrank ℝ (W 2) at hd12
  change Module.finrank ℝ (W 2) < Module.finrank ℝ (W 3) at hd23
  have hd3 := Submodule.finrank_le (W 3)
  rw [hdim] at hd3
  have hW₁ : Module.finrank ℝ (W 1) ≤ 2 := by omega
  have hlt : V₀ < W 1 := hz ▸ hstrict 0 h₀
  obtain ⟨B, hBW, hBV⟩ : ∃ B ∈ W 1, B ∉ V₀ := by
    by_contra! h; exact (not_le_of_gt hlt) h
  let V := Submodule.span ℝ ({I, B} : Set (Matrix (Fin 2) (Fin 2) ℝ))
  have hV : V ≤ W 1 := by
    apply Submodule.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hI 1
    · rw [Set.mem_singleton_iff.mp hx]
      exact hBW
  have hV₀ : V₀ < V := by
    refine lt_of_le_of_ne (Submodule.span_mono (by simp)) ?_
    intro he
    exact hBV (he.symm ▸ Submodule.subset_span (by simp : B ∈ ({I, B} : Set _)))
  have hfin₀ : Module.finrank ℝ V₀ = 1 := finrank_span_singleton (one_ne_zero : I ≠ 0)
  have hfin := Submodule.finrank_lt_finrank_of_lt hV₀
  rw [hfin₀] at hfin
  have hfin' := Submodule.finrank_mono hV
  have hEq : V = W 1 := Submodule.eq_of_le_of_finrank_eq hV (by omega)
  have hImem : I ∈ V := Submodule.subset_span (by simp)
  have hBmem : B ∈ V := Submodule.subset_span (by simp)
  have hCH : B * B = (Matrix.trace B) • B - (Matrix.det B) • I := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.det_fin_two, Matrix.trace_fin_two, I, Fin.sum_univ_two,
        Matrix.smul_apply] <;> ring
  have hBB : B * B ∈ V := by
    rw [hCH]
    exact V.sub_mem (V.smul_mem _ hBmem) (V.smul_mem _ hImem)
  have closed (X Y : Matrix (Fin 2) (Fin 2) ℝ) (hX : X ∈ V) (hY : Y ∈ V) : X * Y ∈ V := by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hX
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hY
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    have hII : I * I ∈ V := by simpa [I] using hImem
    have hIB : I * B ∈ V := by simpa [I] using hBmem
    have hBI : B * I ∈ V := by simpa [I] using hBmem
    exact V.add_mem (V.add_mem (V.smul_mem _ (V.smul_mem _ hII)) (V.smul_mem _ (V.smul_mem _ hIB)))
      (V.add_mem (V.smul_mem _ (V.smul_mem _ hBI)) (V.smul_mem _ (V.smul_mem _ hBB)))
  have hgen (i : Fin m) : A i ∈ W 1 :=
    Submodule.subset_span ⟨1, fun _ => i, le_rfl, by simp [List.ofFn_succ]⟩
  have hword (w : Fin 2 → Fin m) :
      (List.ofFn (fun j : Fin (1 + 1) => A (w j))).prod ∈ W 1 := by
    rw [← hEq]
    have h (i : Fin m) : A i ∈ V := hEq.symm ▸ hgen i
    simpa [List.ofFn_succ] using closed (A (w 0)) (A (w 1)) (h _) (h _)
  have he : W 1 = ⊤ := (stabilize 2 m 1 A hword).symm.trans hfull
  exact h₁ he

end PazMatrixLengthDag.DimTwo2x2MatrixLengthTwoEliminator
