import PazMatrixLengthDag.Specs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

open scoped Classical

namespace PazMatrixLengthDag.QuadraticDimMinusOnePazCeilingEliminator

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

theorem paz_n2_minus1_ceiling_ok : PazMatrixLengthDag.Specs.QuadraticDimMinusOnePazCeilingEliminatorSpec := by
  intro n m A hn hfull
  classical
  let W (L : ℕ) := Submodule.span ℝ {M : Matrix (Fin n) (Fin n) ℝ |
    ∃ (k : ℕ) (w : Fin k → Fin m), k ≤ L ∧
      M = (List.ofFn (fun t : Fin k => A (w t))).prod}
  have hmono : Monotone W := by
    intro L L' hLL
    apply Submodule.span_mono
    rintro M ⟨k, w, hk, rfl⟩
    exact ⟨k, w, hk.trans hLL, rfl⟩
  have hsteps (L : ℕ) (he : W L = W (L + 1)) : W L = ⊤ := by
    have hstep := stabilize n m L A (fun w => by
      change (List.ofFn (fun t : Fin (L + 1) => A (w t))).prod ∈ W L
      rw [he]
      exact Submodule.subset_span ⟨L + 1, w, le_rfl, rfl⟩)
    exact hstep.symm.trans hfull
  have hstrict (L : ℕ) (h : W L ≠ ⊤) : W L < W (L + 1) :=
    lt_of_le_of_ne (hmono (Nat.le_succ _)) (fun he => h (hsteps L he))
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hpos : 0 < Module.finrank ℝ (W 0) := by
    have hmem : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ W 0 :=
      Submodule.subset_span ⟨0, Fin.elim0, le_rfl, by simp⟩
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨1, hmem⟩, fun he => one_ne_zero (congrArg Subtype.val he)⟩
  have grow (L : ℕ) : W L ≠ ⊤ → L + 1 ≤ Module.finrank ℝ (W L) := by
    induction L with
    | zero => exact fun _ => hpos
    | succ L ih =>
      intro h
      have h' : W L ≠ ⊤ := fun he => h (top_le_iff.mp (he ▸ hmono (Nat.le_succ L)))
      exact Nat.succ_le_of_lt ((ih h').trans_lt (Submodule.finrank_lt_finrank_of_lt (hstrict L h')))
  have hdim : Module.finrank ℝ (Matrix (Fin n) (Fin n) ℝ) = n * n := by
    simp [Module.finrank_matrix]
  have hnn : 0 < n * n := Nat.mul_pos (by omega) (by omega)
  change W (n * n - 1) = ⊤
  by_contra hbad
  have hdf := grow (n * n - 1) hbad
  have hub := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hbad)
  rw [finrank_top, hdim] at hub
  omega

end PazMatrixLengthDag.QuadraticDimMinusOnePazCeilingEliminator
