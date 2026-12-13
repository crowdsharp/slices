import PazMatrixLengthDag.Specs
import Mathlib.Data.Fin.Tuple.Basic

open scoped Classical

namespace PazMatrixLengthDag.OneStepSpanStabilizationAdapter


theorem paz_one_step_stabilize_ok : PazMatrixLengthDag.Specs.OneStepSpanStabilizationAdapterSpec := by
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
    | zero => simp [Submodule.zero_mem]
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

end PazMatrixLengthDag.OneStepSpanStabilizationAdapter
