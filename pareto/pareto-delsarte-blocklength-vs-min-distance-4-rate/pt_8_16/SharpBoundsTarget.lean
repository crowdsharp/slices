import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-delsarte-blocklength-vs-min-distance-4-rate/ -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Binary Code Length n vs. Distance-4 Maximum Codebook Size A(n, 4) under Delsarte's LP Bound (`pareto-delsarte-blocklength-vs-min-distance-4-rate`):
    2D block length n vs. realized distance-4 binary codebook size |C| Pareto frontier across 5 ≤ n ≤ 8. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  5 ≤ x ∧ 2 ≤ y ∧
  ∃ (n : ℕ) (C : Finset (Fin n → Bool)),
    5 ≤ n ∧ n ≤ 8 ∧
    (∀ u ∈ C, ∀ v ∈ C, u ≠ v → 4 ≤ (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card) ∧
    (n : ℝ) ≤ x ∧ y ≤ (C.card : ℝ)

private def reedMullerWords : Fin 16 → Fin 8 → Bool :=
  ![![false, false, false, false, false, false, false, false],
    ![true, true, true, true, true, true, true, true],
    ![false, true, false, true, false, true, false, true],
    ![true, false, true, false, true, false, true, false],
    ![false, false, true, true, false, false, true, true],
    ![true, true, false, false, true, true, false, false],
    ![false, true, true, false, false, true, true, false],
    ![true, false, false, true, true, false, false, true],
    ![false, false, false, false, true, true, true, true],
    ![true, true, true, true, false, false, false, false],
    ![false, true, false, true, true, false, true, false],
    ![true, false, true, false, false, true, false, true],
    ![false, false, true, true, true, true, false, false],
    ![true, true, false, false, false, false, true, true],
    ![false, true, true, false, true, false, false, true],
    ![true, false, false, true, false, true, true, false]]

private def reedMullerCode := (Finset.univ : Finset (Fin 16)).image reedMullerWords

private theorem codeSize : reedMullerCode.card = 16 := by rfl

set_option maxRecDepth 4096 in
private theorem codeDistance : ∀ i j : Fin 16, reedMullerWords i ≠ reedMullerWords j →
    4 ≤ (Finset.univ.filter (fun k : Fin 8 => reedMullerWords i k ≠ reedMullerWords j k)).card := by decide

theorem target_point : pareto_pred (8) (16) := by
  refine ⟨by norm_num, by norm_num, 8, reedMullerCode, by decide, le_rfl, ?_, le_rfl, ?_⟩
  · intro u hu v hv hn
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    exact codeDistance i j hn
  · rw [codeSize]
    norm_num

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
