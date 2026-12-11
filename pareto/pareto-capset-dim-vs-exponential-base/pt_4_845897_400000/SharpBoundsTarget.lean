import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-capset-dim-vs-exponential-base/ -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Cap-Set Witness Dimension d vs. Certified Exponential Base |A|^{1/d} in 𝔽₃^d (`pareto-capset-dim-vs-exponential-base`):
    2D cap-set witness dimension d vs. certified tensor-power base |A|^{1/d} in F_3^d. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 < y ∧
  ∃ (d : ℕ) (A : Finset (Fin d → Fin 3)),
    1 ≤ d ∧ (d : ℝ) ≤ x ∧
    (∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A,
      (∀ i : Fin d, ((u i).val + (v i).val + (w i).val) % 3 = 0) → u = v ∧ v = w) ∧
    (y ^ d) ≤ (A.card : ℝ)

-- Nonzero points on x₀² + x₁² + x₂² - x₃² = 0 in 𝔽₃⁴, encoded in base 3.
private def capCodes : Fin 20 → ℕ :=
  ![13, 14, 16, 17, 22, 23, 25, 26, 28, 29, 30, 33, 36, 45, 55, 56, 57, 60, 63, 72]

private def capVector (j : Fin 20) (i : Fin 4) : Fin 3 :=
  ⟨(capCodes j / 3 ^ i.val) % 3, Nat.mod_lt _ (by decide)⟩

private def capWitness : Finset (Fin 4 → Fin 3) := Finset.univ.image capVector

set_option maxRecDepth 4096 in
private theorem capCard : capWitness.card = 20 := by
  have h : ∀ a b : Fin 20, (∀ i : Fin 4, capVector a i = capVector b i) → a = b := by decide
  have hinj : Function.Injective capVector := fun a b hab => h a b (congrFun hab)
  rw [capWitness, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

set_option maxRecDepth 8192 in
private theorem capCheck :
    ∀ a b c : Fin 20,
      (∀ i : Fin 4, ((capVector a i).val + (capVector b i).val + (capVector c i).val) % 3 = 0) →
      a = b ∧ b = c := by
  decide

private theorem capProperty :
    ∀ u ∈ capWitness, ∀ v ∈ capWitness, ∀ w ∈ capWitness,
      (∀ i : Fin 4, ((u i).val + (v i).val + (w i).val) % 3 = 0) → u = v ∧ v = w := by
  intro u hu v hv w hw h
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hab, hbc⟩ := capCheck a b c h
  exact ⟨congrArg capVector hab, congrArg capVector hbc⟩

theorem target_point : pareto_pred (4) (845897/400000) := by
  refine ⟨by norm_num, by norm_num, 4, capWitness, by norm_num, by norm_num, capProperty, ?_⟩
  rw [capCard]
  norm_num

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
