import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.CapSetConstructiveLowerBaseBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : CapSetConstructiveLowerBaseBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/cap-set-constructive-lower-base/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Constructive Cap-Set Tensor-Power Lower Base (∃ d ≥ 1 and Cap Set A ⊆ 𝔽₃^d with |A|^{1/d} ≥ C) (`cap-set-constructive-lower-base`):
    Certified exponential lower base C <= |A|^(1/d) of constructive cap sets in F_3^d. -/
def CapSetConstructiveLowerBaseBound (C : ℝ) : Prop :=
  0 < C ∧
  ∃ (d : ℕ) (A : Finset (Fin d → Fin 3)),
    1 ≤ d ∧
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      (∀ i : Fin d, ((x i).val + (y i).val + (z i).val) % 3 = 0) → x = y ∧ y = z) ∧
    (C ^ d) ≤ (A.card : ℝ)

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

theorem target_bound : CapSetConstructiveLowerBaseBound (845897/400000) := by
  refine ⟨by norm_num, 4, capWitness, by norm_num, capProperty, ?_⟩
  rw [capCard]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
