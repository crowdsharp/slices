module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b44-behrend-4d-sphere-shell-r9-3ap-free-12/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Behrend 4D Ternary Sphere-Shell 3-AP-Free Set #{x ∈ {0, 1, 2}⁴ : x₁² + x₂² + x₃² + x₄² = 9} ≥ C (Exact 12) (`|{x in {0, 1, 2}^4 : x_1^2 + x_2^2 + x_3^2 + x_4^2 = 9}| >= C  (8 -> sharp 12, 0 3-APs in [0, 305])`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset ℕ, A ⊆ Finset.Icc 0 305 ∧ (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = 2 * y → x = y ∧ y = z) ∧ C ≤ ((A.card : ℕ) : ℝ) ∧ C ≤ ((((Finset.Icc 0 2 ×ˢ (Finset.Icc 0 2 ×ˢ (Finset.Icc 0 2 ×ˢ Finset.Icc 0 2))).filter (fun x => x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 = 9)).card : ℕ) : ℝ)

theorem target_bound : target_pred (12) := by
  unfold target_pred
  let v : Fin 12 → ℕ := ![37, 57, 61, 137, 177, 185, 257, 261, 277, 285, 301, 305]
  let S := Finset.univ.image v
  have hinj : Function.Injective v := by decide
  have hsize : S.card = 12 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have check (i : Fin 12) : ∀ j k : Fin 12, v i + v k = 2 * v j → v i = v j ∧ v j = v k := by
    fin_cases i <;> decide
  refine ⟨S, ?_, ?_, by norm_num [hsize], ?_⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    fin_cases i <;> decide
  · intro x hx y hy z hz h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hz
    exact check i j k h
  · have h : ((Finset.Icc 0 2 ×ˢ (Finset.Icc 0 2 ×ˢ (Finset.Icc 0 2 ×ˢ Finset.Icc 0 2))).filter
        (fun (x : ℕ × ℕ × ℕ × ℕ) => x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 = 9)).card = 12 := by decide
    norm_num [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
