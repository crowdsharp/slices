module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b48-capset-n4-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for cap set size `r_3(𝔽_3^4) ≥ C`:
    existence of a subset `A ⊆ (Fin 4 → ZMod 3)` of size `≥ C` containing no 3 distinct collinear points (`x + y + z = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset (Fin 4 → ZMod 3), C ≤ (A.card : ℝ) ∧
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ y = z

theorem target_bound : target_pred (20) := by
  unfold target_pred
  let a : Fin 20 → (Fin 4 → ZMod 3) := ![![0, 0, 0, 0], ![0, 1, 1, 0], ![1, 0, 0, 1], ![1, 0, 0, 2], ![1, 0, 1, 1], ![1, 0, 2, 2], ![1, 1, 0, 0], ![1, 1, 0, 1], ![1, 1, 2, 0], ![1, 1, 2, 2], ![1, 2, 2, 0], ![2, 0, 1, 0], ![2, 0, 1, 2], ![2, 0, 2, 0], ![2, 0, 2, 1], ![2, 1, 0, 2], ![2, 1, 1, 1], ![2, 1, 1, 2], ![2, 1, 2, 1], ![2, 2, 2, 0]]
  let A := Finset.univ.image a
  have hInj : Function.Injective a := by decide
  have hc : A.card = 20 := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
  have H : ∀ i j h : Fin 20, a i + a j + a h = 0 → a i = a j ∧ a j = a h := by
    intro i
    fin_cases i <;> decide
  refine ⟨A, by norm_num [hc], ?_⟩
  intro x hx y hy z hz he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hz
  exact H i j h he

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
