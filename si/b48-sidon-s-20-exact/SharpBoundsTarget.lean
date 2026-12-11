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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/b48-sidon-s-20-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Sidon (`B_2`) set size `F_2(20) ≥ C`:
    existence of `A ⊆ Fin 20` of cardinality `≥ C` whose pairwise sums `a + b` (`a ≤ b`) are all distinct. -/
def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset (Fin 20), C ≤ (A.card : ℝ) ∧
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a.1 ≤ b.1 → c.1 ≤ d.1 → a.1 + b.1 = c.1 + d.1 → a = c ∧ b = d

theorem target_bound : target_pred (6) := by
  unfold target_pred
  let a : Fin 6 → Fin 20 := ![0, 1, 4, 10, 12, 17]
  let A := Finset.univ.image a
  have hInj : Function.Injective a := by decide
  have hc : A.card = 6 := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
  have H : ∀ i j h q : Fin 6, (a i).val ≤ (a j).val → (a h).val ≤ (a q).val →
      (a i).val + (a j).val = (a h).val + (a q).val → a i = a h ∧ a j = a q := by
    intro i
    fin_cases i <;> decide
  refine ⟨A, by norm_num [hc], ?_⟩
  intro w hw x hx y hy z hz h1 h2 he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hz
  exact H i j h q h1 h2 he

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
