module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ro/b31-roth-r3-exact-n20/ (exclude .lake/) -/


namespace SharpBounds

/-- Certified lower bound `C` on `r₃(20)` (`C = 9` exact): a 3-AP-free subset `A ⊆ [1, 20]` with `|A| ≥ C`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 20 ∧ C ≤ (A.card : ℝ) ∧
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → b < c → a + c ≠ 2 * b

theorem target_bound : target_pred (9) := by
  unfold target_pred
  let v : Fin 9 → ℕ := ![1, 2, 6, 7, 9, 14, 15, 18, 20]
  let S := Finset.univ.image v
  have hv : Function.Injective v := by decide
  have hc : S.card = 9 := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  have hS : S ⊆ Finset.Icc 1 20 := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    fin_cases i <;> decide
  have check (a : Fin 9) : ∀ b c : Fin 9,
      v a < v b → v b < v c → v a + v c ≠ 2 * v b := by
    fin_cases a <;> decide
  refine ⟨S,hS,by norm_num [hc],?_⟩
  intro a ha b hb c hC
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hC
  exact check i j l

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
