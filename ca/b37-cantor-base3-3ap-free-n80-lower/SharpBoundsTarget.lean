module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b37-cantor-base3-3ap-free-n80-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- 3-AP-Free Subset Size r₃([0, 80]) ≥ C (Cantor Ternary Witness 16 vs. Exact Maximum 24) (`exists A subseteq [0, 80] with no a < b < c satisfying a + c = 2*b, |A| >= C  (Cantor 2^4 = 16, exact max = 24)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset ℕ, A ⊆ Finset.Icc 0 80 ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b ∧ b < c → a + c ≠ 2 * b) ∧ C ≤ (A.card : ℝ)

theorem target_bound : target_pred (22) := by
  unfold target_pred
  let v : Fin 22 → ℕ := ![0, 1, 3, 7, 8, 10, 18, 21, 22, 25, 27, 30, 48, 56, 58, 61, 62, 65, 67, 70, 77, 80]
  let S := Finset.univ.image v
  have hv : Function.Injective v := by decide
  have hc : S.card = 22 := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  have hS : S ⊆ Finset.Icc 0 80 := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    fin_cases i <;> decide
  have check (a : Fin 22) : ∀ b c : Fin 22,
      v a < v b → v b < v c → v a + v c ≠ 2 * v b := by
    fin_cases a <;> decide
  refine ⟨S,hS,?_,by norm_num [hc]⟩
  intro a ha b hb c hC
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hC
  exact fun h => check i j l h.1 h.2

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
