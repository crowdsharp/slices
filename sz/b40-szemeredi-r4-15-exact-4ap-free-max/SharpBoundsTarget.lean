module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sz/b40-szemeredi-r4-15-exact-4ap-free-max/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Szemerédi 4-AP-Free Extremal Function r₄(15) = max{|A| : A ⊆ [1, 15] Has No 4-Term AP} ≥ C (`r_4(15) = max{|A| : A subseteq {1..15}, no 4-term AP in A} >= C  (8 -> sharp 10)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 15 ∧ (∀ a d : ℕ, 1 ≤ d → ¬ (a ∈ A ∧ a + d ∈ A ∧ a + 2 * d ∈ A ∧ a + 3 * d ∈ A)) ∧ C ≤ ((A.card : ℕ) : ℝ)

theorem target_bound : target_pred (10) := by
  unfold target_pred
  let v : Fin 10 → ℕ := ![1, 2, 4, 5, 7, 8, 9, 12, 14, 15]
  let S := Finset.univ.image v
  have hv : Function.Injective v := by decide
  have hc : S.card = 10 := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  have hS : S ⊆ Finset.Icc 1 15 := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    fin_cases i <;> decide
  have check (a : Fin 10) : ∀ b : Fin 10, v a < v b →
      ∀ c : Fin 10, v a + v c = 2 * v b →
      ∀ e : Fin 10, v b + v e ≠ 2 * v c := by
    fin_cases a <;> decide
  refine ⟨S,hS,?_,by norm_num [hc]⟩
  intro a e he h
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h.1
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h.2.1
  obtain ⟨l,_,hl⟩ := Finset.mem_image.mp h.2.2.1
  obtain ⟨t,_,ht⟩ := Finset.mem_image.mp h.2.2.2
  exact check i j (by omega) l (by omega) t (by omega)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
