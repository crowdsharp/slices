module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/b95-sidon-max-le-106/ (exclude .lake/) -/


namespace SharpBounds

/-- Maximum Sidon (B₂) Set in [1, 106] ≥ C (Exact 13) (Maximal Golomb/Sidon set in [1, 106] has size 13). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset ℕ, (∀ a ∈ A, 1 ≤ a ∧ a ≤ 106) ∧
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d) ∧
    C ≤ (A.card : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (12) := by
  unfold target_pred
  -- Positive translates of published Golomb ruler marks. Every sum is checked below.
  let a : Fin 12 → ℕ := ![1, 3, 7, 25, 30, 41, 44, 56, 69, 76, 77, 86]
  let A := (Finset.univ : Finset (Fin 12)).image a
  let lookup : Array (ℕ × ℕ) := #[(0,0), (0,0), (0,0), (0,0), (0,1), (0,0), (1,1), (0,0), (0,2), (0,0), (1,2), (0,0), (0,0), (0,0), (2,2), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,3), (0,0), (1,3), (0,0), (0,0), (0,4), (2,3), (1,4), (0,0), (0,0), (0,0), (2,4), (0,0), (0,0), (0,0), (0,0), (0,5), (0,0), (1,5), (0,6), (0,0), (1,6), (2,5), (0,0), (3,3), (2,6), (0,0), (0,0), (0,0), (3,4), (0,0), (0,7), (0,0), (1,7), (4,4), (0,0), (0,0), (2,7), (0,0), (0,0), (3,5), (0,0), (0,0), (3,6), (0,8), (4,5), (1,8), (0,0), (4,6), (0,0), (2,8), (0,9), (0,10), (1,9), (1,10), (3,7), (5,5), (2,9), (2,10), (5,6), (4,7), (0,11), (6,6), (1,11), (0,0), (0,0), (0,0), (2,11), (3,8), (0,0), (0,0), (5,7), (0,0), (4,8), (6,7), (3,9), (3,10), (0,0), (0,0), (0,0), (4,9), (4,10), (0,0), (0,0), (5,8), (3,11), (7,7), (6,8), (0,0), (0,0), (4,11), (5,9), (5,10), (0,0), (6,9), (6,10), (0,0), (0,0), (0,0), (7,8), (0,0), (5,11), (0,0), (0,0), (6,11), (0,0), (7,9), (7,10), (0,0), (0,0), (0,0), (0,0), (8,8), (0,0), (0,0), (0,0), (7,11), (0,0), (0,0), (8,9), (8,10), (0,0), (0,0), (0,0), (0,0), (0,0), (9,9), (9,10), (10,10), (8,11), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (9,11), (10,11), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (11,11)]
  have hI : Function.Injective a := by decide
  have hbound : ∀ i : Fin 12, 1 ≤ a i ∧ a i ≤ 106 := by decide
  have hloc : ∀ i j : Fin 12, a i ≤ a j → lookup[a i+a j]! = (i.val,j.val) := by decide
  have hC : A.card = 12 := by
    rw [Finset.card_image_of_injective _ hI,Finset.card_univ,Fintype.card_fin]
  refine ⟨A,?_,?_,by rw [hC]; norm_num⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hbound i
  · intro w hw x hx y hy z hz he1 he2 he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hz
    have hleft := hloc i j he1
    rw [he,hloc k l he2] at hleft
    exact ⟨congrArg a (Fin.ext (congrArg Prod.fst hleft.symm)),
      congrArg a (Fin.ext (congrArg Prod.snd hleft.symm))⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
