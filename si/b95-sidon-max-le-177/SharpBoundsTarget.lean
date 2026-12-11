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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/b95-sidon-max-le-177/ (exclude .lake/) -/


namespace SharpBounds

/-- Maximum Sidon (B₂) Set in [1, 177] ≥ C (Exact 16) (Maximal Golomb/Sidon set in [1, 177] has size 16). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset ℕ, (∀ a ∈ A, 1 ≤ a ∧ a ≤ 177) ∧
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d) ∧
    C ≤ (A.card : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (15) := by
  unfold target_pred
  -- Positive translates of published Golomb ruler marks. Every sum is checked below.
  let a : Fin 15 → ℕ := ![1, 5, 21, 31, 58, 60, 63, 77, 101, 112, 124, 137, 145, 146, 152]
  let A := (Finset.univ : Finset (Fin 15)).image a
  let lookup : Array (ℕ × ℕ) := #[(0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,1), (0,0), (0,0), (0,0), (1,1), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,2), (0,0), (0,0), (0,0), (1,2), (0,0), (0,0), (0,0), (0,0), (0,0), (0,3), (0,0), (0,0), (0,0), (1,3), (0,0), (0,0), (0,0), (0,0), (0,0), (2,2), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (2,3), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,4), (0,0), (0,5), (3,3), (1,4), (0,6), (1,5), (0,0), (0,0), (1,6), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,7), (2,4), (0,0), (2,5), (1,7), (0,0), (2,6), (0,0), (0,0), (0,0), (0,0), (3,4), (0,0), (3,5), (0,0), (0,0), (3,6), (0,0), (0,0), (0,0), (2,7), (0,0), (0,0), (0,0), (0,8), (0,0), (0,0), (0,0), (1,8), (0,0), (3,7), (0,0), (0,0), (0,0), (0,0), (0,9), (0,0), (0,0), (4,4), (1,9), (4,5), (0,0), (5,5), (4,6), (2,8), (5,6), (0,0), (0,10), (6,6), (0,0), (0,0), (1,10), (0,0), (0,0), (3,8), (2,9), (0,0), (4,7), (0,0), (5,7), (0,11), (0,0), (6,7), (0,0), (1,11), (3,9), (0,0), (2,10), (0,12), (0,13), (0,0), (0,0), (1,12), (1,13), (0,0), (0,14), (7,7), (3,10), (0,0), (1,14), (2,11), (4,8), (0,0), (5,8), (0,0), (0,0), (6,8), (0,0), (2,12), (2,13), (3,11), (0,0), (4,9), (0,0), (5,9), (2,14), (0,0), (6,9), (3,12), (3,13), (7,8), (0,0), (0,0), (0,0), (4,10), (3,14), (5,10), (0,0), (0,0), (6,10), (0,0), (7,9), (0,0), (0,0), (0,0), (0,0), (0,0), (4,11), (0,0), (5,11), (0,0), (0,0), (6,11), (7,10), (8,8), (4,12), (4,13), (5,12), (5,13), (0,0), (6,12), (6,13), (4,14), (0,0), (5,14), (8,9), (7,11), (6,14), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (7,12), (7,13), (9,9), (8,10), (0,0), (0,0), (0,0), (7,14), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (9,10), (0,0), (8,11), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (8,12), (8,13), (10,10), (9,11), (0,0), (0,0), (0,0), (8,14), (0,0), (0,0), (0,0), (9,12), (9,13), (0,0), (0,0), (10,11), (0,0), (0,0), (9,14), (0,0), (0,0), (0,0), (0,0), (10,12), (10,13), (0,0), (0,0), (0,0), (11,11), (0,0), (10,14), (0,0), (0,0), (0,0), (0,0), (0,0), (11,12), (11,13), (0,0), (0,0), (0,0), (0,0), (0,0), (11,14), (12,12), (12,13), (13,13), (0,0), (0,0), (0,0), (0,0), (12,14), (13,14), (0,0), (0,0), (0,0), (0,0), (0,0), (14,14)]
  have hI : Function.Injective a := by decide
  have hbound : ∀ i : Fin 15, 1 ≤ a i ∧ a i ≤ 177 := by decide
  have hloc : ∀ i j : Fin 15, a i ≤ a j → lookup[a i+a j]! = (i.val,j.val) := by decide
  have hC : A.card = 15 := by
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
