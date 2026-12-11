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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/b95-sidon-max-le-72/ (exclude .lake/) -/


namespace SharpBounds

/-- Maximum Sidon (B₂) Set in [1, 72] ≥ C (Exact 11) (Maximal Golomb/Sidon set in [1, 72] has size 11). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset ℕ, (∀ a ∈ A, 1 ≤ a ∧ a ≤ 72) ∧
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d) ∧
    C ≤ (A.card : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (10) := by
  unfold target_pred
  -- Positive translates of published Golomb ruler marks. Every sum is checked below.
  let a : Fin 10 → ℕ := ![1, 2, 7, 11, 24, 27, 35, 42, 54, 56]
  let A := (Finset.univ : Finset (Fin 10)).image a
  let lookup : Array (ℕ × ℕ) := #[(0,0), (0,0), (0,0), (0,1), (1,1), (0,0), (0,0), (0,0), (0,2), (1,2), (0,0), (0,0), (0,3), (1,3), (2,2), (0,0), (0,0), (0,0), (2,3), (0,0), (0,0), (0,0), (3,3), (0,0), (0,0), (0,4), (1,4), (0,0), (0,5), (1,5), (0,0), (2,4), (0,0), (0,0), (2,5), (3,4), (0,6), (1,6), (3,5), (0,0), (0,0), (0,0), (2,6), (0,7), (1,7), (0,0), (3,6), (0,0), (4,4), (2,7), (0,0), (4,5), (0,0), (3,7), (5,5), (0,8), (1,8), (0,9), (1,9), (4,6), (0,0), (2,8), (5,6), (2,9), (0,0), (3,8), (4,7), (3,9), (0,0), (5,7), (6,6), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (6,7), (4,8), (0,0), (4,9), (5,8), (0,0), (5,9), (7,7), (0,0), (0,0), (0,0), (0,0), (6,8), (0,0), (6,9), (0,0), (0,0), (0,0), (0,0), (7,8), (0,0), (7,9), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (8,8), (0,0), (8,9), (0,0), (9,9)]
  have hI : Function.Injective a := by decide
  have hbound : ∀ i : Fin 10, 1 ≤ a i ∧ a i ≤ 72 := by decide
  have hloc : ∀ i j : Fin 10, a i ≤ a j → lookup[a i+a j]! = (i.val,j.val) := by decide
  have hC : A.card = 10 := by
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
