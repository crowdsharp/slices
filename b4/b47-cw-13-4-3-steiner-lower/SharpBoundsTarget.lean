module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (M : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cw/b47-cw-13-4-3-steiner-lower/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: existence of a constant-weight binary code `C ⊆ (Fin 13 → Bool)`
    with Hamming weight `3`, minimum distance `≥ 4`, and size `≥ M` (`A(13, 4, 3) ≥ M`). -/
def target_pred (M : ℝ) : Prop :=
  ∃ C : Finset (Fin 13 → Bool), M ≤ (C.card : ℝ) ∧
    (∀ u ∈ C, (Finset.univ.filter (fun i : Fin 13 => u i = true)).card = 3) ∧
    (∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      4 ≤ (Finset.univ.filter (fun i : Fin 13 => u i ≠ v i)).card)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (26) := by
  unfold target_pred
  let mask : Fin 26 → ℕ := ![19, 38, 76, 152, 304, 608, 1216, 2432, 4864, 1537, 3074, 6148, 4105, 133, 266, 532, 1064, 2128, 4256, 321, 642, 1284, 2568, 5136, 2081, 4162]
  let code (i : Fin 26) (j : Fin 13) : Bool := (mask i).testBit j.val
  let C := (Finset.univ : Finset (Fin 26)).image code
  have hd : ∀ i j : Fin 26, i ≠ j →
      4 ≤ ((Finset.univ : Finset (Fin 13)).filter (fun k => code i k ≠ code j k)).card := by
    intro i
    fin_cases i <;> decide
  have hi : Function.Injective code := by
    intro i j e
    by_contra h
    have hd' := hd i j h
    simp only [e,ne_eq,not_true_eq_false,Finset.filter_false,Finset.card_empty] at hd'
    omega
  have hw : ∀ i : Fin 26, ((Finset.univ : Finset (Fin 13)).filter (fun j => code i j = true)).card = 3 := by decide
  have hc : C.card = 26 := by
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
  refine ⟨C,by rw [hc]; norm_num,?_⟩
  constructor
  · intro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact hw i
  · intro u hu v hv h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact hd i j (fun he => h (congrArg code he))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
