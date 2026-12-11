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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cw/b47-cw-10-4-4-lower/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: existence of a constant-weight binary code `C ⊆ (Fin 10 → Bool)`
    with Hamming weight `4`, minimum distance `≥ 4`, and size `≥ M` (`A(10, 4, 4) ≥ M`). -/
def target_pred (M : ℝ) : Prop :=
  ∃ C : Finset (Fin 10 → Bool), M ≤ (C.card : ℝ) ∧
    (∀ u ∈ C, (Finset.univ.filter (fun i : Fin 10 => u i = true)).card = 4) ∧
    (∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      4 ≤ (Finset.univ.filter (fun i : Fin 10 => u i ≠ v i)).card)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (30) := by
  unfold target_pred
  let mask : Fin 30 → ℕ := ![585, 658, 804, 785, 610, 652, 673, 778, 596, 519, 568, 960, 78, 432, 149, 360, 291, 216, 113, 390, 170, 325, 284, 195, 393, 54, 338, 45, 228, 27]
  let code (i : Fin 30) (j : Fin 10) : Bool := (mask i).testBit j.val
  let C := (Finset.univ : Finset (Fin 30)).image code
  have hd : ∀ i j : Fin 30, i ≠ j →
      4 ≤ ((Finset.univ : Finset (Fin 10)).filter (fun k => code i k ≠ code j k)).card := by
    intro i
    fin_cases i <;> decide
  have hi : Function.Injective code := by
    intro i j e
    by_contra h
    have hd' := hd i j h
    simp only [e,ne_eq,not_true_eq_false,Finset.filter_false,Finset.card_empty] at hd'
    omega
  have hw : ∀ i : Fin 30, ((Finset.univ : Finset (Fin 10)).filter (fun j => code i j = true)).card = 4 := by decide
  have hc : C.card = 30 := by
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
