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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b47-code-a-12-6-hadamard-lower/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: existence of a binary code `C ⊆ (Fin 12 → Bool)` of minimum
    Hamming distance `≥ 6` and cardinality `≥ M` (`A(12, 6) ≥ M`). -/
def target_pred (M : ℝ) : Prop :=
  ∃ C : Finset (Fin 12 → Bool), M ≤ (C.card : ℝ) ∧
    ∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      6 ≤ (Finset.univ.filter (fun i : Fin 12 => u i ≠ v i)).card

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (24) := by
  unfold target_pred
  let mask : Fin 24 → ℕ := ![4095, 1141, 2281, 467, 933, 1865, 3729, 3363, 2631, 1167, 2333, 571, 0, 2954, 1814, 3628, 3162, 2230, 366, 732, 1464, 2928, 1762, 3524]
  let code (i : Fin 24) (j : Fin 12) : Bool := (mask i).testBit j.val
  let C := (Finset.univ : Finset (Fin 24)).image code
  have hd : ∀ i j : Fin 24, i ≠ j →
      6 ≤ ((Finset.univ : Finset (Fin 12)).filter (fun k => code i k ≠ code j k)).card := by
    intro i
    fin_cases i <;> decide
  have hi : Function.Injective code := by
    intro i j e
    by_contra h
    have h' := hd i j h
    simp only [e,ne_eq,not_true_eq_false,Finset.filter_false,Finset.card_empty] at h'
    omega
  have hc : C.card = 24 := by
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]
  refine ⟨C,by rw [hc]; norm_num,?_⟩
  intro u hu v hv h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
  exact hd i j (fun he => h (congrArg code he))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
