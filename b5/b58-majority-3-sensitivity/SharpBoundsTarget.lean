import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b58-majority-3-sensitivity/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for 3-Bit Majority Max Sensitivity:
    `∃ x : Fin 3 → Bool` where flipping at least `C` coordinates flips `Maj_3(x)` (exact `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  let maj := fun y : Fin 3 → Bool => 2 ≤ (Finset.univ.filter (fun i : Fin 3 => y i = true)).card
  ∃ x : Fin 3 → Bool, C ≤ ((Finset.univ.filter (fun i : Fin 3 => maj (Function.update x i (!x i)) ≠ maj x)).card : ℝ)

theorem target_bound : target_pred (2) := by
  unfold target_pred
  dsimp
  refine ⟨![true,true,false],?_⟩
  have h : (Finset.univ.filter (fun i : Fin 3 =>
    (2 ≤ (Finset.univ.filter (fun j : Fin 3 => Function.update ![true,true,false] i (!(![true,true,false] i)) j = true)).card)
      ≠ (2 ≤ (Finset.univ.filter (fun j : Fin 3 => ![true,true,false] j = true)).card))).card = 2 := by
    decide +kernel
  rw [h]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
