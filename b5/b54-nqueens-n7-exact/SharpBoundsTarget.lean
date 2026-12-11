/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/nq/b54-nqueens-n7-exact/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for `7`-Queens Solution Count `Q(7) ≥ C`:
    existence of `≥ C` distinct valid placements `f : Fin 7 → Fin 7` with no two queens on the same
    column or diagonal. -/
def target_pred (C : ℝ) : Prop :=
  ∃ S : Finset (Fin 7 → Fin 7),
    C ≤ (S.card : ℝ) ∧
    ∀ f ∈ S, ∀ i j : Fin 7, i ≠ j →
      f i ≠ f j ∧ Int.natAbs ((f i).1 - (f j).1 : ℤ) ≠ Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))

private def boards : List ℕ := [643335, 500409, 460383, 317457, 633543, 778191, 637323, 653199, 623211, 479991, 437907, 463983, 575115, 91905, 757773, 483723, 614847, 575655, 752055, 594723, 228819, 71487, 247887, 208695, 339819, 65769, 731637, 248427, 359559, 385635, 343551, 200331, 170343, 186219, 45351, 189999, 506085, 363159, 323133, 180207]

private def board (code : ℕ) (i : Fin 7) : Fin 7 :=
  ⟨code / 7 ^ i.val % 7, Nat.mod_lt _ (by decide)⟩

private def encode (f : Fin 7 → Fin 7) : ℕ :=
  (List.finRange 7).foldl (fun acc i => acc + (f i).val * 7 ^ i.val) 0

private def valid (code : ℕ) : Bool :=
  (List.finRange 7).all fun i =>
    (List.finRange 7).all fun j =>
      decide (i = j ∨ board code i ≠ board code j ∧
        Int.natAbs ((board code i).val - (board code j).val : ℤ) ≠
          Int.natAbs ((i.val : ℤ) - (j.val : ℤ)))

set_option maxRecDepth 4096 in
private theorem encodes : boards.all (fun b => decide (encode (board b) = b)) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem valid_boards : boards.all valid = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem target_bound : target_pred 40 := by
  let ids := boards.toFinset
  have hCard : ids.card = 40 := by
    change boards.toFinset.card = 40
    decide +kernel
  have hInjective : Set.InjOn board (↑ids : Set ℕ) := by
    intro a ha b hb heq
    have ha' : a ∈ boards := List.mem_toFinset.mp ha
    have hb' : b ∈ boards := List.mem_toFinset.mp hb
    have ea : encode (board a) = a :=
      of_decide_eq_true (List.all_eq_true.mp encodes a ha')
    have eb : encode (board b) = b :=
      of_decide_eq_true (List.all_eq_true.mp encodes b hb')
    rw [← ea, ← eb, heq]
  refine ⟨ids.image board, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hInjective, hCard]
    norm_num
  · intro f hf i j hij
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
    have hValid := List.all_eq_true.mp valid_boards b (List.mem_toFinset.mp hb)
    have hi := List.all_eq_true.mp hValid i (by simp)
    have hj := List.all_eq_true.mp hi j (by simp)
    exact (of_decide_eq_true hj).resolve_left hij

#print axioms target_bound

end SharpBounds
