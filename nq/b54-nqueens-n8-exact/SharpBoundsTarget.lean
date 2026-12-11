/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/nq/b54-nqueens-n8-exact/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for `8`-Queens Solution Count `Q(8) ≥ C`:
    existence of `≥ C` distinct valid placements `f : Fin 8 → Fin 8` with no two queens on the same
    column or diagonal. -/
def target_pred (C : ℝ) : Prop :=
  ∃ S : Finset (Fin 8 → Fin 8),
    C ≤ (S.card : ℝ) ∧
    ∀ f ∈ S, ∀ i j : Fin 8, i ≠ j →
      f i ≠ f j ∧ Int.natAbs ((f i).1 - (f j).1 : ℤ) ≠ Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))

private def boards : List ℕ := [6761440, 8775144, 5307120, 5611312, 9973593, 7840161, 5736353, 9157673, 10061289, 6453937, 5607217, 8003961, 11336066, 11472482, 1695330, 12366242, 10946530, 7895146, 10325098, 8146026, 3829994, 1733354, 3355114, 6767082, 9974762, 11292274, 8511090, 8817914, 11214595, 3759875, 13131531, 8639883, 1299851, 5736843, 11037131, 13700043, 13342763, 8938475, 3343851, 5557811, 10624691, 15225651, 4097331, 10015803, 5564475, 10945851, 5831364, 11212740, 6761412, 12679884, 1551564, 6152524, 11219404, 13433364, 7838740, 3434452, 3077172, 5740084, 11040372, 15477364, 8137332, 3645684, 13017340, 5562620, 7959301, 8266125, 5484941, 6802453, 10010133, 13422101, 15043861, 12947221, 8631189, 6452117, 8882069, 5830685, 4410973, 15081885, 5304733, 5441149, 8773254, 11169998, 10323278, 6715926, 7619542, 11040862, 8937054, 6803622, 11165903, 11470095, 8002071, 10015775]

private def board (code : ℕ) (i : Fin 8) : Fin 8 :=
  ⟨code / 8 ^ i.val % 8, Nat.mod_lt _ (by decide)⟩

private def encode (f : Fin 8 → Fin 8) : ℕ :=
  (List.finRange 8).foldl (fun acc i => acc + (f i).val * 8 ^ i.val) 0

private def valid (code : ℕ) : Bool :=
  (List.finRange 8).all fun i =>
    (List.finRange 8).all fun j =>
      decide (i = j ∨ board code i ≠ board code j ∧
        Int.natAbs ((board code i).val - (board code j).val : ℤ) ≠
          Int.natAbs ((i.val : ℤ) - (j.val : ℤ)))

set_option maxRecDepth 4096 in
private theorem encodes : boards.all (fun b => decide (encode (board b) = b)) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem valid_boards : boards.all valid = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem target_bound : target_pred 92 := by
  let ids := boards.toFinset
  have hCard : ids.card = 92 := by
    change boards.toFinset.card = 92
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
