import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: existence of a constant-weight binary code `C ⊆ (Fin 12 → Bool)`
    with Hamming weight `4`, minimum distance `≥ 4`, and size `≥ M` (`A(12, 4, 4) ≥ M`). -/
def target_pred (M : ℝ) : Prop :=
  ∃ C : Finset (Fin 12 → Bool), M ≤ (C.card : ℝ) ∧
    (∀ u ∈ C, (Finset.univ.filter (fun i : Fin 12 => u i = true)).card = 4) ∧
    (∀ u ∈ C, ∀ v ∈ C, u ≠ v →
      4 ≤ (Finset.univ.filter (fun i : Fin 12 => u i ≠ v i)).card)

end SharpBounds

namespace SharpBounds

private def words : List ℕ := [27, 46, 53, 197, 210, 232, 323, 332, 368, 394, 401, 420, 585, 596, 610, 646, 664, 673, 773, 786, 808, 960, 1094, 1112, 1121, 1155, 1164, 1200, 1289, 1300, 1314, 1546, 1553, 1572, 2122, 2129, 2148, 2185, 2196, 2210, 2310, 2328, 2337, 2563, 2572, 2608, 3077, 3090, 3112, 3392, 3712]

private def bits (a : ℕ) (i : Fin 12) : Bool := a.testBit i.val

private theorem filterCard (p : Fin 12 → Bool) :
    (Finset.univ.filter (fun i => p i = true)).card =
      ((List.finRange 12).filter p).length := by
  rw [← List.toFinset_finRange 12, ← List.toFinset_filter]
  exact List.toFinset_card_of_nodup ((List.nodup_finRange 12).filter p)

private theorem weightCheck :
    words.all (fun a => ((List.finRange 12).filter (bits a)).length == 4) = true := rfl

private theorem distanceCheck :
    words.all (fun a => words.all (fun b => (a == b) ||
      decide (4 ≤ ((List.finRange 12).filter (fun i => bits a i != bits b i)).length))) =
      true := rfl

private theorem wordListNodup : words.Nodup := by decide

private theorem wordDistance {a b : ℕ} (ha : a ∈ words) (hb : b ∈ words) (hne : a ≠ b) :
    4 ≤ (Finset.univ.filter (fun i : Fin 12 => bits a i ≠ bits b i)).card := by
  have ha' := List.all_eq_true.mp distanceCheck a ha
  have hab := List.all_eq_true.mp ha' b hb
  have hc : 4 ≤ ((List.finRange 12).filter (fun i => bits a i != bits b i)).length := by
    simpa [hne] using hab
  have he : Finset.univ.filter (fun i : Fin 12 => bits a i ≠ bits b i) =
      Finset.univ.filter (fun i : Fin 12 => (bits a i != bits b i) = true) := by
    ext i
    simp
  rw [he, filterCard]
  exact hc

theorem target_bound : target_pred (51) := by
  classical
  let C := words.toFinset.image bits
  have hi : Set.InjOn bits (↑words.toFinset : Set ℕ) := by
    intro a ha b hb hab
    by_contra hne
    have hd := wordDistance (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hne
    simp [hab] at hd
  have hcard : C.card = 51 := by
    change (words.toFinset.image bits).card = 51
    rw [Finset.card_image_of_injOn hi, List.toFinset_card_of_nodup wordListNodup]
    rfl
  refine ⟨C, by simp [hcard], ?_, ?_⟩
  · intro u hu
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    rw [filterCard]
    simpa using List.all_eq_true.mp weightCheck a (List.mem_toFinset.mp ha)
  · intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact wordDistance (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) (fun h => huv (congrArg bits h))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
