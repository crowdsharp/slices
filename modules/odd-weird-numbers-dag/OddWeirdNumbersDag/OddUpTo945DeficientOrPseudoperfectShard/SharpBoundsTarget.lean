import OddWeirdNumbersDag.Specs
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace OddWeirdNumbersDag.OddUpTo945DeficientOrPseudoperfectShard

private def properList (n : ℕ) : List ℕ :=
  (List.range n).filter (fun d => decide (d ∣ n))

private theorem sumProperList (n : ℕ) :
    (∑ d ∈ Nat.properDivisors n, d) = (properList n).sum := by
  have hSet : (properList n).toFinset = Nat.properDivisors n := by
    ext d
    simp [properList, Nat.mem_properDivisors, and_comm]
  have hnodup : (properList n).Nodup := List.nodup_range.filter _
  rw [← hSet]
  change (properList n).toFinset.sum id = (properList n).sum
  rw [List.sum_toFinset id hnodup]
  simp

private def checkAt (n : ℕ) : Bool :=
  if n < 945 then decide ((properList n).sum ≤ n) else true

private def checkChunk (c : ℕ) : Bool :=
  (List.range 16).all (fun i => checkAt (2 * (16 * c + i) + 1))

section
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

private theorem chunk0 : checkChunk 0 = true := rfl
private theorem chunk1 : checkChunk 1 = true := rfl
private theorem chunk2 : checkChunk 2 = true := rfl
private theorem chunk3 : checkChunk 3 = true := rfl
private theorem chunk4 : checkChunk 4 = true := rfl
private theorem chunk5 : checkChunk 5 = true := rfl
private theorem chunk6 : checkChunk 6 = true := rfl
private theorem chunk7 : checkChunk 7 = true := rfl
private theorem chunk8 : checkChunk 8 = true := rfl
private theorem chunk9 : checkChunk 9 = true := rfl
private theorem chunk10 : checkChunk 10 = true := rfl
private theorem chunk11 : checkChunk 11 = true := rfl
private theorem chunk12 : checkChunk 12 = true := rfl
private theorem chunk13 : checkChunk 13 = true := rfl
private theorem chunk14 : checkChunk 14 = true := rfl
private theorem chunk15 : checkChunk 15 = true := rfl
private theorem chunk16 : checkChunk 16 = true := rfl
private theorem chunk17 : checkChunk 17 = true := rfl
private theorem chunk18 : checkChunk 18 = true := rfl
private theorem chunk19 : checkChunk 19 = true := rfl
private theorem chunk20 : checkChunk 20 = true := rfl
private theorem chunk21 : checkChunk 21 = true := rfl
private theorem chunk22 : checkChunk 22 = true := rfl
private theorem chunk23 : checkChunk 23 = true := rfl
private theorem chunk24 : checkChunk 24 = true := rfl
private theorem chunk25 : checkChunk 25 = true := rfl
private theorem chunk26 : checkChunk 26 = true := rfl
private theorem chunk27 : checkChunk 27 = true := rfl
private theorem chunk28 : checkChunk 28 = true := rfl
private theorem chunk29 : checkChunk 29 = true := rfl

end

private theorem checked (c : ℕ) (hc : c < 30) : checkChunk c = true := by
  interval_cases c
  · exact chunk0
  · exact chunk1
  · exact chunk2
  · exact chunk3
  · exact chunk4
  · exact chunk5
  · exact chunk6
  · exact chunk7
  · exact chunk8
  · exact chunk9
  · exact chunk10
  · exact chunk11
  · exact chunk12
  · exact chunk13
  · exact chunk14
  · exact chunk15
  · exact chunk16
  · exact chunk17
  · exact chunk18
  · exact chunk19
  · exact chunk20
  · exact chunk21
  · exact chunk22
  · exact chunk23
  · exact chunk24
  · exact chunk25
  · exact chunk26
  · exact chunk27
  · exact chunk28
  · exact chunk29

private theorem nonAbundant (n : ℕ) (hn : n < 945) (hodd : n % 2 = 1) :
    (∑ d ∈ Nat.properDivisors n, d) ≤ n := by
  let k := n / 2
  let c := k / 16
  let i := k % 16
  have hc : c < 30 := by dsimp [c, k]; omega
  have hi : i < 16 := Nat.mod_lt _ (by decide)
  have h := List.all_eq_true.mp (checked c hc) i (List.mem_range.mpr hi)
  have hidx : 2 * (16 * c + i) + 1 = n := by dsimp [c, i, k]; omega
  rw [hidx] at h
  unfold checkAt at h
  rw [ite_eq_left hn] at h
  rw [sumProperList]
  exact of_decide_eq_true h

theorem odd_le945_not_weird_ok : OddWeirdNumbersDag.Specs.OddUpTo945DeficientOrPseudoperfectShardSpec := by
  intro n hn hodd hw
  by_cases he : n = 945
  · subst n
    let S : Finset ℕ := {1, 5, 7, 9, 15, 21, 35, 45, 63, 105, 135, 189, 315}
    have hS : S ⊆ Nat.properDivisors 945 := by
      intro d hd
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Nat.mem_properDivisors.mpr (by decide)
    exact hw.2 S (Finset.mem_powerset.mpr hS) (by decide)
  · exact (not_lt_of_ge (nonAbundant n (by omega) hodd)) hw.1

end OddWeirdNumbersDag.OddUpTo945DeficientOrPseudoperfectShard
