/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pa/b57-partition-p15-exact/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Integer Partition Count `p(15) ≥ C` via Mathlib `Nat.Partition 15`. -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (Fintype.card (Nat.Partition 15) : ℝ)

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

private def rowValid (n : ℕ) (r : List ℕ) : Bool :=
  decide (r.sum = n) && r.all (fun k => decide (0 < k))

private def rowCode (n : ℕ) (r : List ℕ) : ℕ :=
  (r.map (fun k => (n + 1) ^ k)).sum

private def codesIncrease : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => decide (a < b) && codesIncrease (b :: xs)

private theorem codesIncreasing : ∀ xs, codesIncrease xs = true → xs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_cons.mpr ⟨by simp, List.Pairwise.nil⟩
  | a :: b :: xs, h => by
    simp only [codesIncrease, Bool.and_eq_true, decide_eq_true_eq] at h
    have hab : a < b := h.1
    have ht := codesIncreasing (b :: xs) h.2
    apply List.pairwise_cons.mpr
    refine ⟨?_, ht⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hab
    · exact hab.trans ((List.pairwise_cons.mp ht).1 k hk)

private theorem partition_count_lower (n : ℕ) (rs : List (List ℕ))
    (hv : rs.all (rowValid n) = true) (hc : codesIncrease (rs.map (rowCode n)) = true) :
    rs.length ≤ Fintype.card (Nat.Partition n) := by
  let lift (i : Fin rs.length) : Nat.Partition n := by
    have h := List.all_eq_true.mp hv rs[i.val] (List.getElem_mem i.isLt)
    simp only [rowValid, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨(rs[i.val] : Multiset ℕ), ?_, ?_⟩
    · intro k hk
      exact of_decide_eq_true (List.all_eq_true.mp h.2 k (Multiset.mem_coe.mp hk))
    · simpa only [Multiset.sum_coe] using h.1
  have hnd : (rs.map (rowCode n)).Nodup :=
    List.nodup_iff_pairwise_ne.mpr ((codesIncreasing _ hc).imp (fun h => Nat.ne_of_lt h))
  have hinj : Function.Injective lift := by
    intro i j he
    have hsame := congrArg (fun q : Nat.Partition n => (q.parts.map (fun k => (n + 1) ^ k)).sum) he
    have heq : rowCode n rs[i.val] = rowCode n rs[j.val] := by
      simpa only [lift, Multiset.map_coe, Multiset.sum_coe, rowCode] using hsame
    have hi : i.val < (rs.map (rowCode n)).length := by simpa only [List.length_map] using i.isLt
    have hj : j.val < (rs.map (rowCode n)).length := by simpa only [List.length_map] using j.isLt
    apply Fin.ext
    apply hnd.eq_of_getElem_eq hi hj
    simpa only [List.getElem_map] using heq
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective lift hinj

private def rows : List (List ℕ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2, 1, 1, 1, 1, 1],
  [2, 2, 2, 2, 2, 2, 1, 1, 1], [2, 2, 2, 2, 2, 2, 2, 1], [3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], [3, 2, 2, 2, 1, 1, 1, 1, 1, 1],
  [3, 2, 2, 2, 2, 1, 1, 1, 1], [3, 2, 2, 2, 2, 2, 1, 1], [3, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], [3, 3, 2, 1, 1, 1, 1, 1, 1, 1], [3, 3, 2, 2, 1, 1, 1, 1, 1],
  [3, 3, 2, 2, 2, 1, 1, 1], [3, 3, 2, 2, 2, 2, 1], [3, 3, 3, 1, 1, 1, 1, 1, 1], [3, 3, 3, 2, 1, 1, 1, 1], [3, 3, 3, 2, 2, 1, 1], [3, 3, 3, 2, 2, 2],
  [3, 3, 3, 3, 1, 1, 1], [3, 3, 3, 3, 2, 1], [3, 3, 3, 3, 3], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], [4, 2, 2, 1, 1, 1, 1, 1, 1, 1],
  [4, 2, 2, 2, 1, 1, 1, 1, 1], [4, 2, 2, 2, 2, 1, 1, 1], [4, 2, 2, 2, 2, 2, 1], [4, 3, 1, 1, 1, 1, 1, 1, 1, 1], [4, 3, 2, 1, 1, 1, 1, 1, 1], [4, 3, 2, 2, 1, 1, 1, 1],
  [4, 3, 2, 2, 2, 1, 1], [4, 3, 2, 2, 2, 2], [4, 3, 3, 1, 1, 1, 1, 1], [4, 3, 3, 2, 1, 1, 1], [4, 3, 3, 2, 2, 1], [4, 3, 3, 3, 1, 1],
  [4, 3, 3, 3, 2], [4, 4, 1, 1, 1, 1, 1, 1, 1], [4, 4, 2, 1, 1, 1, 1, 1], [4, 4, 2, 2, 1, 1, 1], [4, 4, 2, 2, 2, 1], [4, 4, 3, 1, 1, 1, 1],
  [4, 4, 3, 2, 1, 1], [4, 4, 3, 2, 2], [4, 4, 3, 3, 1], [4, 4, 4, 1, 1, 1], [4, 4, 4, 2, 1], [4, 4, 4, 3],
  [5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [5, 2, 1, 1, 1, 1, 1, 1, 1, 1], [5, 2, 2, 1, 1, 1, 1, 1, 1], [5, 2, 2, 2, 1, 1, 1, 1], [5, 2, 2, 2, 2, 1, 1], [5, 2, 2, 2, 2, 2],
  [5, 3, 1, 1, 1, 1, 1, 1, 1], [5, 3, 2, 1, 1, 1, 1, 1], [5, 3, 2, 2, 1, 1, 1], [5, 3, 2, 2, 2, 1], [5, 3, 3, 1, 1, 1, 1], [5, 3, 3, 2, 1, 1],
  [5, 3, 3, 2, 2], [5, 3, 3, 3, 1], [5, 4, 1, 1, 1, 1, 1, 1], [5, 4, 2, 1, 1, 1, 1], [5, 4, 2, 2, 1, 1], [5, 4, 2, 2, 2],
  [5, 4, 3, 1, 1, 1], [5, 4, 3, 2, 1], [5, 4, 3, 3], [5, 4, 4, 1, 1], [5, 4, 4, 2], [5, 5, 1, 1, 1, 1, 1],
  [5, 5, 2, 1, 1, 1], [5, 5, 2, 2, 1], [5, 5, 3, 1, 1], [5, 5, 3, 2], [5, 5, 4, 1], [5, 5, 5],
  [6, 1, 1, 1, 1, 1, 1, 1, 1, 1], [6, 2, 1, 1, 1, 1, 1, 1, 1], [6, 2, 2, 1, 1, 1, 1, 1], [6, 2, 2, 2, 1, 1, 1], [6, 2, 2, 2, 2, 1], [6, 3, 1, 1, 1, 1, 1, 1],
  [6, 3, 2, 1, 1, 1, 1], [6, 3, 2, 2, 1, 1], [6, 3, 2, 2, 2], [6, 3, 3, 1, 1, 1], [6, 3, 3, 2, 1], [6, 3, 3, 3],
  [6, 4, 1, 1, 1, 1, 1], [6, 4, 2, 1, 1, 1], [6, 4, 2, 2, 1], [6, 4, 3, 1, 1], [6, 4, 3, 2], [6, 4, 4, 1],
  [6, 5, 1, 1, 1, 1], [6, 5, 2, 1, 1], [6, 5, 2, 2], [6, 5, 3, 1], [6, 5, 4], [6, 6, 1, 1, 1],
  [6, 6, 2, 1], [6, 6, 3], [7, 1, 1, 1, 1, 1, 1, 1, 1], [7, 2, 1, 1, 1, 1, 1, 1], [7, 2, 2, 1, 1, 1, 1], [7, 2, 2, 2, 1, 1],
  [7, 2, 2, 2, 2], [7, 3, 1, 1, 1, 1, 1], [7, 3, 2, 1, 1, 1], [7, 3, 2, 2, 1], [7, 3, 3, 1, 1], [7, 3, 3, 2],
  [7, 4, 1, 1, 1, 1], [7, 4, 2, 1, 1], [7, 4, 2, 2], [7, 4, 3, 1], [7, 4, 4], [7, 5, 1, 1, 1],
  [7, 5, 2, 1], [7, 5, 3], [7, 6, 1, 1], [7, 6, 2], [7, 7, 1], [8, 1, 1, 1, 1, 1, 1, 1],
  [8, 2, 1, 1, 1, 1, 1], [8, 2, 2, 1, 1, 1], [8, 2, 2, 2, 1], [8, 3, 1, 1, 1, 1], [8, 3, 2, 1, 1], [8, 3, 2, 2],
  [8, 3, 3, 1], [8, 4, 1, 1, 1], [8, 4, 2, 1], [8, 4, 3], [8, 5, 1, 1], [8, 5, 2],
  [8, 6, 1], [8, 7], [9, 1, 1, 1, 1, 1, 1], [9, 2, 1, 1, 1, 1], [9, 2, 2, 1, 1], [9, 2, 2, 2],
  [9, 3, 1, 1, 1], [9, 3, 2, 1], [9, 3, 3], [9, 4, 1, 1], [9, 4, 2], [9, 5, 1],
  [9, 6], [10, 1, 1, 1, 1, 1], [10, 2, 1, 1, 1], [10, 2, 2, 1], [10, 3, 1, 1], [10, 3, 2],
  [10, 4, 1], [10, 5], [11, 1, 1, 1, 1], [11, 2, 1, 1], [11, 2, 2], [11, 3, 1],
  [11, 4], [12, 1, 1, 1], [12, 2, 1], [12, 3], [13, 1, 1], [13, 2],
  [14, 1], [15]]

theorem target_bound : target_pred 176 := by
  unfold target_pred
  have h : 176 ≤ Fintype.card (Nat.Partition 15) :=
    partition_count_lower 15 rows (by rfl) (by rfl)
  exact_mod_cast h

#print axioms target_bound

end SharpBounds
