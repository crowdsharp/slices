module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.Sort
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pa/b112-partition-p-16/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Integer Partition Count p(16) ≥ C (Exact 231) (Exact number of unrestricted integer partitions of n = 16). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Fintype.card (Nat.Partition 16) : ℕ) : ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (231) := by
  unfold target_pred
  let ps : List (List ℕ) :=
    [[16],
      [1, 15],
      [2, 14],
      [3, 13],
      [4, 12],
      [5, 11],
      [6, 10],
      [7, 9],
      [8, 8],
      [1, 1, 14],
      [1, 2, 13],
      [1, 3, 12],
      [1, 4, 11],
      [1, 5, 10],
      [1, 6, 9],
      [1, 7, 8],
      [2, 2, 12],
      [2, 3, 11],
      [2, 4, 10],
      [2, 5, 9],
      [2, 6, 8],
      [2, 7, 7],
      [3, 3, 10],
      [3, 4, 9],
      [3, 5, 8],
      [3, 6, 7],
      [4, 4, 8],
      [4, 5, 7],
      [4, 6, 6],
      [5, 5, 6],
      [1, 1, 1, 13],
      [1, 1, 2, 12],
      [1, 1, 3, 11],
      [1, 1, 4, 10],
      [1, 1, 5, 9],
      [1, 1, 6, 8],
      [1, 1, 7, 7],
      [1, 2, 2, 11],
      [1, 2, 3, 10],
      [1, 2, 4, 9],
      [1, 2, 5, 8],
      [1, 2, 6, 7],
      [1, 3, 3, 9],
      [1, 3, 4, 8],
      [1, 3, 5, 7],
      [1, 3, 6, 6],
      [1, 4, 4, 7],
      [1, 4, 5, 6],
      [1, 5, 5, 5],
      [2, 2, 2, 10],
      [2, 2, 3, 9],
      [2, 2, 4, 8],
      [2, 2, 5, 7],
      [2, 2, 6, 6],
      [2, 3, 3, 8],
      [2, 3, 4, 7],
      [2, 3, 5, 6],
      [2, 4, 4, 6],
      [2, 4, 5, 5],
      [3, 3, 3, 7],
      [3, 3, 4, 6],
      [3, 3, 5, 5],
      [3, 4, 4, 5],
      [4, 4, 4, 4],
      [1, 1, 1, 1, 12],
      [1, 1, 1, 2, 11],
      [1, 1, 1, 3, 10],
      [1, 1, 1, 4, 9],
      [1, 1, 1, 5, 8],
      [1, 1, 1, 6, 7],
      [1, 1, 2, 2, 10],
      [1, 1, 2, 3, 9],
      [1, 1, 2, 4, 8],
      [1, 1, 2, 5, 7],
      [1, 1, 2, 6, 6],
      [1, 1, 3, 3, 8],
      [1, 1, 3, 4, 7],
      [1, 1, 3, 5, 6],
      [1, 1, 4, 4, 6],
      [1, 1, 4, 5, 5],
      [1, 2, 2, 2, 9],
      [1, 2, 2, 3, 8],
      [1, 2, 2, 4, 7],
      [1, 2, 2, 5, 6],
      [1, 2, 3, 3, 7],
      [1, 2, 3, 4, 6],
      [1, 2, 3, 5, 5],
      [1, 2, 4, 4, 5],
      [1, 3, 3, 3, 6],
      [1, 3, 3, 4, 5],
      [1, 3, 4, 4, 4],
      [2, 2, 2, 2, 8],
      [2, 2, 2, 3, 7],
      [2, 2, 2, 4, 6],
      [2, 2, 2, 5, 5],
      [2, 2, 3, 3, 6],
      [2, 2, 3, 4, 5],
      [2, 2, 4, 4, 4],
      [2, 3, 3, 3, 5],
      [2, 3, 3, 4, 4],
      [3, 3, 3, 3, 4],
      [1, 1, 1, 1, 1, 11],
      [1, 1, 1, 1, 2, 10],
      [1, 1, 1, 1, 3, 9],
      [1, 1, 1, 1, 4, 8],
      [1, 1, 1, 1, 5, 7],
      [1, 1, 1, 1, 6, 6],
      [1, 1, 1, 2, 2, 9],
      [1, 1, 1, 2, 3, 8],
      [1, 1, 1, 2, 4, 7],
      [1, 1, 1, 2, 5, 6],
      [1, 1, 1, 3, 3, 7],
      [1, 1, 1, 3, 4, 6],
      [1, 1, 1, 3, 5, 5],
      [1, 1, 1, 4, 4, 5],
      [1, 1, 2, 2, 2, 8],
      [1, 1, 2, 2, 3, 7],
      [1, 1, 2, 2, 4, 6],
      [1, 1, 2, 2, 5, 5],
      [1, 1, 2, 3, 3, 6],
      [1, 1, 2, 3, 4, 5],
      [1, 1, 2, 4, 4, 4],
      [1, 1, 3, 3, 3, 5],
      [1, 1, 3, 3, 4, 4],
      [1, 2, 2, 2, 2, 7],
      [1, 2, 2, 2, 3, 6],
      [1, 2, 2, 2, 4, 5],
      [1, 2, 2, 3, 3, 5],
      [1, 2, 2, 3, 4, 4],
      [1, 2, 3, 3, 3, 4],
      [1, 3, 3, 3, 3, 3],
      [2, 2, 2, 2, 2, 6],
      [2, 2, 2, 2, 3, 5],
      [2, 2, 2, 2, 4, 4],
      [2, 2, 2, 3, 3, 4],
      [2, 2, 3, 3, 3, 3],
      [1, 1, 1, 1, 1, 1, 10],
      [1, 1, 1, 1, 1, 2, 9],
      [1, 1, 1, 1, 1, 3, 8],
      [1, 1, 1, 1, 1, 4, 7],
      [1, 1, 1, 1, 1, 5, 6],
      [1, 1, 1, 1, 2, 2, 8],
      [1, 1, 1, 1, 2, 3, 7],
      [1, 1, 1, 1, 2, 4, 6],
      [1, 1, 1, 1, 2, 5, 5],
      [1, 1, 1, 1, 3, 3, 6],
      [1, 1, 1, 1, 3, 4, 5],
      [1, 1, 1, 1, 4, 4, 4],
      [1, 1, 1, 2, 2, 2, 7],
      [1, 1, 1, 2, 2, 3, 6],
      [1, 1, 1, 2, 2, 4, 5],
      [1, 1, 1, 2, 3, 3, 5],
      [1, 1, 1, 2, 3, 4, 4],
      [1, 1, 1, 3, 3, 3, 4],
      [1, 1, 2, 2, 2, 2, 6],
      [1, 1, 2, 2, 2, 3, 5],
      [1, 1, 2, 2, 2, 4, 4],
      [1, 1, 2, 2, 3, 3, 4],
      [1, 1, 2, 3, 3, 3, 3],
      [1, 2, 2, 2, 2, 2, 5],
      [1, 2, 2, 2, 2, 3, 4],
      [1, 2, 2, 2, 3, 3, 3],
      [2, 2, 2, 2, 2, 2, 4],
      [2, 2, 2, 2, 2, 3, 3],
      [1, 1, 1, 1, 1, 1, 1, 9],
      [1, 1, 1, 1, 1, 1, 2, 8],
      [1, 1, 1, 1, 1, 1, 3, 7],
      [1, 1, 1, 1, 1, 1, 4, 6],
      [1, 1, 1, 1, 1, 1, 5, 5],
      [1, 1, 1, 1, 1, 2, 2, 7],
      [1, 1, 1, 1, 1, 2, 3, 6],
      [1, 1, 1, 1, 1, 2, 4, 5],
      [1, 1, 1, 1, 1, 3, 3, 5],
      [1, 1, 1, 1, 1, 3, 4, 4],
      [1, 1, 1, 1, 2, 2, 2, 6],
      [1, 1, 1, 1, 2, 2, 3, 5],
      [1, 1, 1, 1, 2, 2, 4, 4],
      [1, 1, 1, 1, 2, 3, 3, 4],
      [1, 1, 1, 1, 3, 3, 3, 3],
      [1, 1, 1, 2, 2, 2, 2, 5],
      [1, 1, 1, 2, 2, 2, 3, 4],
      [1, 1, 1, 2, 2, 3, 3, 3],
      [1, 1, 2, 2, 2, 2, 2, 4],
      [1, 1, 2, 2, 2, 2, 3, 3],
      [1, 2, 2, 2, 2, 2, 2, 3],
      [2, 2, 2, 2, 2, 2, 2, 2],
      [1, 1, 1, 1, 1, 1, 1, 1, 8],
      [1, 1, 1, 1, 1, 1, 1, 2, 7],
      [1, 1, 1, 1, 1, 1, 1, 3, 6],
      [1, 1, 1, 1, 1, 1, 1, 4, 5],
      [1, 1, 1, 1, 1, 1, 2, 2, 6],
      [1, 1, 1, 1, 1, 1, 2, 3, 5],
      [1, 1, 1, 1, 1, 1, 2, 4, 4],
      [1, 1, 1, 1, 1, 1, 3, 3, 4],
      [1, 1, 1, 1, 1, 2, 2, 2, 5],
      [1, 1, 1, 1, 1, 2, 2, 3, 4],
      [1, 1, 1, 1, 1, 2, 3, 3, 3],
      [1, 1, 1, 1, 2, 2, 2, 2, 4],
      [1, 1, 1, 1, 2, 2, 2, 3, 3],
      [1, 1, 1, 2, 2, 2, 2, 2, 3],
      [1, 1, 2, 2, 2, 2, 2, 2, 2],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 7],
      [1, 1, 1, 1, 1, 1, 1, 1, 2, 6],
      [1, 1, 1, 1, 1, 1, 1, 1, 3, 5],
      [1, 1, 1, 1, 1, 1, 1, 1, 4, 4],
      [1, 1, 1, 1, 1, 1, 1, 2, 2, 5],
      [1, 1, 1, 1, 1, 1, 1, 2, 3, 4],
      [1, 1, 1, 1, 1, 1, 1, 3, 3, 3],
      [1, 1, 1, 1, 1, 1, 2, 2, 2, 4],
      [1, 1, 1, 1, 1, 1, 2, 2, 3, 3],
      [1, 1, 1, 1, 1, 2, 2, 2, 2, 3],
      [1, 1, 1, 1, 2, 2, 2, 2, 2, 2],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 6],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 5],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 4],
      [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 4],
      [1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 3],
      [1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3],
      [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 4],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3],
      [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2],
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]
  let code (l : List ℕ) := l.foldl (fun acc p => acc * 17 + p) 0
  have hchain : (ps.map code).IsChain (fun a b => a < b) := by decide
  have hn : ps.Nodup := List.Nodup.of_map code ((List.isChain_iff_pairwise.mp hchain).nodup)
  have hs : ps.toFinset.card = 231 := List.toFinset_card_of_nodup hn
  have hdata : ps.all (fun l => decide (l.sum = 16 ∧ l.Pairwise (fun a b => a ≤ b)) &&
      l.all (fun p => decide (0 < p))) = true := by rfl
  have good (l : List ℕ) (h : l ∈ ps.toFinset) :
      (l.sum = 16 ∧ l.Pairwise (fun a b => a ≤ b)) ∧ ∀ p ∈ l, 0 < p := by
    have hp := List.all_eq_true.mp hdata l (List.mem_toFinset.mp h)
    have hc := Bool.and_eq_true_iff.mp hp
    exact ⟨of_decide_eq_true hc.1, fun p hmem => of_decide_eq_true (List.all_eq_true.mp hc.2 p hmem)⟩
  let f (l : ↥ps.toFinset) : Nat.Partition 16 :=
    ⟨(l.val : Multiset ℕ), fun h => (good l.val l.property).2 _ (Multiset.mem_coe.mp h),
      by rw [Multiset.sum_coe, (good l.val l.property).1.1]⟩
  have hfi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have hp := Multiset.coe_eq_coe.mp (congrArg Nat.Partition.parts hab)
    exact hp.eq_of_pairwise' (good a.val a.property).1.2 (good b.val b.property).1.2
  have hc : 231 ≤ Fintype.card (Nat.Partition 16) := calc
    _ = ps.toFinset.card := hs.symm
    _ = Fintype.card (↥ps.toFinset) := (Fintype.card_coe ps.toFinset).symm
    _ ≤ _ := Fintype.card_le_of_injective f hfi
  have hr : (231 : ℝ) ≤ (Fintype.card (Nat.Partition 16) : ℝ) := by exact_mod_cast hc
  exact le_trans (by norm_num) hr

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
