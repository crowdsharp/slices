/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.NewmanMod5HitResidueClassesCountBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : NewmanMod5HitResidueClassesCountBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ne/newman-mod5-hit-residue-classes-count/ (exclude .lake/) -/

import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Partition Function Modulo-5 Distinct Hit Residue Classes (#{p(n) mod 5 : n ≤ 30} = C = 5) (`newman-mod5-hit-residue-classes-count`):
    Exact count C = 5 of distinct modulo-5 residue classes attained by p(n) for 0 <= n <= 30. -/
def NewmanMod5HitResidueClassesCountBound (C : ℝ) : Prop :=
  C ≤ (((Finset.range 31).image (fun n => (Fintype.card (Nat.Partition n)) % 5)).card : ℝ)

open Nat.Partition

private def smallParts (n k : ℕ) : Finset (Nat.Partition n) :=
  restricted n (fun i => i ≤ k)

private theorem mem_smallParts {n k : ℕ} {p : Nat.Partition n} :
    p ∈ smallParts n k ↔ ∀ i ∈ p.parts, i ≤ k := by
  simp [smallParts, restricted]

private theorem smallParts_zero (k : ℕ) : (smallParts 0 k).card = 1 := by
  have h : smallParts 0 k = Finset.univ := by
    ext p
    exact iff_of_true (mem_smallParts.2 (fun i hi => by simp at hi)) (Finset.mem_univ p)
  rw [h, Finset.card_univ, Fintype.card_unique]

private theorem smallParts_zeroCap (n : ℕ) : (smallParts (n+1) 0).card = 0 := by
  apply Finset.card_eq_zero.2
  apply Finset.eq_empty_iff_forall_notMem.2
  intro p hp
  have he : p.parts = 0 := Multiset.eq_zero_of_forall_notMem (fun i hi =>
    (Nat.not_lt_zero 0) (lt_of_lt_of_le (p.parts_pos hi) ((mem_smallParts.1 hp) i hi)))
  have hsum := p.parts_sum
  simp [he] at hsum

private theorem step (n k : ℕ) :
    (smallParts n (k+1)).card =
      (smallParts n k).card +
        if k+1 ≤ n then (smallParts (n-(k+1)) (k+1)).card else 0 := by
  let S := smallParts n (k+1)
  have hnone : S.filter (fun p => k+1 ∉ p.parts) = smallParts n k := by
    ext p
    simp only [S, Finset.mem_filter, mem_smallParts]
    constructor
    · rintro ⟨h, ha⟩ i hi
      have hib := h i hi
      have hine : i ≠ k+1 := fun he => ha (he ▸ hi)
      omega
    · intro h
      refine ⟨fun i hi => (h i hi).trans (Nat.le_succ _), ?_⟩
      intro ha
      have := h (k+1) ha
      omega
  have hsome : (S.filter (fun p => k+1 ∈ p.parts)).card =
      if k+1 ≤ n then (smallParts (n-(k+1)) (k+1)).card else 0 := by
    split_ifs with h
    · let e := partitionWithPartEquiv (by omega : 1 ≤ k+1) h
      refine Finset.card_bij'
        (fun p hp => e ⟨p, (Finset.mem_filter.1 hp).2⟩) (fun q _ => (e.symm q).1) ?_ ?_ ?_ ?_
      · intro p hp
        apply mem_smallParts.2
        intro i hi
        change i ∈ (e ⟨p, (Finset.mem_filter.1 hp).2⟩).parts at hi
        rw [partitionWithPartEquiv_apply_parts] at hi
        exact mem_smallParts.1 (Finset.mem_filter.1 hp).1 i (p.parts.erase_subset _ hi)
      · intro q hq
        refine Finset.mem_filter.2 ⟨mem_smallParts.2 ?_, (e.symm q).2⟩
        intro i hi
        change i ∈ (e.symm q).1.parts at hi
        rw [partitionWithPartEquiv_symm_apply_parts] at hi
        rcases Multiset.mem_cons.1 hi with rfl | hi
        · exact le_rfl
        · exact mem_smallParts.1 hq i hi
      · intro p hp
        exact congrArg Subtype.val (e.symm_apply_apply ⟨p, (Finset.mem_filter.1 hp).2⟩)
      · intro q hq
        exact e.apply_symm_apply q
    · apply Finset.card_eq_zero.2
      apply Finset.eq_empty_iff_forall_notMem.2
      intro p hp
      exact h (le_of_mem_parts (Finset.mem_filter.1 hp).2)
  have he := Finset.card_filter_add_card_filter_not (s := S) (fun p => k+1 ∈ p.parts)
  rw [hsome, hnone, Nat.add_comm] at he
  exact he.symm

private def pc : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _+1, 0, _ => 1
  | _+1, _+1, 0 => 0
  | f+1, n+1, k+1 =>
      pc f (n+1) k + if k+1 ≤ n+1 then pc f (n-k) (k+1) else 0

private theorem pc_correct (f n k : ℕ) (h : n+k < f) :
    pc f n k = (smallParts n k).card := by
  induction f generalizing n k with
  | zero => omega
  | succ f ih =>
    cases n with
    | zero => simp only [pc, smallParts_zero]
    | succ n =>
      cases k with
      | zero => simp only [pc, smallParts_zeroCap]
      | succ k =>
        rw [pc, step, ih (n+1) k (by omega)]
        split_ifs with hkn
        · rw [ih (n-k) (k+1) (by omega)]
          rw [Nat.succ_sub_succ_eq_sub]
        · rfl

private theorem partition_count (n : ℕ) :
    Fintype.card (Nat.Partition n) = pc (2*n+1) n n := by
  have he : smallParts n n = Finset.univ := by
    ext p
    exact iff_of_true (mem_smallParts.2 (fun _ hi => le_of_mem_parts hi)) (Finset.mem_univ p)
  rw [pc_correct _ _ _ (by omega), he, Finset.card_univ]

private theorem residue_image :
    (Finset.range 31).image (fun n => Fintype.card (Nat.Partition n) % 5) =
      Finset.range 5 := by
  apply Finset.Subset.antisymm
  · intro r hr
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hr
    exact Finset.mem_range.2 (Nat.mod_lt _ (by decide))
  · intro r hr
    have hr' := Finset.mem_range.1 hr
    have h1 : Fintype.card (Nat.Partition 1) % 5 = 1 := by rw [partition_count]; rfl
    have h2 : Fintype.card (Nat.Partition 2) % 5 = 2 := by rw [partition_count]; rfl
    have h3 : Fintype.card (Nat.Partition 3) % 5 = 3 := by rw [partition_count]; rfl
    have h4 : Fintype.card (Nat.Partition 4) % 5 = 0 := by rw [partition_count]; rfl
    have h30 : Fintype.card (Nat.Partition 30) % 5 = 4 := by rw [partition_count]; rfl
    interval_cases r
    · exact Finset.mem_image.2 ⟨4, by decide, h4⟩
    · exact Finset.mem_image.2 ⟨1, by decide, h1⟩
    · exact Finset.mem_image.2 ⟨2, by decide, h2⟩
    · exact Finset.mem_image.2 ⟨3, by decide, h3⟩
    · exact Finset.mem_image.2 ⟨30, by decide, h30⟩

theorem coefficient_floor {C : ℝ} (h : NewmanMod5HitResidueClassesCountBound C) : C ≤ 5 := by
  unfold NewmanMod5HitResidueClassesCountBound at h
  simpa [residue_image] using h

theorem target_bound : NewmanMod5HitResidueClassesCountBound 5 := by
  unfold NewmanMod5HitResidueClassesCountBound
  simp [residue_image]

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
