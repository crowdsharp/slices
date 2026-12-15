import NewmanPartitionDag.Specs
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.IntervalCases

namespace NewmanPartitionDag.SmallPartitionCountsZeroToFiveWitness

private def listsWithSum : ℕ → ℕ → List (List ℕ)
  | 0, n => if n = 0 then [[]] else []
  | f + 1, n =>
    if n = 0 then [[]]
    else (List.range n).flatMap (fun k => (listsWithSum f (n - (k + 1))).map ((k + 1) :: ·))

private theorem mem_listsWithSum {l : List ℕ} {f : ℕ} (h : l.length ≤ f)
    (hpos : ∀ i ∈ l, 0 < i) : l ∈ listsWithSum f l.sum := by
  induction l generalizing f with
  | nil =>
    cases f <;> simp [listsWithSum]
  | cons a l ih =>
    cases f with
    | zero => simp at h
    | succ f =>
      have ha : 0 < a := hpos a (by simp)
      have ht : ∀ i ∈ l, 0 < i := fun i hi => hpos i (List.mem_cons_of_mem _ hi)
      have htlen : l.length ≤ f := by simpa using h
      have hsum : (a :: l).sum = a + l.sum := by simp
      rw [listsWithSum, ite_eq_right (show (a :: l).sum ≠ 0 by omega), List.mem_flatMap]
      refine ⟨a - 1, List.mem_range.mpr (by omega), ?_⟩
      rw [show a - 1 + 1 = a by omega, show (a :: l).sum - a = l.sum by omega]
      exact List.mem_map.mpr ⟨l, ih htlen ht, rfl⟩

private def candidates (n : ℕ) : Finset (List ℕ) :=
  ((listsWithSum 5 n).filter (fun l => l.Pairwise (· ≤ ·))).toFinset

private theorem listed_sound (n : ℕ) (hn : n ≤ 5) (l : List ℕ) (hl : l ∈ candidates n) :
    l.sum = n ∧ ∀ i ∈ l, 0 < i := by
  have h : ∀ b ∈ listsWithSum 5 n, b.sum = n ∧ ∀ i ∈ b, 0 < i := by
    interval_cases n <;> decide
  exact h l (List.mem_filter.mp (List.mem_toFinset.mp hl)).1

private theorem counted (n : ℕ) (hn : n ≤ 5) :
    Fintype.card (Nat.Partition n) = (candidates n).card := by
  let rep (p : Nat.Partition n) : List ℕ := p.parts.sort
  have hrep (p : Nat.Partition n) : ((rep p : List ℕ) : Multiset ℕ) = p.parts :=
    Multiset.sort_eq p.parts (· ≤ ·)
  have hin (p : Nat.Partition n) : rep p ∈ candidates n := by
    have hsum : (rep p).sum = n := by
      rw [← Multiset.sum_coe, hrep, p.parts_sum]
    have hpos (i : ℕ) (hi : i ∈ rep p) : 0 < i := p.parts_pos ((Multiset.mem_sort (· ≤ ·)).mp hi)
    have hlen : (rep p).length ≤ 5 :=
      (List.length_le_sum_of_one_le _ hpos).trans (hsum.symm ▸ hn)
    have hl := mem_listsWithSum hlen hpos
    rw [hsum] at hl
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hl, decide_eq_true (Multiset.pairwise_sort _ (· ≤ ·))⟩)
  let embed (p : Nat.Partition n) : {l // l ∈ candidates n} := ⟨rep p, hin p⟩
  have hbij : Function.Bijective embed := by
    constructor
    · intro p q hpq
      have h : (rep p : Multiset ℕ) = (rep q : Multiset ℕ) :=
        congrArg (fun x : {l // l ∈ candidates n} => (x.val : Multiset ℕ)) hpq
      exact Nat.Partition.ext (by simpa only [hrep] using h)
    · rintro ⟨l, hl⟩
      have hs := listed_sound n hn l hl
      let p : Nat.Partition n := ⟨l, fun {i} hi => hs.2 i hi, by simpa using hs.1⟩
      have hlpair : l.Pairwise (· ≤ ·) := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hl)).2
      refine ⟨p, Subtype.ext ?_⟩
      change rep p = l
      exact (Multiset.coe_eq_coe.mp (hrep p)).eq_of_pairwise'
        (Multiset.pairwise_sort _ (· ≤ ·)) hlpair
  exact (Fintype.card_congr (Equiv.ofBijective embed hbij)).trans (Fintype.card_coe _)

theorem partition_counts_0_to_5_ok : NewmanPartitionDag.Specs.SmallPartitionCountsZeroToFiveWitnessSpec := by
  unfold NewmanPartitionDag.Specs.SmallPartitionCountsZeroToFiveWitnessSpec
  repeat' apply And.intro
  all_goals rw [counted _ (by decide)]
  all_goals decide

end NewmanPartitionDag.SmallPartitionCountsZeroToFiveWitness
