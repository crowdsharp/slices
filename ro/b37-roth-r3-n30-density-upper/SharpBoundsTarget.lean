/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ro/b37-roth-r3-n30-density-upper/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

/- @donor: finite-progression-avoidance-search | Certifies finite progression-free cardinality caps by augmenting prefixes and pruning cardinality shortfalls. -/
section CrowdSharpDonor
namespace FiniteProgressionSearch

private def selectedPrefix (A : Finset ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if n+1 ∈ A then (n+1) :: selectedPrefix A n else selectedPrefix A n

private theorem mem_selected {A : Finset ℕ} {x : ℕ} (n : ℕ) :
    x ∈ selectedPrefix A n ↔ x ∈ A ∧ 1 ≤ x ∧ x ≤ n := by
  induction n with
  | zero => simp [selectedPrefix]; omega
  | succ n ih =>
    by_cases h : n+1 ∈ A
    · simp only [selectedPrefix, if_pos h, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hx, hl, hu⟩)
        · exact ⟨h, by omega, le_rfl⟩
        · exact ⟨hx, hl, by omega⟩
      · rintro ⟨hx, hl, hu⟩
        by_cases he : x = n+1
        · exact Or.inl he
        · exact Or.inr ⟨hx, hl, by omega⟩
    · simp only [selectedPrefix, if_neg h, ih]
      constructor
      · rintro ⟨hx, hl, hu⟩
        exact ⟨hx, hl, by omega⟩
      · rintro ⟨hx, hl, hu⟩
        have he : x ≠ n+1 := fun he => h (he ▸ hx)
        exact ⟨hx, hl, by omega⟩

private theorem selectedNodup (A : Finset ℕ) (n : ℕ) : (selectedPrefix A n).Nodup := by
  induction n with
  | zero => simp [selectedPrefix]
  | succ n ih =>
    by_cases h : n+1 ∈ A
    · simp only [selectedPrefix, if_pos h]
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hm
      have he := (mem_selected n).mp hm
      omega
    · simpa only [selectedPrefix, if_neg h] using ih

private theorem selectedCard {A : Finset ℕ} {n : ℕ} (h : A ⊆ Finset.Icc 1 n) :
    (selectedPrefix A n).length = A.card := by
  have he : (selectedPrefix A n).toFinset = A := by
    ext x
    rw [List.mem_toFinset, mem_selected]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, Finset.mem_Icc.mp (h hx)⟩⟩
  simpa only [he] using (List.toFinset_card_of_nodup (selectedNodup A n)).symm

private def safeToAdd (step last : ℕ) (xs : List ℕ) : Bool :=
  (List.range ((last-1)/step)).all fun j =>
    !((List.range step).all fun i => xs.contains (last - (i+1)*(j+1)))

private def extend (step limit target last : ℕ) (xs : List ℕ) : List (List ℕ) :=
  (if target ≤ xs.length + (limit-last) then [xs] else []) ++
  (if target ≤ xs.length + 1 + (limit-last) ∧ safeToAdd step last xs = true then [last :: xs] else [])

def enumerate (step limit target : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => (enumerate step limit target k).flatMap (extend step limit target (k+1))

private theorem selectedEnumerated {A : Finset ℕ} {step limit target : ℕ}
    (hs : 0 < step)
    (havoid : ∀ last d : ℕ, 1 ≤ d → 1 + step*d ≤ last → last ∈ A →
      ∃ i < step, last - (i+1)*d ∉ A)
    (k : ℕ) (hk : k ≤ limit)
    (hsize : target ≤ (selectedPrefix A k).length + (limit-k)) :
    selectedPrefix A k ∈ enumerate step limit target k := by
  induction k with
  | zero => simp [selectedPrefix, enumerate]
  | succ k ih =>
    rw [enumerate]
    by_cases h : k+1 ∈ A
    · have hsize' : target ≤ (selectedPrefix A k).length + 1 + (limit-(k+1)) := by
        simpa only [selectedPrefix, if_pos h, List.length_cons, Nat.succ_eq_add_one] using hsize
      have hsizePrev : target ≤ (selectedPrefix A k).length + (limit-k) := by omega
      refine List.mem_flatMap.mpr ⟨selectedPrefix A k, ih (by omega) hsizePrev, ?_⟩
      have hsafe : safeToAdd step (k+1) (selectedPrefix A k) = true := by
        apply List.all_eq_true.mpr
        intro j hj
        have hj' : j+1 ≤ k/step := by
          have hh := List.mem_range.mp hj
          rw [show k+1-1 = k by omega] at hh
          omega
        have hmul := (Nat.le_div_iff_mul_le hs).mp hj'
        obtain ⟨i, hi, hiA⟩ := havoid (k+1) (j+1) (by omega)
          (by rw [Nat.mul_comm] at hmul; omega) h
        simp
        exact ⟨i, hi, fun hm => hiA ((mem_selected k).mp hm).1⟩
      simp [selectedPrefix, h, extend, hsize', hsafe]
    · have hsize' : target ≤ (selectedPrefix A k).length + (limit-(k+1)) := by
        simpa only [selectedPrefix, if_neg h] using hsize
      refine List.mem_flatMap.mpr ⟨selectedPrefix A k, ih (by omega) (by omega), ?_⟩
      simp [selectedPrefix, h, extend, hsize']

theorem cap {A : Finset ℕ} {step limit target : ℕ}
    (hs : 0 < step) (hA : A ⊆ Finset.Icc 1 limit)
    (havoid : ∀ last d : ℕ, 1 ≤ d → 1 + step*d ≤ last → last ∈ A →
      ∃ i < step, last - (i+1)*d ∉ A)
    (hempty : enumerate step limit target limit = []) : A.card < target := by
  by_contra! hcard
  have hm := selectedEnumerated hs havoid limit le_rfl (by simpa [selectedCard hA] using hcard)
  simpa only [hempty, List.not_mem_nil] using hm

example : enumerate 2 3 3 3 = [] := by decide


def canComplete (step target : ℕ) : ℕ → List ℕ → ℕ → Bool
  | _, xs, 0 => decide (target ≤ xs.length)
  | k, xs, fuel+1 =>
    if target ≤ xs.length + (fuel+1) then
      canComplete step target (k+1) xs fuel ||
        (safeToAdd step (k+1) xs && canComplete step target (k+1) ((k+1)::xs) fuel)
    else false

private theorem length_step (A : Finset ℕ) (k : ℕ) :
    (selectedPrefix A (k+1)).length ≤ (selectedPrefix A k).length+1 := by
  by_cases h : k+1 ∈ A <;> simp [selectedPrefix,h]

private theorem selectedLength_growth (A : Finset ℕ) (k fuel : ℕ) :
    (selectedPrefix A (k+fuel)).length ≤ (selectedPrefix A k).length+fuel := by
  induction fuel generalizing k with
  | zero => simp
  | succ f ih =>
    have h := ih (k+1)
    have hk := length_step A k
    rw [show k+f.succ = k+1+f by omega]
    omega

private theorem permittedStep {A : Finset ℕ} {step k : ℕ} (hs : 0 < step)
    (havoid : ∀ last d : ℕ, 1 ≤ d → 1 + step*d ≤ last → last ∈ A →
      ∃ i < step, last - (i+1)*d ∉ A)
    (h : k+1 ∈ A) : safeToAdd step (k+1) (selectedPrefix A k) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hh := List.mem_range.mp hj
  rw [show k+1-1 = k by omega] at hh
  have hmul : (j+1)*step ≤ k := (Nat.le_div_iff_mul_le hs).mp (Nat.succ_le_of_lt hh)
  obtain ⟨i, hi, hiA⟩ := havoid (k+1) (j+1) (by omega)
    (by rw [Nat.mul_comm] at hmul; omega) h
  simp
  exact ⟨i, hi, fun hm => hiA ((mem_selected k).mp hm).1⟩

private theorem completeIfLarge {A : Finset ℕ} {step target : ℕ}
    (hs : 0 < step)
    (havoid : ∀ last d : ℕ, 1 ≤ d → 1 + step*d ≤ last → last ∈ A →
      ∃ i < step, last - (i+1)*d ∉ A)
    (k fuel : ℕ) (hcap : target ≤ (selectedPrefix A (k+fuel)).length) :
    canComplete step target k (selectedPrefix A k) fuel = true := by
  induction fuel generalizing k with
  | zero => simpa only [canComplete, Nat.add_zero, decide_eq_true_eq] using hcap
  | succ fuel ih =>
    have hbound := hcap.trans (selectedLength_growth A k (fuel+1))
    have hd : target ≤ (selectedPrefix A (k+1+fuel)).length := by
      rwa [show k+1+fuel = k+fuel.succ by omega]
    have hi := ih (k+1) hd
    by_cases h : k+1 ∈ A
    · have ht := permittedStep hs havoid h
      simp only [selectedPrefix, ite_eq_left h] at hi
      simp [canComplete, hbound, hi, ht]
    · simp only [selectedPrefix, ite_eq_right h] at hi
      simp [canComplete, hbound, hi]

theorem capFromSearch {A : Finset ℕ} {step limit target : ℕ}
    (hs : 0 < step) (hA : A ⊆ Finset.Icc 1 limit)
    (havoid : ∀ last d : ℕ, 1 ≤ d → 1 + step*d ≤ last → last ∈ A →
      ∃ i < step, last - (i+1)*d ∉ A)
    (hno : canComplete step target 0 [] limit = false) : A.card < target := by
  by_contra! hc
  have hm := completeIfLarge hs havoid 0 limit (by
    simpa only [Nat.zero_add, selectedCard hA] using hc)
  simp [selectedPrefix, hno] at hm

end FiniteProgressionSearch
end CrowdSharpDonor
/- @end_donor -/

namespace SharpBounds

/-- Maximum 3-AP-Free Density r₃(30) / 30 ≤ C Inside [1, 30] (`max_{A subseteq [1, 30] 3-AP-free} |A| / 30 <= C  (exact r_3(30) / 30 = 12 / 30 = 0.40)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 30 ∧ (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b ∧ b < c → a + c ≠ 2 * b) → (A.card : ℝ) ≤ C * 30

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail4 : FiniteProgressionSearch.canComplete 2 13 5 [5, 4, 2, 1] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail5 : FiniteProgressionSearch.canComplete 2 13 5 [4, 2, 1] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail6 : FiniteProgressionSearch.canComplete 2 13 5 [5, 2, 1] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail7 : FiniteProgressionSearch.canComplete 2 13 5 [2, 1] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail9 : FiniteProgressionSearch.canComplete 2 13 5 [4, 3, 1] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail11 : FiniteProgressionSearch.canComplete 2 13 5 [3, 1] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail12 : FiniteProgressionSearch.canComplete 2 13 5 [5, 4, 1] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail13 : FiniteProgressionSearch.canComplete 2 13 5 [4, 1] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail14 : FiniteProgressionSearch.canComplete 2 13 5 [5, 1] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail15 : FiniteProgressionSearch.canComplete 2 13 5 [1] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail18 : FiniteProgressionSearch.canComplete 2 13 5 [5, 3, 2] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail19 : FiniteProgressionSearch.canComplete 2 13 5 [3, 2] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail20 : FiniteProgressionSearch.canComplete 2 13 5 [5, 4, 2] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail21 : FiniteProgressionSearch.canComplete 2 13 5 [4, 2] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail22 : FiniteProgressionSearch.canComplete 2 13 5 [5, 2] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail23 : FiniteProgressionSearch.canComplete 2 13 5 [2] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail25 : FiniteProgressionSearch.canComplete 2 13 5 [4, 3] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail26 : FiniteProgressionSearch.canComplete 2 13 5 [5, 3] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail27 : FiniteProgressionSearch.canComplete 2 13 5 [3] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail28 : FiniteProgressionSearch.canComplete 2 13 5 [5, 4] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail29 : FiniteProgressionSearch.canComplete 2 13 5 [4] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail30 : FiniteProgressionSearch.canComplete 2 13 5 [5] 25 = false := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1400000 in
private theorem noTail31 : FiniteProgressionSearch.canComplete 2 13 5 [] 25 = false := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private theorem noLargeSetContinuation (A : Finset ℕ)
    (hfree : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b ∧ b < c → a + c ≠ 2*b) :
    FiniteProgressionSearch.canComplete 2 13 5 (FiniteProgressionSearch.selectedPrefix A 5) 25 = false := by
  by_cases h1 : 1 ∈ A <;> by_cases h2 : 2 ∈ A <;> by_cases h3 : 3 ∈ A <;> by_cases h4 : 4 ∈ A <;> by_cases h5 : 5 ∈ A
  · exact False.elim (hfree 1 h1 2 h2 3 h3 (by decide) (by decide))
  · exact False.elim (hfree 1 h1 2 h2 3 h3 (by decide) (by decide))
  · exact False.elim (hfree 1 h1 2 h2 3 h3 (by decide) (by decide))
  · exact False.elim (hfree 1 h1 2 h2 3 h3 (by decide) (by decide))
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail4
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail5
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail6
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail7
  · exact False.elim (hfree 1 h1 3 h3 5 h5 (by decide) (by decide))
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail9
  · exact False.elim (hfree 1 h1 3 h3 5 h5 (by decide) (by decide))
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail11
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail12
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail13
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail14
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail15
  · exact False.elim (hfree 2 h2 3 h3 4 h4 (by decide) (by decide))
  · exact False.elim (hfree 2 h2 3 h3 4 h4 (by decide) (by decide))
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail18
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail19
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail20
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail21
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail22
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail23
  · exact False.elim (hfree 3 h3 4 h4 5 h5 (by decide) (by decide))
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail25
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail26
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail27
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail28
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail29
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail30
  · simpa [FiniteProgressionSearch.selectedPrefix, h1, h2, h3, h4, h5] using noTail31

theorem target_bound : target_pred (2/5) := by
  intro A h
  obtain ⟨hA,hfree⟩ := h
  have havoid (last d : ℕ) (hd : 1 ≤ d) (hspan : 1 + 2*d ≤ last) (hlast : last ∈ A) :
      ∃ i < 2, last - (i+1)*d ∉ A := by
    by_contra! hall
    have h0 := hall 0 (by decide)
    have h1 := hall 1 (by decide)
    norm_num at h0 h1
    exact hfree _ h1 _ h0 _ hlast ⟨by omega, by omega⟩ (by omega)
  have hcard : A.card ≤ 12 := by
    by_contra! hc
    have hlen : 13 ≤ (FiniteProgressionSearch.selectedPrefix A (5+25)).length := by
      change 13 ≤ (FiniteProgressionSearch.selectedPrefix A 30).length
      rw [FiniteProgressionSearch.selectedCard hA]
      omega
    have ht := FiniteProgressionSearch.completeIfLarge (by decide : 0 < (2 : ℕ)) havoid 5 25 hlen
    rw [noLargeSetContinuation A hfree] at ht
    contradiction
  norm_num
  exact_mod_cast hcard

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
