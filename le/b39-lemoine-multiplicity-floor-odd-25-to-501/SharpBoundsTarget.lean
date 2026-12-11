/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b39-lemoine-multiplicity-floor-odd-25-to-501/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Lemoine Multiplicity Floor: Every Odd Integer 2m + 1 ∈ [25, 501] Has ≥ C Decompositions p + 2q (`min_{12 <= m <= 250} |{q <= m prime : 2m + 1 - 2*q is prime}| >= C  (sharp min = 2 at N = 31)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ m : ℕ, 12 ≤ m ∧ m ≤ 250 → C ≤ ((((Finset.Icc 2 m).filter (fun q => Nat.Prime q ∧ Nat.Prime (2 * m + 1 - 2 * q))).card : ℕ) : ℝ)

private def isPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (Nat.sqrt n - 1)).all (fun d => decide (n % d ≠ 0))

private theorem isPrime_correct {n : ℕ} (h : isPrime n = true) : n.Prime := by
  obtain ⟨h₂, hr⟩ := Bool.and_eq_true_iff.mp h
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true h₂, ?_⟩
  intro d hd hds hdvd
  have hmem : d ∈ List.range' 2 (Nat.sqrt n - 1) := List.mem_range'_1.mpr (by omega)
  exact (of_decide_eq_true (List.all_eq_true.mp hr d hmem)) (Nat.dvd_iff_mod_eq_zero.mp hdvd)

private def candidates : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]

private def good (n lo hi q : ℕ) : Bool :=
  (decide (lo ≤ q ∧ q ≤ hi ∧ 2*q+3 ≤ n) && isPrime q) && isPrime (n-2*q)

private theorem good_correct {n lo hi q : ℕ} (h : good n lo hi q = true) :
    lo ≤ q ∧ q ≤ hi ∧ 2*q+3 ≤ n ∧ q.Prime ∧ (n-2*q).Prime := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₃, h₄⟩ := Bool.and_eq_true_iff.mp h₁
  obtain ⟨hl, hh, hn⟩ := of_decide_eq_true h₃
  exact ⟨hl, hh, hn, isPrime_correct h₄, isPrime_correct h₂⟩

private theorem twoWithin {n : ℕ} (S : Finset ℕ)
    (hcheck : 2 ≤ (candidates.filter (good n 2 79)).length)
    (hS : ∀ q, good n 2 79 q = true → q ∈ S) : 2 ≤ S.card := by
  let L := candidates.filter (good n 2 79)
  have hN : candidates.Nodup := by decide
  have hC : L.toFinset.card = L.length := List.toFinset_card_of_nodup (hN.filter _)
  have hL : L.toFinset ⊆ S := by
    intro q hq
    exact hS q (List.mem_filter.mp (List.mem_toFinset.mp hq)).2
  exact hcheck.trans (hC ▸ Finset.card_le_card hL)

private def checked (m : ℕ) : Bool := decide (2 ≤ (candidates.filter (good (2*m+1) 2 79)).length)

set_option maxRecDepth 4096 in
private theorem block0 : (List.range' 12 45).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block1 : (List.range' 57 45).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block2 : (List.range' 102 45).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block3 : (List.range' 147 45).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block4 : (List.range' 192 45).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block5 : (List.range' 237 14).all checked = true := by
  decide +kernel

private theorem checkRange (m : ℕ) (h₁ : 12 ≤ m) (h₂ : m ≤ 250) : checked m = true := by
  by_cases h0 : m < 57
  · exact List.all_eq_true.mp block0 m (List.mem_range'_1.mpr (by omega))
  by_cases h1 : m < 102
  · exact List.all_eq_true.mp block1 m (List.mem_range'_1.mpr (by omega))
  by_cases h2 : m < 147
  · exact List.all_eq_true.mp block2 m (List.mem_range'_1.mpr (by omega))
  by_cases h3 : m < 192
  · exact List.all_eq_true.mp block3 m (List.mem_range'_1.mpr (by omega))
  by_cases h4 : m < 237
  · exact List.all_eq_true.mp block4 m (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp block5 m (List.mem_range'_1.mpr (by omega))

theorem target_bound : target_pred 2 := by
  intro m ⟨hm₁, hm₂⟩
  change ((2 : ℕ) : ℝ) ≤ _
  apply Nat.cast_le.mpr
  refine twoWithin _ (of_decide_eq_true (checkRange m hm₁ hm₂)) ?_
  intro q hq
  obtain ⟨hl, _, hu, hp, hp'⟩ := good_correct hq
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, by omega⟩, hp, hp'⟩

#print axioms target_bound

end SharpBounds
