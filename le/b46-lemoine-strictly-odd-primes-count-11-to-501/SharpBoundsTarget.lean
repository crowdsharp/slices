/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b46-lemoine-strictly-odd-primes-count-11-to-501/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Strictly Odd-Prime Lemoine Verification #{11 ≤ n ≤ 501 Odd : ∃ Odd Primes p, q ≥ 3, n = p + 2q} ≥ C (All 246) (`|{5 <= m <= 250 : exists 3 <= q <= m, q prime and (2*m + 1 - 2*q) >= 3 prime}| >= C  (240 -> sharp 246)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 5 250).filter (fun m => ∃ q ∈ Finset.Icc 3 m, Nat.Prime q ∧ 2 * q + 3 ≤ 2 * m + 1 ∧ Nat.Prime (2 * m + 1 - 2 * q))).card : ℕ) : ℝ)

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

private def checked (m : ℕ) : Bool := candidates.any (good (2*m+1) 3 31)

set_option maxRecDepth 4096 in
private theorem block0 : (List.range' 5 45).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block1 : (List.range' 50 45).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block2 : (List.range' 95 45).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block3 : (List.range' 140 45).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block4 : (List.range' 185 45).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block5 : (List.range' 230 21).all checked = true := by
  decide +kernel

private theorem checkRange (m : ℕ) (h₁ : 5 ≤ m) (h₂ : m ≤ 250) : checked m = true := by
  by_cases h0 : m < 50
  · exact List.all_eq_true.mp block0 m (List.mem_range'_1.mpr (by omega))
  by_cases h1 : m < 95
  · exact List.all_eq_true.mp block1 m (List.mem_range'_1.mpr (by omega))
  by_cases h2 : m < 140
  · exact List.all_eq_true.mp block2 m (List.mem_range'_1.mpr (by omega))
  by_cases h3 : m < 185
  · exact List.all_eq_true.mp block3 m (List.mem_range'_1.mpr (by omega))
  by_cases h4 : m < 230
  · exact List.all_eq_true.mp block4 m (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp block5 m (List.mem_range'_1.mpr (by omega))

theorem target_bound : target_pred 246 := by
  have hall : ∀ m ∈ Finset.Icc 5 250,
      ∃ q ∈ Finset.Icc 3 m, q.Prime ∧ 2*q+3 ≤ 2*m+1 ∧ (2*m+1-2*q).Prime := by
    intro m hm
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hm
    obtain ⟨q, _, hq⟩ := List.any_eq_true.mp (checkRange m hl hh)
    obtain ⟨hlo, _, hu, hp, hp'⟩ := good_correct hq
    exact ⟨q, Finset.mem_Icc.mpr ⟨hlo, by omega⟩, hp, hu, hp'⟩
  unfold target_pred
  rw [Finset.filter_eq_self.mpr hall]
  norm_num [Nat.card_Icc]

#print axioms target_bound

end SharpBounds
