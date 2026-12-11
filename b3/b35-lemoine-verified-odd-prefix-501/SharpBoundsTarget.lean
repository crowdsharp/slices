/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b35-lemoine-verified-odd-prefix-501/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Certified Finite Lemoine–Levy Horizon: Every Odd Integer 7 ≤ n ≤ C Equals p + 2q (p, q Prime) (`For every odd n in [7, C], exists primes p, q with n = p + 2*q  (initialized at C = 501)`). -/
def target_pred (C : ℝ) : Prop :=
  7 ≤ C ∧ ∀ n : ℕ, 7 ≤ n → n % 2 = 1 → (n : ℝ) ≤ C → ∃ q ∈ Finset.Icc 2 (n / 2), q.Prime ∧ Nat.Prime (n - 2 * q)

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

private def checked (m : ℕ) : Bool := candidates.any (good (2*m+1) 2 79)

set_option maxRecDepth 4096 in
private theorem block0 : (List.range' 3 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block1 : (List.range' 43 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block2 : (List.range' 83 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block3 : (List.range' 123 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block4 : (List.range' 163 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block5 : (List.range' 203 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block6 : (List.range' 243 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block7 : (List.range' 283 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block8 : (List.range' 323 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block9 : (List.range' 363 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block10 : (List.range' 403 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block11 : (List.range' 443 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block12 : (List.range' 483 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block13 : (List.range' 523 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block14 : (List.range' 563 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block15 : (List.range' 603 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block16 : (List.range' 643 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block17 : (List.range' 683 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block18 : (List.range' 723 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block19 : (List.range' 763 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block20 : (List.range' 803 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block21 : (List.range' 843 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block22 : (List.range' 883 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block23 : (List.range' 923 40).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block24 : (List.range' 963 38).all checked = true := by
  decide +kernel

private theorem checkRange (m : ℕ) (h₁ : 3 ≤ m) (h₂ : m ≤ 1000) : checked m = true := by
  by_cases h0 : m < 43
  · exact List.all_eq_true.mp block0 m (List.mem_range'_1.mpr (by omega))
  by_cases h1 : m < 83
  · exact List.all_eq_true.mp block1 m (List.mem_range'_1.mpr (by omega))
  by_cases h2 : m < 123
  · exact List.all_eq_true.mp block2 m (List.mem_range'_1.mpr (by omega))
  by_cases h3 : m < 163
  · exact List.all_eq_true.mp block3 m (List.mem_range'_1.mpr (by omega))
  by_cases h4 : m < 203
  · exact List.all_eq_true.mp block4 m (List.mem_range'_1.mpr (by omega))
  by_cases h5 : m < 243
  · exact List.all_eq_true.mp block5 m (List.mem_range'_1.mpr (by omega))
  by_cases h6 : m < 283
  · exact List.all_eq_true.mp block6 m (List.mem_range'_1.mpr (by omega))
  by_cases h7 : m < 323
  · exact List.all_eq_true.mp block7 m (List.mem_range'_1.mpr (by omega))
  by_cases h8 : m < 363
  · exact List.all_eq_true.mp block8 m (List.mem_range'_1.mpr (by omega))
  by_cases h9 : m < 403
  · exact List.all_eq_true.mp block9 m (List.mem_range'_1.mpr (by omega))
  by_cases h10 : m < 443
  · exact List.all_eq_true.mp block10 m (List.mem_range'_1.mpr (by omega))
  by_cases h11 : m < 483
  · exact List.all_eq_true.mp block11 m (List.mem_range'_1.mpr (by omega))
  by_cases h12 : m < 523
  · exact List.all_eq_true.mp block12 m (List.mem_range'_1.mpr (by omega))
  by_cases h13 : m < 563
  · exact List.all_eq_true.mp block13 m (List.mem_range'_1.mpr (by omega))
  by_cases h14 : m < 603
  · exact List.all_eq_true.mp block14 m (List.mem_range'_1.mpr (by omega))
  by_cases h15 : m < 643
  · exact List.all_eq_true.mp block15 m (List.mem_range'_1.mpr (by omega))
  by_cases h16 : m < 683
  · exact List.all_eq_true.mp block16 m (List.mem_range'_1.mpr (by omega))
  by_cases h17 : m < 723
  · exact List.all_eq_true.mp block17 m (List.mem_range'_1.mpr (by omega))
  by_cases h18 : m < 763
  · exact List.all_eq_true.mp block18 m (List.mem_range'_1.mpr (by omega))
  by_cases h19 : m < 803
  · exact List.all_eq_true.mp block19 m (List.mem_range'_1.mpr (by omega))
  by_cases h20 : m < 843
  · exact List.all_eq_true.mp block20 m (List.mem_range'_1.mpr (by omega))
  by_cases h21 : m < 883
  · exact List.all_eq_true.mp block21 m (List.mem_range'_1.mpr (by omega))
  by_cases h22 : m < 923
  · exact List.all_eq_true.mp block22 m (List.mem_range'_1.mpr (by omega))
  by_cases h23 : m < 963
  · exact List.all_eq_true.mp block23 m (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp block24 m (List.mem_range'_1.mpr (by omega))

theorem target_bound : target_pred 2001 := by
  refine ⟨by norm_num, ?_⟩
  intro n hlo ho hhi
  have hb : n ≤ 2001 := by exact_mod_cast hhi
  obtain ⟨q, _, hq⟩ := List.any_eq_true.mp (checkRange (n / 2) (by omega) (by omega))
  obtain ⟨hlo', _, hsize, hqp, hpp⟩ := good_correct hq
  have he : 2 * (n / 2) + 1 = n := by omega
  rw [he] at hsize hpp
  exact ⟨q, Finset.mem_Icc.mpr ⟨hlo', by omega⟩, hqp, hpp⟩

#print axioms target_bound

end SharpBounds
