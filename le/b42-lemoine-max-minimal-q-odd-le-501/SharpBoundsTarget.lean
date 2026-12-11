/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b42-lemoine-max-minimal-q-odd-le-501/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Uniform Small-Prime Ceiling max_{7 ≤ N ≤ 501 Odd} min{q Prime : N − 2q Prime} ≤ C (`max_{7 <= N <= 501 odd} min{q prime : 2*q < N and Prime(N - 2*q)} <= C  (53 -> sharp 31)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ N ∈ (Finset.Icc 7 501).filter (fun n => n % 2 = 1), ∃ q : ℕ, Nat.Prime q ∧ 2 * q < N ∧ Nat.Prime (N - 2 * q) ∧ (q : ℝ) ≤ C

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

private def checked (m : ℕ) : Bool := candidates.any (good (2*m+1) 2 31)

set_option maxRecDepth 4096 in
private theorem block0 : (List.range' 3 45).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block1 : (List.range' 48 45).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block2 : (List.range' 93 45).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block3 : (List.range' 138 45).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block4 : (List.range' 183 45).all checked = true := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem block5 : (List.range' 228 23).all checked = true := by
  decide +kernel

private theorem checkRange (m : ℕ) (h₁ : 3 ≤ m) (h₂ : m ≤ 250) : checked m = true := by
  by_cases h0 : m < 48
  · exact List.all_eq_true.mp block0 m (List.mem_range'_1.mpr (by omega))
  by_cases h1 : m < 93
  · exact List.all_eq_true.mp block1 m (List.mem_range'_1.mpr (by omega))
  by_cases h2 : m < 138
  · exact List.all_eq_true.mp block2 m (List.mem_range'_1.mpr (by omega))
  by_cases h3 : m < 183
  · exact List.all_eq_true.mp block3 m (List.mem_range'_1.mpr (by omega))
  by_cases h4 : m < 228
  · exact List.all_eq_true.mp block4 m (List.mem_range'_1.mpr (by omega))
  exact List.all_eq_true.mp block5 m (List.mem_range'_1.mpr (by omega))

theorem target_bound : target_pred 31 := by
  intro n hn
  obtain ⟨hr, ho⟩ := Finset.mem_filter.mp hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hr
  obtain ⟨q, _, hq⟩ := List.any_eq_true.mp (checkRange (n / 2) (by omega) (by omega))
  obtain ⟨hlo, hhi, hsize, hqp, hpp⟩ := good_correct hq
  have he : 2 * (n / 2) + 1 = n := by omega
  rw [he] at hsize hpp
  exact ⟨q, hqp, by omega, hpp, by exact_mod_cast hhi⟩

set_option maxRecDepth 4096 in
theorem coefficient_floor (C : ℝ) (h : target_pred C) : 31 ≤ C := by
  by_contra! hC
  have h451 : 451 ∈ (Finset.Icc 7 501).filter (fun n : ℕ => n%2=1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide⟩
  obtain ⟨q, hq, _, hp, hqC⟩ := h 451 h451
  have hqLt : q < 31 := by exact_mod_cast (show (q:ℝ)<31 from hqC.trans_lt hC)
  have hnone : ∀ q ∈ Finset.Icc 2 30, ¬ (q.Prime ∧ (451-2*q).Prime) := by decide +kernel
  exact hnone q (Finset.mem_Icc.mpr ⟨hq.two_le, by omega⟩) ⟨hq,hp⟩

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
