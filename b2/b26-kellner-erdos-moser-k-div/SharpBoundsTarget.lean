import Mathlib.Basic.Real.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (D : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ke/b26-kellner-erdos-moser-k-div/ (exclude .lake/) -/


namespace SharpBounds

def target_pred (D : ℝ) : Prop :=
  1 ≤ D ∧ ∀ (m k : ℕ), 2 ≤ m → 2 ≤ k →
    (∑ j ∈ Finset.Icc 1 (m - 1), j ^ k) = m ^ k → (Nat.floor D) ∣ k

private theorem sum_ico_from_one {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) (h : f 0 = 0) (m : ℕ) :
    (∑ j ∈ Finset.Ico 1 m, f j) = ∑ j ∈ Finset.range m, f j := by
  apply Finset.sum_subset
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  · intro j hj hn
    have hj' := Finset.mem_range.mp hj
    have hz : j = 0 := by
      by_contra hne
      exact hn (Finset.mem_Ico.mpr ⟨by omega, hj'⟩)
    simpa only [hz] using h

private theorem erdos_moser_even (m k : ℕ) (hm : 3 < m) (hk : 1 ≤ k)
    (h : (∑ j ∈ Finset.range m, j ^ k) = m^k) : 2 ∣ k := by
  by_contra hne
  have ho : Odd k := Nat.odd_iff.mpr (by omega)
  let R := ZMod (m - 1)
  have hs0 := congrArg (fun a : ℕ => (a : R)) h
  push_cast at hs0
  have hz : ((m - 1 : ℕ) : R) = 0 := ZMod.natCast_self _
  have hm1 : (m : R) = 1 := by
    have he : (m - 1) + 1 = m := by omega
    have hh := congrArg (fun a : ℕ => (a : R)) he
    push_cast at hh
    rw [hz, zero_add] at hh
    exact hh.symm
  have hs : (∑ j ∈ Finset.range m, (j : R)^k) = 1 := by
    simpa only [hm1, one_pow] using hs0
  have href : (∑ j ∈ Finset.range m, ((m - 1 - j : ℕ) : R)^k) =
      ∑ j ∈ Finset.range m, (j : R)^k :=
    Finset.sum_range_reflect (fun j : ℕ => (j : R)^k) m
  have hh : (∑ j ∈ Finset.range m, ((m - 1 - j : ℕ) : R)^k) =
      ∑ j ∈ Finset.range m, -((j : R)^k) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have he : ((m-1-j : ℕ) : R) = -(j : R) := by
      rw [Nat.cast_sub (show j ≤ m-1 by omega), hz, zero_sub]
    rw [he, ho.neg_pow]
  rw [hh, Finset.sum_neg_distrib, hs] at href
  have hd := ZMod.neg_one_eq_one_iff.mp href
  omega

private theorem no_two_three (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k)
    (h : (∑ j ∈ Finset.range m, j ^ k) = m^k) : 3 < m := by
  by_contra hh
  interval_cases m
  · have hz : 0^k = (0 : ℕ) := zero_pow (by omega)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hz, one_pow] at h
    have hp : 1 < (2 : ℕ)^k := one_lt_pow₀ (by decide) (by omega)
    omega
  · have hz : 0^k = (0 : ℕ) := zero_pow (by omega)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hz, one_pow] at h
    have hp : (2 : ℕ)^k + 1 < 3^k := by
      obtain ⟨l, rfl⟩ : ∃ l : ℕ, k = l + 2 := ⟨k-2, by omega⟩
      have hle : (2 : ℕ)^l ≤ 3^l := Nat.pow_le_pow_left (by decide) l
      have hpos : 0 < (3 : ℕ)^l := Nat.pow_pos (by decide)
      simp only [pow_add] 
      norm_num
      omega
    omega

theorem target_bound : target_pred (2) := by
  refine ⟨by norm_num, ?_⟩
  intro m k hm hk he
  rw [show Finset.Icc 1 (m - 1) = Finset.Ico 1 m by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega] at he
  rw [sum_ico_from_one (fun j : ℕ => j ^ k) (zero_pow (by omega))] at he
  have hm' := no_two_three m k hm hk he
  have hdiv := erdos_moser_even m k hm' (by omega) he
  simpa only [Nat.floor_ofNat] using hdiv

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
