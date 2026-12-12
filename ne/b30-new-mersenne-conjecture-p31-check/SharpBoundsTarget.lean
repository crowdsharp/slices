/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ne/b30-new-mersenne-conjecture-p31-check/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime

private def nmcForm (p : ℕ) : Prop :=
  ∃ k : ℕ, p = 2 ^ k + 1 ∨ p + 1 = 2 ^ k ∨ p = 4 ^ k + 3 ∨ p + 3 = 4 ^ k

private def nmcChecks (p : ℕ) : Prop :=
  ((nmcForm p ∧ Nat.Prime (2^p-1)) → Nat.Prime ((2^p+1)/3)) ∧
  ((nmcForm p ∧ Nat.Prime ((2^p+1)/3)) → Nat.Prime (2^p-1)) ∧
  ((Nat.Prime (2^p-1) ∧ Nat.Prime ((2^p+1)/3)) → nmcForm p)


private theorem checkedPrime43691 : Nat.Prime 43691 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 6)
    (factorization := [(2, 1), (5, 1), (17, 1), (257, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime174763 : Nat.Prime 174763 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 17)
    (factorization := [(2, 1), (3, 2), (7, 1), (19, 1), (73, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem checkedPrime715827883 : Nat.Prime 715827883 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)]) ?_ (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num
  · exact by norm_num

private theorem nmcAt3 : nmcChecks 3 := by
  have hm : Nat.Prime (2^3-1) := lucas_lehmer_sufficiency 3 (by decide) (by norm_num)
  have hw : Nat.Prime ((2^3+1)/3) := by norm_num
  have hf : nmcForm 3 := ⟨1, (Or.inl) rfl⟩
  exact ⟨fun _ => hw, fun _ => hm, fun _ => hf⟩

private theorem nmcAt5 : nmcChecks 5 := by
  have hm : Nat.Prime (2^5-1) := lucas_lehmer_sufficiency 5 (by decide) (by norm_num)
  have hw : Nat.Prime ((2^5+1)/3) := by norm_num
  have hf : nmcForm 5 := ⟨2, (Or.inl) rfl⟩
  exact ⟨fun _ => hw, fun _ => hm, fun _ => hf⟩

private theorem nmcAt7 : nmcChecks 7 := by
  have hm : Nat.Prime (2^7-1) := lucas_lehmer_sufficiency 7 (by decide) (by norm_num)
  have hw : Nat.Prime ((2^7+1)/3) := by norm_num
  have hf : nmcForm 7 := ⟨1, (Or.inr ∘ Or.inr ∘ Or.inl) rfl⟩
  exact ⟨fun _ => hw, fun _ => hm, fun _ => hf⟩

private theorem nmcAt11 : nmcChecks 11 := by
  have hm : ¬ Nat.Prime (2^11-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 11)
      (lucas_lehmer_necessity 11 (by decide) hp)
  have hf : ¬ nmcForm 11 := by
    rintro ⟨k,hk⟩
    have hklt : k < 4 := by
      by_contra! h
      have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) h
      have h4 := Nat.pow_le_pow_right (by decide : 0 < 4) h
      norm_num at h2 h4
      omega
    interval_cases k <;> norm_num at hk
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt13 : nmcChecks 13 := by
  have hm : Nat.Prime (2^13-1) := lucas_lehmer_sufficiency 13 (by decide) (by norm_num)
  have hw : Nat.Prime ((2^13+1)/3) := by norm_num
  have hf : nmcForm 13 := ⟨2, (Or.inr ∘ Or.inr ∘ Or.inr) rfl⟩
  exact ⟨fun _ => hw, fun _ => hm, fun _ => hf⟩

private theorem nmcAt17 : nmcChecks 17 := by
  have hm : Nat.Prime (2^17-1) := lucas_lehmer_sufficiency 17 (by decide) (by norm_num)
  have hw : Nat.Prime ((2^17+1)/3) := checkedPrime43691
  have hf : nmcForm 17 := ⟨4, (Or.inl) rfl⟩
  exact ⟨fun _ => hw, fun _ => hm, fun _ => hf⟩

private theorem nmcAt19 : nmcChecks 19 := by
  have hm : Nat.Prime (2^19-1) := lucas_lehmer_sufficiency 19 (by decide) (by norm_num)
  have hw : Nat.Prime ((2^19+1)/3) := checkedPrime174763
  have hf : nmcForm 19 := ⟨2, (Or.inr ∘ Or.inr ∘ Or.inl) rfl⟩
  exact ⟨fun _ => hw, fun _ => hm, fun _ => hf⟩

private theorem nmcAt23 : nmcChecks 23 := by
  have hm : ¬ Nat.Prime (2^23-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 23)
      (lucas_lehmer_necessity 23 (by decide) hp)
  have hf : ¬ nmcForm 23 := by
    rintro ⟨k,hk⟩
    have hklt : k < 5 := by
      by_contra! h
      have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) h
      have h4 := Nat.pow_le_pow_right (by decide : 0 < 4) h
      norm_num at h2 h4
      omega
    interval_cases k <;> norm_num at hk
  exact ⟨fun h => (hf h.1).elim, fun h => (hf h.1).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt29 : nmcChecks 29 := by
  have hm : ¬ Nat.Prime (2^29-1) := by
    intro hp
    exact (by norm_num : ¬ LucasLehmer.LucasLehmerTest 29)
      (lucas_lehmer_necessity 29 (by decide) hp)
  have hw : ¬ Nat.Prime ((2^29+1)/3) :=
    Nat.not_prime_of_dvd_of_lt (m := 59) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨fun h => (hm h.2).elim, fun h => (hw h.2).elim, fun h => (hm h.1).elim⟩

private theorem nmcAt31 : nmcChecks 31 := by
  have hm : Nat.Prime (2^31-1) := lucas_lehmer_sufficiency 31 (by decide) (by norm_num)
  have hw : Nat.Prime ((2^31+1)/3) := checkedPrime715827883
  have hf : nmcForm 31 := ⟨5, (Or.inr ∘ Or.inl) rfl⟩
  exact ⟨fun _ => hw, fun _ => hm, fun _ => hf⟩

open Classical

namespace SharpBounds

/-- Certified count `≥ C` of odd primes `p ≤ 31` where at least two of `{p = 2^k±1 or 4^k±3, Prime(2^p-1), Prime((2^p+1)/3)}`
    imply all three (`C = 10` covers all odd primes `≤ 31`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 3 31).filter (fun p =>
    Nat.Prime p ∧
    let A := ∃ k : ℕ, p = 2 ^ k + 1 ∨ p + 1 = 2 ^ k ∨ p = 4 ^ k + 3 ∨ p + 3 = 4 ^ k
    let B := Nat.Prime (2 ^ p - 1)
    let D := Nat.Prime ((2 ^ p + 1) / 3)
    ((A ∧ B) → D) ∧ ((A ∧ D) → B) ∧ ((B ∧ D) → A))).card : ℝ)

theorem target_bound : target_pred (10 : ℝ) := by
  unfold target_pred
  let T := (Finset.Icc 3 31).filter (fun p =>
    Nat.Prime p ∧
    let A := ∃ k : ℕ, p = 2 ^ k + 1 ∨ p + 1 = 2 ^ k ∨ p = 4 ^ k + 3 ∨ p + 3 = 4 ^ k
    let B := Nat.Prime (2 ^ p - 1)
    let D := Nat.Prime ((2 ^ p + 1) / 3)
    ((A ∧ B) → D) ∧ ((A ∧ D) → B) ∧ ((B ∧ D) → A))
  change (10 : ℝ) ≤ (T.card : ℝ)
  let S : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31}
  have hcard : S.card = 10 := by decide +kernel
  have hsub : S ⊆ T := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨by decide, by norm_num, nmcAt3⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by norm_num, nmcAt5⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by norm_num, nmcAt7⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by norm_num, nmcAt11⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by norm_num, nmcAt13⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by norm_num, nmcAt17⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by norm_num, nmcAt19⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by norm_num, nmcAt23⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by norm_num, nmcAt29⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by norm_num, nmcAt31⟩
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  exact_mod_cast hle

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
