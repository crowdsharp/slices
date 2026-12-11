/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ca/b42-carmichael-count-le-10000-exact-7/ (exclude .lake/) -/

import Mathlib.NumberTheory.CarmichaelNumber

open Classical

namespace SharpBounds

/-- Carmichael Counting Function C(10,000) = #{3 ≤ n ≤ 10000 Odd Composite Sqfree : ∀ p ∣ n, (p−1) ∣ (n−1)} ≥ C (`C(10000) >= C  (5 -> sharp 7: {561, 1105, 1729, 2465, 2821, 6601, 8911})`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 10000).filter (fun n => ¬ Nat.Prime n ∧ Squarefree n ∧ ∀ p ∈ (Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ∣ n), (p - 1) ∣ (n - 1))).card : ℕ) : ℝ)

private theorem factors_as_interval {n : ℕ} (hn : 0 < n) :
    ((Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ∣ n)) = n.primeFactors := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors, and_true]
  constructor
  · rintro ⟨_, hp, hd⟩
    exact ⟨hp, hd, hn.ne'⟩
  · rintro ⟨hp, hd, _⟩
    exact ⟨⟨hp.two_le, Nat.le_of_dvd hn hd⟩, hp, hd⟩

private theorem factor_dvd {n p : ℕ} (h : Nat.Prime p) (hd : p ∣ n) (hn : 0 < n) :
    p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h, hd, hn.ne'⟩

-- Shared Korselt certificate from CrowdSharp record #47437.
private theorem tripleCertificate (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a.Coprime b) (habc : (a * b).Coprime c) (hcomp : ¬ (a * b * c).Prime)
    (hda : (a - 1) ∣ (a * b * c - 1)) (hdb : (b - 1) ∣ (a * b * c - 1))
    (hdc : (c - 1) ∣ (a * b * c - 1)) :
    ¬ (a * b * c).Prime ∧ Squarefree (a * b * c) ∧
      ∀ p ∈ (a * b * c).primeFactors, (p - 1) ∣ (a * b * c - 1) := by
  refine ⟨hcomp, ?_, ?_⟩
  · exact (Nat.squarefree_mul habc).mpr
      ⟨(Nat.squarefree_mul hab).mpr ⟨ha.squarefree, hb.squarefree⟩, hc.squarefree⟩
  · intro p hp
    have hfac : (a * b * c).primeFactors = {a, b, c} := by
      rw [Nat.primeFactors_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero,
        Nat.primeFactors_mul ha.ne_zero hb.ne_zero]
      ext q
      simp [ha.primeFactors, hb.primeFactors, hc.primeFactors, or_assoc]
    rw [hfac] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption

private theorem data_561 :
    ¬ Nat.Prime 561 ∧ Squarefree 561 ∧
    (∀ p ∈ (561 : ℕ).primeFactors, (p - 1) ∣ (561 - 1)) :=
  tripleCertificate 3 11 17 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem data_1105 :
    ¬ Nat.Prime 1105 ∧ Squarefree 1105 ∧
    (∀ p ∈ (1105 : ℕ).primeFactors, (p - 1) ∣ (1105 - 1)) :=
  tripleCertificate 5 13 17 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem data_1729 :
    ¬ Nat.Prime 1729 ∧ Squarefree 1729 ∧
    (∀ p ∈ (1729 : ℕ).primeFactors, (p - 1) ∣ (1729 - 1)) :=
  tripleCertificate 7 13 19 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem data_2465 :
    ¬ Nat.Prime 2465 ∧ Squarefree 2465 ∧
    (∀ p ∈ (2465 : ℕ).primeFactors, (p - 1) ∣ (2465 - 1)) :=
  tripleCertificate 5 17 29 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem data_2821 :
    ¬ Nat.Prime 2821 ∧ Squarefree 2821 ∧
    (∀ p ∈ (2821 : ℕ).primeFactors, (p - 1) ∣ (2821 - 1)) :=
  tripleCertificate 7 13 31 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem data_6601 :
    ¬ Nat.Prime 6601 ∧ Squarefree 6601 ∧
    (∀ p ∈ (6601 : ℕ).primeFactors, (p - 1) ∣ (6601 - 1)) :=
  tripleCertificate 7 23 41 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem data_8911 :
    ¬ Nat.Prime 8911 ∧ Squarefree 8911 ∧
    (∀ p ∈ (8911 : ℕ).primeFactors, (p - 1) ∣ (8911 - 1)) :=
  tripleCertificate 7 19 67 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem target_bound : target_pred 7 := by
  let T : Finset ℕ := {561, 1105, 1729, 2465, 2821, 6601, 8911}
  have hc : T.card = 7 := by decide
  have hsub : T ⊆ (Finset.Icc 3 10000).filter (fun n => ¬ Nat.Prime n ∧ Squarefree n ∧ ∀ p ∈ (Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ∣ n), (p - 1) ∣ (n - 1)) := by
    intro n hn
    rw [@Finset.mem_filter]
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, data_561.1, data_561.2.1, (fun p hp => data_561.2.2 p (factor_dvd (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2 (by norm_num)))⟩
    · exact ⟨by norm_num, data_1105.1, data_1105.2.1, (fun p hp => data_1105.2.2 p (factor_dvd (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2 (by norm_num)))⟩
    · exact ⟨by norm_num, data_1729.1, data_1729.2.1, (fun p hp => data_1729.2.2 p (factor_dvd (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2 (by norm_num)))⟩
    · exact ⟨by norm_num, data_2465.1, data_2465.2.1, (fun p hp => data_2465.2.2 p (factor_dvd (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2 (by norm_num)))⟩
    · exact ⟨by norm_num, data_2821.1, data_2821.2.1, (fun p hp => data_2821.2.2 p (factor_dvd (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2 (by norm_num)))⟩
    · exact ⟨by norm_num, data_6601.1, data_6601.2.1, (fun p hp => data_6601.2.2 p (factor_dvd (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2 (by norm_num)))⟩
    · exact ⟨by norm_num, data_8911.1, data_8911.2.1, (fun p hp => data_8911.2.2 p (factor_dvd (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2 (by norm_num)))⟩
  have hcard := Finset.card_le_card hsub
  rw [hc] at hcard
  unfold target_pred
  exact_mod_cast hcard
end SharpBounds

#print axioms SharpBounds.target_bound
