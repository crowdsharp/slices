/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  private theorem certificateOnInterval {n : ℕ} (hn : 0 < n)
    (h : ¬ n.Prime ∧ Squarefree n ∧
      (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) ∧ n.primeFactors.card = 3) :
    ¬ n.Prime ∧ Squarefree n ∧
      ((Finset.Icc 2 n).filter (fun p => p.Prime ∧ p ∣ n)).card = 3 ∧
      ∀ p ∈ (Finset.Icc 2 n).filter Nat.Prime, p ∣ n → (p - 1) ∣ (n - 1) := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · simpa only [factors_as_interval hn] using h.2.2.2
  · intro p hp hd
    exact h.2.2.1 p (factor_dvd (Finset.mem_filter.mp hp).2 hd hn)

theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ca/b39-carmichael-3prime-count-le-100000-lower/ (exclude .lake/) -/

import Mathlib.NumberTheory.CarmichaelNumber

open Classical

namespace SharpBounds

/-- Count of 3-Prime Carmichael Numbers C₃(100,000) = #{n ≤ 10⁵ Carmichael : ω(n) = 3} ≥ C (`C_3(100000) = |{3 <= n <= 100000 Carmichael : omega(n) = 3}| >= C  (exact count = 12 of the 16)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 100000).filter (fun n => ¬ Nat.Prime n ∧ Squarefree n ∧ (((Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ∣ n)).card) = 3 ∧ ∀ p ∈ (Finset.Icc 2 n).filter Nat.Prime, p ∣ n → (p - 1) ∣ (n - 1))).card : ℕ) : ℝ)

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

/-- A product of three distinct primes satisfies Korselt's criterion when each predecessor
divides the predecessor of the product. -/
private theorem tripleCertificate (a b c : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a.Coprime b) (habc : (a * b).Coprime c)
    (hda : (a - 1) ∣ (a * b * c - 1)) (hdb : (b - 1) ∣ (a * b * c - 1))
    (hdc : (c - 1) ∣ (a * b * c - 1)) (hcard : ({a, b, c} : Finset ℕ).card = 3) :
    ¬ (a * b * c).Prime ∧ Squarefree (a * b * c) ∧
      (∀ p ∈ (a * b * c).primeFactors, (p - 1) ∣ (a * b * c - 1)) ∧
      (a * b * c).primeFactors.card = 3 := by
  have hfac : (a * b * c).primeFactors = {a, b, c} := by
    rw [Nat.primeFactors_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero,
      Nat.primeFactors_mul ha.ne_zero hb.ne_zero]
    ext q
    simp [ha.primeFactors, hb.primeFactors, hc.primeFactors, or_assoc]
  have hprod : 4 ≤ a * b := Nat.mul_le_mul ha.two_le hb.two_le
  refine ⟨Nat.not_prime_mul (by omega) hc.ne_one, ?_, ?_, ?_⟩
  · exact (Nat.squarefree_mul habc).mpr
      ⟨(Nat.squarefree_mul hab).mpr ⟨ha.squarefree, hb.squarefree⟩, hc.squarefree⟩
  · intro p hp
    rw [hfac] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  · simpa only [hfac] using hcard

private theorem data_561 :
    ¬ Nat.Prime 561 ∧ Squarefree 561 ∧
    (∀ p ∈ (561 : ℕ).primeFactors, (p - 1) ∣ (561 - 1)) ∧ (561 : ℕ).primeFactors.card = 3 :=
  tripleCertificate 3 11 17 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)

private theorem data_1105 :
    ¬ Nat.Prime 1105 ∧ Squarefree 1105 ∧
    (∀ p ∈ (1105 : ℕ).primeFactors, (p - 1) ∣ (1105 - 1)) ∧ (1105 : ℕ).primeFactors.card = 3 :=
  tripleCertificate 5 13 17 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)

private theorem data_1729 :
    ¬ Nat.Prime 1729 ∧ Squarefree 1729 ∧
    (∀ p ∈ (1729 : ℕ).primeFactors, (p - 1) ∣ (1729 - 1)) ∧ (1729 : ℕ).primeFactors.card = 3 :=
  tripleCertificate 7 13 19 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)

private theorem data_2465 :
    ¬ Nat.Prime 2465 ∧ Squarefree 2465 ∧
    (∀ p ∈ (2465 : ℕ).primeFactors, (p - 1) ∣ (2465 - 1)) ∧ (2465 : ℕ).primeFactors.card = 3 :=
  tripleCertificate 5 17 29 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)

private theorem data_2821 :
    ¬ Nat.Prime 2821 ∧ Squarefree 2821 ∧
    (∀ p ∈ (2821 : ℕ).primeFactors, (p - 1) ∣ (2821 - 1)) ∧ (2821 : ℕ).primeFactors.card = 3 :=
  tripleCertificate 7 13 31 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)

private theorem data_6601 :
    ¬ Nat.Prime 6601 ∧ Squarefree 6601 ∧
    (∀ p ∈ (6601 : ℕ).primeFactors, (p - 1) ∣ (6601 - 1)) ∧ (6601 : ℕ).primeFactors.card = 3 :=
  tripleCertificate 7 23 41 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)

private theorem data_8911 :
    ¬ Nat.Prime 8911 ∧ Squarefree 8911 ∧
    (∀ p ∈ (8911 : ℕ).primeFactors, (p - 1) ∣ (8911 - 1)) ∧ (8911 : ℕ).primeFactors.card = 3 :=
  tripleCertificate 7 19 67 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)

private theorem data_10585 :
    ¬ Nat.Prime 10585 ∧ Squarefree 10585 ∧
    (∀ p ∈ (10585 : ℕ).primeFactors, (p - 1) ∣ (10585 - 1)) ∧ (10585 : ℕ).primeFactors.card = 3 :=
  tripleCertificate 5 29 73 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)

private theorem data_15841 :
    ¬ Nat.Prime 15841 ∧ Squarefree 15841 ∧
    (∀ p ∈ (15841 : ℕ).primeFactors, (p - 1) ∣ (15841 - 1)) ∧ (15841 : ℕ).primeFactors.card = 3 :=
  tripleCertificate 7 31 73 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)

private theorem data_29341 :
    ¬ Nat.Prime 29341 ∧ Squarefree 29341 ∧
    (∀ p ∈ (29341 : ℕ).primeFactors, (p - 1) ∣ (29341 - 1)) ∧ (29341 : ℕ).primeFactors.card = 3 :=
  tripleCertificate 13 37 61 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)

private theorem data_46657 :
    ¬ Nat.Prime 46657 ∧ Squarefree 46657 ∧
    (∀ p ∈ (46657 : ℕ).primeFactors, (p - 1) ∣ (46657 - 1)) ∧ (46657 : ℕ).primeFactors.card = 3 :=
  tripleCertificate 13 37 97 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)

private theorem data_52633 :
    ¬ Nat.Prime 52633 ∧ Squarefree 52633 ∧
    (∀ p ∈ (52633 : ℕ).primeFactors, (p - 1) ∣ (52633 - 1)) ∧ (52633 : ℕ).primeFactors.card = 3 :=
  tripleCertificate 7 73 103 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide)

private theorem certificateOnInterval {n : ℕ} (hn : 0 < n)
    (h : ¬ n.Prime ∧ Squarefree n ∧
      (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) ∧ n.primeFactors.card = 3) :
    ¬ n.Prime ∧ Squarefree n ∧
      ((Finset.Icc 2 n).filter (fun p => p.Prime ∧ p ∣ n)).card = 3 ∧
      ∀ p ∈ (Finset.Icc 2 n).filter Nat.Prime, p ∣ n → (p - 1) ∣ (n - 1) := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · simpa only [factors_as_interval hn] using h.2.2.2
  · intro p hp hd
    exact h.2.2.1 p (factor_dvd (Finset.mem_filter.mp hp).2 hd hn)

theorem target_bound : target_pred 12 := by
  let T : Finset ℕ := {561, 1105, 1729, 2465, 2821, 6601, 8911, 10585, 15841, 29341, 46657, 52633}
  have hc : T.card = 12 := by decide
  have hsub : T ⊆ (Finset.Icc 3 100000).filter (fun n => ¬ Nat.Prime n ∧ Squarefree n ∧ (((Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ∣ n)).card) = 3 ∧ ∀ p ∈ (Finset.Icc 2 n).filter Nat.Prime, p ∣ n → (p - 1) ∣ (n - 1)) := by
    intro n hn
    rw [Finset.mem_filter]
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, certificateOnInterval (by norm_num) data_561⟩
    · exact ⟨by norm_num, certificateOnInterval (by norm_num) data_1105⟩
    · exact ⟨by norm_num, certificateOnInterval (by norm_num) data_1729⟩
    · exact ⟨by norm_num, certificateOnInterval (by norm_num) data_2465⟩
    · exact ⟨by norm_num, certificateOnInterval (by norm_num) data_2821⟩
    · exact ⟨by norm_num, certificateOnInterval (by norm_num) data_6601⟩
    · exact ⟨by norm_num, certificateOnInterval (by norm_num) data_8911⟩
    · exact ⟨by norm_num, certificateOnInterval (by norm_num) data_10585⟩
    · exact ⟨by norm_num, certificateOnInterval (by norm_num) data_15841⟩
    · exact ⟨by norm_num, certificateOnInterval (by norm_num) data_29341⟩
    · exact ⟨by norm_num, certificateOnInterval (by norm_num) data_46657⟩
    · exact ⟨by norm_num, certificateOnInterval (by norm_num) data_52633⟩
  have hcard := Finset.card_le_card hsub
  rw [hc] at hcard
  unfold target_pred
  exact_mod_cast hcard
end SharpBounds

#print axioms SharpBounds.target_bound
