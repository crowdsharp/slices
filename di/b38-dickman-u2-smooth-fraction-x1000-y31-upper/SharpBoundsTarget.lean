import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Simproc.Factors

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b38-dickman-u2-smooth-fraction-x1000-y31-upper/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Finite Dickman u ≈ 2 Smooth Density Ψ(1000, 31) / 1000 ≤ C (`Psi(1000, 31) / 1000 <= C  (434 / 1000 = 0.434 vs asymptotic rho(2) = 1 - log 2 = 0.30685...)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 1 1000).filter (fun n => ∀ p ∈ (Finset.Icc 2 n).filter Nat.Prime, p ∣ n → p ≤ 31)).card : ℕ) : ℝ) ≤ C * 1000

private def countChunk (test : ℕ → Bool) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countChunk test a k + if test (a + k) then 1 else 0

private lemma countChunk_eq (test : ℕ → Bool) (a k : ℕ) :
    countChunk test a k = ((Finset.Ico a (a + k)).filter (fun n => test n = true)).card := by
  induction k with
  | zero => simp only [countChunk, Nat.add_zero, Finset.Ico_self, Finset.filter_empty, Finset.card_empty]
  | succ k ih =>
    rw [countChunk, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.add_succ,
      Finset.sum_Ico_succ_top (Nat.le_add_right a k), ih, Finset.card_eq_sum_ones, Finset.sum_filter]

private lemma countChunk_add (test : ℕ → Bool) (a j k : ℕ) :
    countChunk test a (j + k) = countChunk test a j + countChunk test (a + j) k := by
  induction k with
  | zero => simp only [countChunk, Nat.add_zero]
  | succ k ih => rw [Nat.add_succ, countChunk, countChunk, ih, Nat.add_assoc, Nat.add_assoc]

private lemma smooth_iff_dvd {n M k y : ℕ} (hn : 0 < n) (hM : M ≠ 0)
    (hbound : n ≤ 2 ^ k) (hMfact : ∀ p : ℕ, p.Prime → (p ∣ M ↔ p ≤ y)) :
    (∀ p ∈ n.primeFactors, p ≤ y) ↔ M ^ k % n = 0 := by
  rw [← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    apply (Nat.factorization_le_iff_dvd hn.ne' (pow_ne_zero _ hM)).mp
    intro p
    by_cases hp : p ∈ n.primeFactors
    · have hprime := Nat.prime_of_mem_primeFactors hp
      have hMf := hprime.factorization_pos_of_dvd hM ((hMfact p hprime).mpr (h p hp))
      have hpow : 2 ^ n.factorization p ≤ (p : ℕ) ^ n.factorization p :=
        Nat.pow_le_pow_left hprime.two_le _
      have hd := Nat.le_of_dvd hn (Nat.ordProj_dvd n p)
      have hh : 2 ^ n.factorization p ≤ 2 ^ k := hpow.trans (hd.trans hbound)
      have hfk : n.factorization p ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hh
      rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
      change n.factorization p ≤ k * M.factorization p
      exact hfk.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left k hMf)
    · have hz : n.factorization p = 0 := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
        exact not_not.mp hp
      simp only [hz, Nat.zero_le]
  · intro hd p hp
    obtain ⟨hprime, hpn, hn0⟩ := Nat.mem_primeFactors.mp hp
    exact (hMfact p hprime).mp (Nat.Prime.dvd_of_dvd_pow hprime (hpn.trans hd))

private lemma primorial_spec (p : ℕ) (hp : p.Prime) :
    p ∣ 200560490130 ↔ p ≤ 31 := by
  have hp' : p ∣ 200560490130 ↔ p ∈ (200560490130 : ℕ).primeFactors :=
    ⟨fun h => Nat.mem_primeFactors.mpr ⟨hp, h, by decide⟩, Nat.dvd_of_mem_primeFactors⟩
  rw [hp']
  simp only [← Nat.toFinset_factors, List.mem_toFinset, Nat.primeFactorsList_ofNat,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro h
    have h₂ := hp.two_le
    interval_cases p <;> norm_num at hp
    all_goals norm_num

private lemma test_iff_smooth (n : ℕ) (h₁ : 1 ≤ n) (h₂ : n ≤ 1000) :
    (∀ p ∈ (n).primeFactors, p ≤ 31) ↔
      decide (200560490130 ^ 10 % (n) = 0) = true := by
  rw [decide_eq_true_eq]
  apply smooth_iff_dvd _ (by decide) _ primorial_spec
  · omega
  · exact h₂.trans (by decide)

private def test (n : ℕ) : Bool := decide (200560490130 ^ 10 % (n) = 0)

set_option maxRecDepth 4096 in
private lemma checkedChunk_0 : countChunk test 1 250 = 164 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_1 : countChunk test 251 250 = 107 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_2 : countChunk test 501 250 = 88 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_3 : countChunk test 751 250 = 75 := rfl

attribute [local irreducible] countChunk

set_option maxRecDepth 4096 in
private lemma checkedTail_2 : countChunk test 501 500 = 163 := by
  have h := countChunk_add test 501 250 250
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_2 checkedChunk_3)

set_option maxRecDepth 4096 in
private lemma checkedTail_1 : countChunk test 251 750 = 270 := by
  have h := countChunk_add test 251 250 500
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_1 checkedTail_2)

set_option maxRecDepth 4096 in
private lemma checkedTail_0 : countChunk test 1 1000 = 434 := by
  have h := countChunk_add test 1 250 750
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_0 checkedTail_1)

private lemma certifiedCount : countChunk test 1 1000 = 434 := checkedTail_0

private lemma countSmooth : (((Finset.Icc 1 1000).filter
      (fun n => ∀ p ∈ (n).primeFactors, p ≤ 31)).card) = 434 := by
  have h : (Finset.Icc 1 1000).filter (fun n => ∀ p ∈ (n).primeFactors, p ≤ 31)
      = (Finset.Ico 1 (1 + 1000)).filter (fun n => test n = true) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hn⟩
      exact ⟨⟨h₁, by omega⟩, (test_iff_smooth n (by omega) h₂).mp hn⟩
    · rintro ⟨⟨h₁, h₂⟩, hn⟩
      exact ⟨⟨h₁, by omega⟩, (test_iff_smooth n (by omega) (by omega)).mpr hn⟩
  rw [h, ← countChunk_eq, certifiedCount]

private lemma countUsingPrimes : (((Finset.Icc 1 1000).filter
    (fun n => ∀ p ∈ (Finset.Icc 2 n).filter Nat.Prime, p ∣ n → p ≤ 31)).card) = 434 := by
  convert countSmooth using 2
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨h, ?_⟩
    intro p hp
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact hn p ⟨⟨hp'.two_le, Nat.le_of_dvd h.1 hd⟩, hp'⟩ hd
  · rintro ⟨h, hn⟩
    exact ⟨h, fun p hp hd => hn p (Nat.mem_primeFactors.mpr ⟨hp.2, hd, by omega⟩)⟩

theorem target_bound : target_pred (434/1000) := by
  unfold target_pred
  rw [countUsingPrimes]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
