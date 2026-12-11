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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b45-stormer-3smooth-consecutive-pairs-count-4/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Størmer Consecutive 3-Smooth Pair Count #{1 ≤ n ≤ 10,000 : n and n + 1 Are Both {2, 3}-Smooth} ≤ C (Exact 4) (`|{1 <= n <= 10000 : forall p | n*(n+1) prime, p <= 3}| <= C  (6 -> sharp 4: {(1,2),(2,3),(3,4),(8,9)})`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 1 10000).filter (fun n => ∀ p ∈ (n * (n + 1)).primeFactors, p ≤ 3)).card : ℕ) : ℝ) ≤ C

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
    p ∣ 6 ↔ p ≤ 3 := by
  have hp' : p ∣ 6 ↔ p ∈ (6 : ℕ).primeFactors :=
    ⟨fun h => Nat.mem_primeFactors.mpr ⟨hp, h, by decide⟩, Nat.dvd_of_mem_primeFactors⟩
  rw [hp']
  simp only [← Nat.toFinset_factors, List.mem_toFinset, Nat.primeFactorsList_ofNat,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    rcases h with rfl | rfl <;> decide
  · intro h
    have h₂ := hp.two_le
    interval_cases p <;> norm_num at hp
    all_goals norm_num

private lemma test_iff_smooth (n : ℕ) (h₁ : 1 ≤ n) (h₂ : n ≤ 10000) :
    (∀ p ∈ (n * (n + 1)).primeFactors, p ≤ 3) ↔
      decide (6 ^ 27 % (n * (n + 1)) = 0) = true := by
  rw [decide_eq_true_eq]
  apply smooth_iff_dvd _ (by decide) _ primorial_spec
  · exact Nat.mul_pos (by omega) (by omega)
  · exact (Nat.mul_le_mul (show n ≤ 10000 by omega) (show n + 1 ≤ 10001 by omega)).trans (by decide)

private def test (n : ℕ) : Bool := decide (6 ^ 27 % (n * (n + 1)) = 0)

set_option maxRecDepth 4096 in
private lemma checkedChunk_0 : countChunk test 1 250 = 4 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_1 : countChunk test 251 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_2 : countChunk test 501 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_3 : countChunk test 751 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_4 : countChunk test 1001 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_5 : countChunk test 1251 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_6 : countChunk test 1501 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_7 : countChunk test 1751 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_8 : countChunk test 2001 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_9 : countChunk test 2251 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_10 : countChunk test 2501 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_11 : countChunk test 2751 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_12 : countChunk test 3001 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_13 : countChunk test 3251 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_14 : countChunk test 3501 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_15 : countChunk test 3751 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_16 : countChunk test 4001 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_17 : countChunk test 4251 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_18 : countChunk test 4501 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_19 : countChunk test 4751 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_20 : countChunk test 5001 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_21 : countChunk test 5251 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_22 : countChunk test 5501 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_23 : countChunk test 5751 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_24 : countChunk test 6001 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_25 : countChunk test 6251 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_26 : countChunk test 6501 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_27 : countChunk test 6751 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_28 : countChunk test 7001 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_29 : countChunk test 7251 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_30 : countChunk test 7501 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_31 : countChunk test 7751 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_32 : countChunk test 8001 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_33 : countChunk test 8251 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_34 : countChunk test 8501 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_35 : countChunk test 8751 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_36 : countChunk test 9001 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_37 : countChunk test 9251 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_38 : countChunk test 9501 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_39 : countChunk test 9751 250 = 0 := rfl

attribute [local irreducible] countChunk

set_option maxRecDepth 4096 in
private lemma checkedTail_38 : countChunk test 9501 500 = 0 := by
  have h := countChunk_add test 9501 250 250
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_38 checkedChunk_39)

set_option maxRecDepth 4096 in
private lemma checkedTail_37 : countChunk test 9251 750 = 0 := by
  have h := countChunk_add test 9251 250 500
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_37 checkedTail_38)

set_option maxRecDepth 4096 in
private lemma checkedTail_36 : countChunk test 9001 1000 = 0 := by
  have h := countChunk_add test 9001 250 750
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_36 checkedTail_37)

set_option maxRecDepth 4096 in
private lemma checkedTail_35 : countChunk test 8751 1250 = 0 := by
  have h := countChunk_add test 8751 250 1000
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_35 checkedTail_36)

set_option maxRecDepth 4096 in
private lemma checkedTail_34 : countChunk test 8501 1500 = 0 := by
  have h := countChunk_add test 8501 250 1250
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_34 checkedTail_35)

set_option maxRecDepth 4096 in
private lemma checkedTail_33 : countChunk test 8251 1750 = 0 := by
  have h := countChunk_add test 8251 250 1500
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_33 checkedTail_34)

set_option maxRecDepth 4096 in
private lemma checkedTail_32 : countChunk test 8001 2000 = 0 := by
  have h := countChunk_add test 8001 250 1750
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_32 checkedTail_33)

set_option maxRecDepth 4096 in
private lemma checkedTail_31 : countChunk test 7751 2250 = 0 := by
  have h := countChunk_add test 7751 250 2000
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_31 checkedTail_32)

set_option maxRecDepth 4096 in
private lemma checkedTail_30 : countChunk test 7501 2500 = 0 := by
  have h := countChunk_add test 7501 250 2250
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_30 checkedTail_31)

set_option maxRecDepth 4096 in
private lemma checkedTail_29 : countChunk test 7251 2750 = 0 := by
  have h := countChunk_add test 7251 250 2500
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_29 checkedTail_30)

set_option maxRecDepth 4096 in
private lemma checkedTail_28 : countChunk test 7001 3000 = 0 := by
  have h := countChunk_add test 7001 250 2750
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_28 checkedTail_29)

set_option maxRecDepth 4096 in
private lemma checkedTail_27 : countChunk test 6751 3250 = 0 := by
  have h := countChunk_add test 6751 250 3000
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_27 checkedTail_28)

set_option maxRecDepth 4096 in
private lemma checkedTail_26 : countChunk test 6501 3500 = 0 := by
  have h := countChunk_add test 6501 250 3250
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_26 checkedTail_27)

set_option maxRecDepth 4096 in
private lemma checkedTail_25 : countChunk test 6251 3750 = 0 := by
  have h := countChunk_add test 6251 250 3500
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_25 checkedTail_26)

set_option maxRecDepth 4096 in
private lemma checkedTail_24 : countChunk test 6001 4000 = 0 := by
  have h := countChunk_add test 6001 250 3750
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_24 checkedTail_25)

set_option maxRecDepth 4096 in
private lemma checkedTail_23 : countChunk test 5751 4250 = 0 := by
  have h := countChunk_add test 5751 250 4000
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_23 checkedTail_24)

set_option maxRecDepth 4096 in
private lemma checkedTail_22 : countChunk test 5501 4500 = 0 := by
  have h := countChunk_add test 5501 250 4250
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_22 checkedTail_23)

set_option maxRecDepth 4096 in
private lemma checkedTail_21 : countChunk test 5251 4750 = 0 := by
  have h := countChunk_add test 5251 250 4500
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_21 checkedTail_22)

set_option maxRecDepth 4096 in
private lemma checkedTail_20 : countChunk test 5001 5000 = 0 := by
  have h := countChunk_add test 5001 250 4750
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_20 checkedTail_21)

set_option maxRecDepth 4096 in
private lemma checkedTail_19 : countChunk test 4751 5250 = 0 := by
  have h := countChunk_add test 4751 250 5000
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_19 checkedTail_20)

set_option maxRecDepth 4096 in
private lemma checkedTail_18 : countChunk test 4501 5500 = 0 := by
  have h := countChunk_add test 4501 250 5250
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_18 checkedTail_19)

set_option maxRecDepth 4096 in
private lemma checkedTail_17 : countChunk test 4251 5750 = 0 := by
  have h := countChunk_add test 4251 250 5500
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_17 checkedTail_18)

set_option maxRecDepth 4096 in
private lemma checkedTail_16 : countChunk test 4001 6000 = 0 := by
  have h := countChunk_add test 4001 250 5750
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_16 checkedTail_17)

set_option maxRecDepth 4096 in
private lemma checkedTail_15 : countChunk test 3751 6250 = 0 := by
  have h := countChunk_add test 3751 250 6000
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_15 checkedTail_16)

set_option maxRecDepth 4096 in
private lemma checkedTail_14 : countChunk test 3501 6500 = 0 := by
  have h := countChunk_add test 3501 250 6250
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_14 checkedTail_15)

set_option maxRecDepth 4096 in
private lemma checkedTail_13 : countChunk test 3251 6750 = 0 := by
  have h := countChunk_add test 3251 250 6500
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_13 checkedTail_14)

set_option maxRecDepth 4096 in
private lemma checkedTail_12 : countChunk test 3001 7000 = 0 := by
  have h := countChunk_add test 3001 250 6750
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_12 checkedTail_13)

set_option maxRecDepth 4096 in
private lemma checkedTail_11 : countChunk test 2751 7250 = 0 := by
  have h := countChunk_add test 2751 250 7000
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_11 checkedTail_12)

set_option maxRecDepth 4096 in
private lemma checkedTail_10 : countChunk test 2501 7500 = 0 := by
  have h := countChunk_add test 2501 250 7250
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_10 checkedTail_11)

set_option maxRecDepth 4096 in
private lemma checkedTail_9 : countChunk test 2251 7750 = 0 := by
  have h := countChunk_add test 2251 250 7500
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_9 checkedTail_10)

set_option maxRecDepth 4096 in
private lemma checkedTail_8 : countChunk test 2001 8000 = 0 := by
  have h := countChunk_add test 2001 250 7750
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_8 checkedTail_9)

set_option maxRecDepth 4096 in
private lemma checkedTail_7 : countChunk test 1751 8250 = 0 := by
  have h := countChunk_add test 1751 250 8000
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_7 checkedTail_8)

set_option maxRecDepth 4096 in
private lemma checkedTail_6 : countChunk test 1501 8500 = 0 := by
  have h := countChunk_add test 1501 250 8250
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_6 checkedTail_7)

set_option maxRecDepth 4096 in
private lemma checkedTail_5 : countChunk test 1251 8750 = 0 := by
  have h := countChunk_add test 1251 250 8500
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_5 checkedTail_6)

set_option maxRecDepth 4096 in
private lemma checkedTail_4 : countChunk test 1001 9000 = 0 := by
  have h := countChunk_add test 1001 250 8750
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_4 checkedTail_5)

set_option maxRecDepth 4096 in
private lemma checkedTail_3 : countChunk test 751 9250 = 0 := by
  have h := countChunk_add test 751 250 9000
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_3 checkedTail_4)

set_option maxRecDepth 4096 in
private lemma checkedTail_2 : countChunk test 501 9500 = 0 := by
  have h := countChunk_add test 501 250 9250
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_2 checkedTail_3)

set_option maxRecDepth 4096 in
private lemma checkedTail_1 : countChunk test 251 9750 = 0 := by
  have h := countChunk_add test 251 250 9500
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_1 checkedTail_2)

set_option maxRecDepth 4096 in
private lemma checkedTail_0 : countChunk test 1 10000 = 4 := by
  have h := countChunk_add test 1 250 9750
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_0 checkedTail_1)

private lemma certifiedCount : countChunk test 1 10000 = 4 := checkedTail_0

private lemma countSmooth : (((Finset.Icc 1 10000).filter
      (fun n => ∀ p ∈ (n * (n + 1)).primeFactors, p ≤ 3)).card) = 4 := by
  have h : (Finset.Icc 1 10000).filter (fun n => ∀ p ∈ (n * (n + 1)).primeFactors, p ≤ 3)
      = (Finset.Ico 1 (1 + 10000)).filter (fun n => test n = true) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hn⟩
      exact ⟨⟨h₁, by omega⟩, (test_iff_smooth n (by omega) h₂).mp hn⟩
    · rintro ⟨⟨h₁, h₂⟩, hn⟩
      exact ⟨⟨h₁, by omega⟩, (test_iff_smooth n (by omega) (by omega)).mpr hn⟩
  rw [h, ← countChunk_eq, certifiedCount]

theorem target_bound : target_pred (4) := by
  unfold target_pred
  rw [countSmooth]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
