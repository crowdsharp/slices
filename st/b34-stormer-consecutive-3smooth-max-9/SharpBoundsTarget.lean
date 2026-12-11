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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b34-stormer-consecutive-3smooth-max-9/ (exclude .lake/) -/


namespace SharpBounds

/-- Størmer (1897) Largest Integer n ≥ 2 Such That Both n − 1 and n Are 3-Smooth ({2, 3}-Power Products) (`max {n >= 2 : (forall p | (n-1), p <= 3) and (forall p | n, p <= 3)} = C = 9`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ n : ℕ, 2 ≤ n → n ≤ 10000 → (C < (n : ℝ)) → ¬ ((∀ p ∈ (n - 1).primeFactors, p ≤ 3) ∧ (∀ p ∈ n.primeFactors, p ≤ 3))) ∧ ∃ n : ℕ, 2 ≤ n ∧ (n : ℝ) ≤ C ∧ (∀ p ∈ (n - 1).primeFactors, p ≤ 3) ∧ (∀ p ∈ n.primeFactors, p ≤ 3)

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

private lemma test_iff_smooth (n : ℕ) (h₁ : 2 ≤ n) (h₂ : n ≤ 10000) :
    (∀ p ∈ ((n - 1) * n).primeFactors, p ≤ 3) ↔
      decide (6 ^ 27 % ((n - 1) * n) = 0) = true := by
  rw [decide_eq_true_eq]
  apply smooth_iff_dvd _ (by decide) _ primorial_spec
  · exact Nat.mul_pos (by omega) (by omega)
  · exact (Nat.mul_le_mul (show n - 1 ≤ 10000 by omega) (show n ≤ 10001 by omega)).trans (by decide)

private def test (n : ℕ) : Bool := decide (6 ^ 27 % ((n - 1) * n) = 0)

set_option maxRecDepth 4096 in
private lemma checkedChunk_0 : countChunk test 10 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_1 : countChunk test 260 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_2 : countChunk test 510 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_3 : countChunk test 760 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_4 : countChunk test 1010 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_5 : countChunk test 1260 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_6 : countChunk test 1510 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_7 : countChunk test 1760 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_8 : countChunk test 2010 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_9 : countChunk test 2260 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_10 : countChunk test 2510 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_11 : countChunk test 2760 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_12 : countChunk test 3010 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_13 : countChunk test 3260 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_14 : countChunk test 3510 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_15 : countChunk test 3760 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_16 : countChunk test 4010 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_17 : countChunk test 4260 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_18 : countChunk test 4510 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_19 : countChunk test 4760 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_20 : countChunk test 5010 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_21 : countChunk test 5260 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_22 : countChunk test 5510 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_23 : countChunk test 5760 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_24 : countChunk test 6010 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_25 : countChunk test 6260 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_26 : countChunk test 6510 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_27 : countChunk test 6760 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_28 : countChunk test 7010 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_29 : countChunk test 7260 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_30 : countChunk test 7510 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_31 : countChunk test 7760 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_32 : countChunk test 8010 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_33 : countChunk test 8260 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_34 : countChunk test 8510 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_35 : countChunk test 8760 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_36 : countChunk test 9010 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_37 : countChunk test 9260 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_38 : countChunk test 9510 250 = 0 := rfl

set_option maxRecDepth 4096 in
private lemma checkedChunk_39 : countChunk test 9760 241 = 0 := rfl

attribute [local irreducible] countChunk

set_option maxRecDepth 4096 in
private lemma checkedTail_38 : countChunk test 9510 491 = 0 := by
  have h := countChunk_add test 9510 250 241
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_38 checkedChunk_39)

set_option maxRecDepth 4096 in
private lemma checkedTail_37 : countChunk test 9260 741 = 0 := by
  have h := countChunk_add test 9260 250 491
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_37 checkedTail_38)

set_option maxRecDepth 4096 in
private lemma checkedTail_36 : countChunk test 9010 991 = 0 := by
  have h := countChunk_add test 9010 250 741
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_36 checkedTail_37)

set_option maxRecDepth 4096 in
private lemma checkedTail_35 : countChunk test 8760 1241 = 0 := by
  have h := countChunk_add test 8760 250 991
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_35 checkedTail_36)

set_option maxRecDepth 4096 in
private lemma checkedTail_34 : countChunk test 8510 1491 = 0 := by
  have h := countChunk_add test 8510 250 1241
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_34 checkedTail_35)

set_option maxRecDepth 4096 in
private lemma checkedTail_33 : countChunk test 8260 1741 = 0 := by
  have h := countChunk_add test 8260 250 1491
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_33 checkedTail_34)

set_option maxRecDepth 4096 in
private lemma checkedTail_32 : countChunk test 8010 1991 = 0 := by
  have h := countChunk_add test 8010 250 1741
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_32 checkedTail_33)

set_option maxRecDepth 4096 in
private lemma checkedTail_31 : countChunk test 7760 2241 = 0 := by
  have h := countChunk_add test 7760 250 1991
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_31 checkedTail_32)

set_option maxRecDepth 4096 in
private lemma checkedTail_30 : countChunk test 7510 2491 = 0 := by
  have h := countChunk_add test 7510 250 2241
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_30 checkedTail_31)

set_option maxRecDepth 4096 in
private lemma checkedTail_29 : countChunk test 7260 2741 = 0 := by
  have h := countChunk_add test 7260 250 2491
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_29 checkedTail_30)

set_option maxRecDepth 4096 in
private lemma checkedTail_28 : countChunk test 7010 2991 = 0 := by
  have h := countChunk_add test 7010 250 2741
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_28 checkedTail_29)

set_option maxRecDepth 4096 in
private lemma checkedTail_27 : countChunk test 6760 3241 = 0 := by
  have h := countChunk_add test 6760 250 2991
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_27 checkedTail_28)

set_option maxRecDepth 4096 in
private lemma checkedTail_26 : countChunk test 6510 3491 = 0 := by
  have h := countChunk_add test 6510 250 3241
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_26 checkedTail_27)

set_option maxRecDepth 4096 in
private lemma checkedTail_25 : countChunk test 6260 3741 = 0 := by
  have h := countChunk_add test 6260 250 3491
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_25 checkedTail_26)

set_option maxRecDepth 4096 in
private lemma checkedTail_24 : countChunk test 6010 3991 = 0 := by
  have h := countChunk_add test 6010 250 3741
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_24 checkedTail_25)

set_option maxRecDepth 4096 in
private lemma checkedTail_23 : countChunk test 5760 4241 = 0 := by
  have h := countChunk_add test 5760 250 3991
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_23 checkedTail_24)

set_option maxRecDepth 4096 in
private lemma checkedTail_22 : countChunk test 5510 4491 = 0 := by
  have h := countChunk_add test 5510 250 4241
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_22 checkedTail_23)

set_option maxRecDepth 4096 in
private lemma checkedTail_21 : countChunk test 5260 4741 = 0 := by
  have h := countChunk_add test 5260 250 4491
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_21 checkedTail_22)

set_option maxRecDepth 4096 in
private lemma checkedTail_20 : countChunk test 5010 4991 = 0 := by
  have h := countChunk_add test 5010 250 4741
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_20 checkedTail_21)

set_option maxRecDepth 4096 in
private lemma checkedTail_19 : countChunk test 4760 5241 = 0 := by
  have h := countChunk_add test 4760 250 4991
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_19 checkedTail_20)

set_option maxRecDepth 4096 in
private lemma checkedTail_18 : countChunk test 4510 5491 = 0 := by
  have h := countChunk_add test 4510 250 5241
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_18 checkedTail_19)

set_option maxRecDepth 4096 in
private lemma checkedTail_17 : countChunk test 4260 5741 = 0 := by
  have h := countChunk_add test 4260 250 5491
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_17 checkedTail_18)

set_option maxRecDepth 4096 in
private lemma checkedTail_16 : countChunk test 4010 5991 = 0 := by
  have h := countChunk_add test 4010 250 5741
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_16 checkedTail_17)

set_option maxRecDepth 4096 in
private lemma checkedTail_15 : countChunk test 3760 6241 = 0 := by
  have h := countChunk_add test 3760 250 5991
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_15 checkedTail_16)

set_option maxRecDepth 4096 in
private lemma checkedTail_14 : countChunk test 3510 6491 = 0 := by
  have h := countChunk_add test 3510 250 6241
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_14 checkedTail_15)

set_option maxRecDepth 4096 in
private lemma checkedTail_13 : countChunk test 3260 6741 = 0 := by
  have h := countChunk_add test 3260 250 6491
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_13 checkedTail_14)

set_option maxRecDepth 4096 in
private lemma checkedTail_12 : countChunk test 3010 6991 = 0 := by
  have h := countChunk_add test 3010 250 6741
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_12 checkedTail_13)

set_option maxRecDepth 4096 in
private lemma checkedTail_11 : countChunk test 2760 7241 = 0 := by
  have h := countChunk_add test 2760 250 6991
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_11 checkedTail_12)

set_option maxRecDepth 4096 in
private lemma checkedTail_10 : countChunk test 2510 7491 = 0 := by
  have h := countChunk_add test 2510 250 7241
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_10 checkedTail_11)

set_option maxRecDepth 4096 in
private lemma checkedTail_9 : countChunk test 2260 7741 = 0 := by
  have h := countChunk_add test 2260 250 7491
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_9 checkedTail_10)

set_option maxRecDepth 4096 in
private lemma checkedTail_8 : countChunk test 2010 7991 = 0 := by
  have h := countChunk_add test 2010 250 7741
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_8 checkedTail_9)

set_option maxRecDepth 4096 in
private lemma checkedTail_7 : countChunk test 1760 8241 = 0 := by
  have h := countChunk_add test 1760 250 7991
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_7 checkedTail_8)

set_option maxRecDepth 4096 in
private lemma checkedTail_6 : countChunk test 1510 8491 = 0 := by
  have h := countChunk_add test 1510 250 8241
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_6 checkedTail_7)

set_option maxRecDepth 4096 in
private lemma checkedTail_5 : countChunk test 1260 8741 = 0 := by
  have h := countChunk_add test 1260 250 8491
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_5 checkedTail_6)

set_option maxRecDepth 4096 in
private lemma checkedTail_4 : countChunk test 1010 8991 = 0 := by
  have h := countChunk_add test 1010 250 8741
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_4 checkedTail_5)

set_option maxRecDepth 4096 in
private lemma checkedTail_3 : countChunk test 760 9241 = 0 := by
  have h := countChunk_add test 760 250 8991
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_3 checkedTail_4)

set_option maxRecDepth 4096 in
private lemma checkedTail_2 : countChunk test 510 9491 = 0 := by
  have h := countChunk_add test 510 250 9241
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_2 checkedTail_3)

set_option maxRecDepth 4096 in
private lemma checkedTail_1 : countChunk test 260 9741 = 0 := by
  have h := countChunk_add test 260 250 9491
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_1 checkedTail_2)

set_option maxRecDepth 4096 in
private lemma checkedTail_0 : countChunk test 10 9991 = 0 := by
  have h := countChunk_add test 10 250 9741
  simp only [Nat.reduceAdd] at h
  exact h.trans (congrArg₂ Nat.add checkedChunk_0 checkedTail_1)

private lemma certifiedCount : countChunk test 10 9991 = 0 := checkedTail_0

private lemma countSmooth : (((Finset.Icc 10 10000).filter
      (fun n => ∀ p ∈ ((n - 1) * n).primeFactors, p ≤ 3)).card) = 0 := by
  have h : (Finset.Icc 10 10000).filter (fun n => ∀ p ∈ ((n - 1) * n).primeFactors, p ≤ 3)
      = (Finset.Ico 10 (10 + 9991)).filter (fun n => test n = true) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hn⟩
      exact ⟨⟨h₁, by omega⟩, (test_iff_smooth n (by omega) h₂).mp hn⟩
    · rintro ⟨⟨h₁, h₂⟩, hn⟩
      exact ⟨⟨h₁, by omega⟩, (test_iff_smooth n (by omega) (by omega)).mpr hn⟩
  rw [h, ← countChunk_eq, certifiedCount]

theorem target_bound : target_pred (9) := by
  refine ⟨?_, 9, by decide, by norm_num, ?_, ?_⟩
  · intro n h₂ hmax hn hs
    have hcard : (((Finset.Icc 10 10000).filter
        (fun i => ∀ p ∈ ((i - 1) * i).primeFactors, p ≤ 3)).card) = 0 := countSmooth
    have hn' : 10 ≤ n := by exact_mod_cast hn
    have hsmooth : ∀ p ∈ ((n - 1) * n).primeFactors, p ≤ 3 := by
      rw [Nat.primeFactors_mul (by omega) (by omega)]
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact hs.1 p hp
      · exact hs.2 p hp
    have hmem : n ∈ (Finset.Icc 10 10000).filter (fun i => ∀ p ∈ ((i - 1) * i).primeFactors, p ≤ 3) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn', hmax⟩, hsmooth⟩
    exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨n, hmem⟩)) hcard
  · norm_num [← Nat.toFinset_factors, List.mem_toFinset, Nat.primeFactorsList_ofNat,
      List.mem_cons, List.not_mem_nil, or_imp, forall_and, forall_eq]
  · norm_num [← Nat.toFinset_factors, List.mem_toFinset, Nat.primeFactorsList_ofNat,
      List.mem_cons, List.not_mem_nil, or_imp, forall_and, forall_eq]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
