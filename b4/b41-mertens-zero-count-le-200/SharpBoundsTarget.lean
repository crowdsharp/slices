/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/me/b41-mertens-zero-count-le-200/ (exclude .lake/) -/

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Count of Sign-Change Zeros #{1 ≤ n ≤ 200 : M(n) = ∑_{k=1}^n μ(k) = 0} ≥ C (`|{1 <= n <= 200 : sum_{k=1..n} mu(k) = 0}| >= C  (10 -> sharp 15)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 200).filter (fun n => ((Finset.Icc 1 n).sum (fun k => ArithmeticFunction.moebius k)) = 0)).card : ℕ) : ℝ)

private def muFast : ℕ → ℕ → ℤ
  | 0, n => if n = 1 then 1 else 0
  | fuel + 1, n =>
    if n = 1 then 1 else
      let p := n.minFac
      let q := n / p
      if p ∣ q then 0 else -muFast fuel q

private theorem muFast_eq (fuel n : ℕ) (hn : 0 < n) (hb : n ≤ 2^fuel) :
    muFast fuel n = ArithmeticFunction.moebius n := by
  induction fuel generalizing n with
  | zero =>
    have h : n = 1 := by simp at hb; omega
    subst n
    simp [muFast, ArithmeticFunction.moebius_apply_one]
  | succ fuel ih =>
    by_cases h : n = 1
    · subst n
      simp [muFast, ArithmeticFunction.moebius_apply_one]
    · let p := n.minFac
      let q := n / p
      have hp : p.Prime := Nat.minFac_prime h
      have hpd : p ∣ n := Nat.minFac_dvd n
      have hmul : p * q = n := Nat.mul_div_cancel' hpd
      have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hn hpd) hp.pos
      have hqle : q ≤ 2^fuel := by
        apply Nat.le_of_mul_le_mul_left _ hp.pos
        rw [hmul]
        exact hb.trans (by rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hp.two_le)
      rw [muFast, if_neg h]
      change (if p ∣ q then 0 else -muFast fuel q) = ArithmeticFunction.moebius n
      by_cases hpq : p ∣ q
      · apply Eq.trans (if_pos hpq)
        symm
        apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
        intro hsq
        exact Nat.squarefree_iff_prime_squarefree.mp hsq p hp
          (hmul ▸ Nat.mul_dvd_mul_left p hpq)
      · rw [if_neg hpq, ih q hq hqle]
        calc
          _ = ArithmeticFunction.moebius p * ArithmeticFunction.moebius q := by
            rw [ArithmeticFunction.moebius_apply_prime hp, neg_one_mul]
          _ = ArithmeticFunction.moebius (p*q) :=
            (ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hpq)).symm
          _ = _ := by rw [hmul]

private def prefixM : ℕ → ℤ
  | 0 => 0
  | n + 1 => prefixM n + muFast 10 (n+1)

private theorem prefix_eq (n : ℕ) (hn : n ≤ 1024) :
    prefixM n = ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k := by
  induction n with
  | zero => simp [prefixM]
  | succ n ih =>
    have hset : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [prefixM, ih (by omega), muFast_eq 10 (n+1) (by omega) (by simpa using hn), hset,
      Finset.sum_insert (by simp)]
    exact add_comm _ _




private def zeros : ℕ → ℕ
  | 0 => 0
  | n+1 => zeros n + if prefixM (n+1) = 0 then 1 else 0

private theorem zeros_card (n : ℕ) :
    zeros n = ((Finset.Icc 1 n).filter (fun k => prefixM k = 0)).card := by
  induction n with
  | zero => simp [zeros]
  | succ n ih =>
    have hset : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [zeros, ih, hset]
    by_cases h : prefixM (n+1) = 0
    · rw [if_pos h, Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem]
      simp
    · rw [if_neg h, Finset.filter_insert, if_neg h, add_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem target_bound : target_pred 15 := by
  have h : zeros 200 = 15 := by decide +kernel
  have he : ((Finset.Icc 1 200).filter (fun k => prefixM k = 0)).card = 15 := (zeros_card 200).symm.trans h
  unfold target_pred
  have hs : (Finset.Icc 1 200).filter (fun k => (∑ j ∈ Finset.Icc 1 k, ArithmeticFunction.moebius j) = 0) =
      (Finset.Icc 1 200).filter (fun k => prefixM k = 0) := by
    apply Finset.filter_congr
    intro k hk
    have hkle := (Finset.mem_Icc.mp hk).2
    rw [prefix_eq k (by omega)]
  rw [hs, he]
  norm_num

#print axioms target_bound

end SharpBounds
