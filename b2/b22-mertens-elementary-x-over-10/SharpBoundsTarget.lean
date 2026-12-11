/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B22MertensElementaryXOver10Bound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B22MertensElementaryXOver10Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/me/b22-mertens-elementary-x-over-10/ (exclude .lake/) -/

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for all `n ≥ 40`, the Mertens function `M(n) = ∑_{k=1}^n μ(k)`
    satisfies `|M(n)| ≤ C * n` (elementary mod-6 wheel gives `C = 1/3`, tighter wheels `< 1/10`). -/
def B22MertensElementaryXOver10Bound (C : ℝ) : Prop :=
  ∀ n : ℕ, 40 ≤ n →
    |(∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ))| ≤ C * (n : ℝ)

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


private def scanBounds (check : ℕ → ℤ → Bool) (n : ℕ) (v : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 => check n v && scanBounds check (n+1) (v + muFast 10 (n+1)) k

private theorem scanBounds_sound (check : ℕ → ℤ → Bool) (start k n : ℕ)
    (hn : start ≤ n) (he : n < start + k)
    (h : scanBounds check start (prefixM start) k = true) : check n (prefixM n) = true := by
  induction k generalizing start with
  | zero => omega
  | succ k ih =>
    have h' : check start (prefixM start) = true ∧
        scanBounds check (start+1) (prefixM (start+1)) k = true := by
      simpa only [scanBounds, Bool.and_eq_true, prefixM] using h
    by_cases hs : n = start
    · simpa only [hs] using h'.1
    · exact ih (start+1) (by omega) (by omega) h'.2

private def wheelSum (B : ℕ → Prop) [DecidablePred B] (n : ℕ) : ℤ :=
  ∑ k ∈ (Finset.Icc 1 n).filter B, ArithmeticFunction.moebius k

private theorem mobius_prime_mul (p k : ℕ) (hp : p.Prime) :
    ArithmeticFunction.moebius (p * k) =
      if p ∣ k then 0 else -ArithmeticFunction.moebius k := by
  by_cases h : p ∣ k
  · rw [if_pos h]
    apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    intro hs
    exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (Nat.mul_dvd_mul_left p h)
  · rw [if_neg h, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (hp.coprime_iff_not_dvd.mpr h), ArithmeticFunction.moebius_apply_prime hp, neg_one_mul]

private theorem wheel_split (B : ℕ → Prop) [DecidablePred B] (n p : ℕ)
    (hp : p.Prime) (hB : ∀ k, B (p*k) ↔ B k) :
    wheelSum B n = wheelSum (fun k => B k ∧ ¬ p ∣ k) n - wheelSum (fun k => B k ∧ ¬ p ∣ k) (n/p) := by
  let S := (Finset.Icc 1 n).filter B
  let T := (Finset.Icc 1 (n/p)).filter B
  have hmap : S.filter (fun k => p ∣ k) = T.image (p * ·) := by
    ext k
    simp only [S, T, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, hB'⟩, ⟨m, rfl⟩⟩
      exact ⟨m, ⟨⟨by by_contra! h; simp [show m = 0 by omega] at h₁,
        (Nat.le_div_iff_mul_le hp.pos).2 (by simpa [Nat.mul_comm] using h₂)⟩,
        (hB m).1 hB'⟩, rfl⟩
    · rintro ⟨m, ⟨⟨h₁, h₂⟩, hBm⟩, rfl⟩
      exact ⟨⟨⟨Nat.succ_le_of_lt (Nat.mul_pos hp.pos (by omega)),
        by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).1 h₂⟩, (hB m).2 hBm⟩, dvd_mul_right p m⟩
  have hinj : Function.Injective (fun k : ℕ => p*k) := fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h
  have hs : (∑ k ∈ S.filter (fun k => p ∣ k), ArithmeticFunction.moebius k) =
      -wheelSum (fun k => B k ∧ ¬ p ∣ k) (n/p) := by
    rw [hmap, Finset.sum_image hinj.injOn]
    simp_rw [mobius_prime_mul p _ hp]
    unfold wheelSum
    have he : (Finset.Icc 1 (n / p)).filter (fun k => B k ∧ ¬ p ∣ k) =
        T.filter (fun k => ¬ p ∣ k) := by
      ext k
      simp [T, and_assoc]
    rw [he, ← Finset.sum_neg_distrib]
    simp only [Finset.sum_filter, T]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hBk : B k <;> by_cases h : p ∣ k <;> simp [hBk, h]
  have hnot : S.filter (fun k => ¬ p ∣ k) = (Finset.Icc 1 n).filter (fun k => B k ∧ ¬ p ∣ k) := by
    ext k
    simp [S, and_assoc]
  have hsum := Finset.sum_filter_add_sum_filter_not S (fun k => p ∣ k) (fun k => ArithmeticFunction.moebius k)
  rw [hs, hnot] at hsum
  exact hsum.symm.trans (by simp [wheelSum, sub_eq_add_neg, add_comm])

private abbrev good (k : ℕ) : Prop := ¬ 2 ∣ k ∧ ¬ 3 ∣ k

private theorem wheelM (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k) =
      wheelSum good n - wheelSum good (n/2) - (wheelSum good (n/3) - wheelSum good (n/6)) := by
  have h₂ := wheel_split (fun _ => True) n 2 Nat.prime_two (fun _ => Iff.rfl)
  have h₃ (m : ℕ) := wheel_split (fun k => ¬ 2 ∣ k) m 3 Nat.prime_three (fun k => by simp [Nat.prime_two.dvd_mul])
  simp only [wheelSum, Finset.filter_true, true_and] at h₂
  have h := h₂
  change _ = wheelSum (fun k => ¬ 2 ∣ k) n - wheelSum (fun k => ¬ 2 ∣ k) (n/2) at h
  rw [h, h₃ n, h₃ (n/2)]
  simp only [Nat.div_div_eq_div_mul]
  unfold good
  ring

private theorem wheel_diff (a b : ℕ) (h : a ≤ b) :
    wheelSum good b - wheelSum good a =
      ∑ k ∈ (Finset.Ioc a b).filter good, ArithmeticFunction.moebius k := by
  let f (k : ℕ) := if good k then ArithmeticFunction.moebius k else 0
  have hs := Finset.sum_Ioc_consecutive (f := f) (show 0 ≤ a by omega) h
  rw [← Finset.Icc_add_one_left_eq_Ioc, ← Finset.Icc_add_one_left_eq_Ioc (a:=0), zero_add] at hs
  simp only [f, ← Finset.sum_filter] at hs
  have hh : (∑ k ∈ (Finset.Icc 1 a).filter good, ArithmeticFunction.moebius k) +
      (∑ k ∈ (Finset.Ioc a b).filter good, ArithmeticFunction.moebius k) = wheelSum good b := by
    simpa [wheelSum, ← Finset.Icc_add_one_left_eq_Ioc (a:=0)] using hs
  exact (sub_eq_iff_eq_add).2 (by simpa [wheelSum, add_comm] using hh.symm)

private theorem good_card (a b : ℕ) (hab : a ≤ b) :
    3 * ((Finset.Ioc a b).filter good).card ≤ b - a + 5 := by
  let rank (k : ℕ) := 2*(k/6) + if k%6=1 then 0 else 1
  have hrem (k : ℕ) (hk : good k) : k%6=1 ∨ k%6=5 := by
    have h2 : k%2 ≠ 0 := fun h => hk.1 (Nat.dvd_of_mod_eq_zero h)
    have h3 : k%3 ≠ 0 := fun h => hk.2 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hr (k : ℕ) (hk : good k) : 3*rank k+1 ≤ k ∧ k ≤ 3*rank k+2 := by
    rcases hrem k hk with h | h <;> simp [rank, h] <;> omega
  have hmap : ((Finset.Ioc a b).filter good).card ≤ (Finset.Icc (a/3) (b/3)).card := by
    apply Finset.card_le_card_of_injOn rank
    · intro k hk
      obtain ⟨hkb, hkgood⟩ := Finset.mem_filter.mp hk
      obtain ⟨hka, hkb⟩ := Finset.mem_Ioc.mp hkb
      have hd := hr k hkgood
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k hk l hl he
      have hkg := (Finset.mem_filter.mp hk).2
      have hlg := (Finset.mem_filter.mp hl).2
      rcases hrem k hkg with hx | hx <;> rcases hrem l hlg with hy | hy
      all_goals simp [rank, hx, hy] at he; omega
  rw [Nat.card_Icc] at hmap
  omega

private theorem wheel_bound (n : ℕ) :
    9 * |∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k| ≤ 2*(n : ℤ) + 34 := by
  rw [wheelM n, wheel_diff (n/2) n (by omega), wheel_diff (n/6) (n/3) (by omega)]
  have hb (a b : ℕ) : |∑ k ∈ (Finset.Ioc a b).filter good, ArithmeticFunction.moebius k| ≤
      (((Finset.Ioc a b).filter good).card : ℤ) := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun _ _ => ArithmeticFunction.abs_moebius_le_one)).trans_eq (by simp))
  have h₁ := (abs_sub _ _).trans (add_le_add (hb (n/2) n) (hb (n/6) (n/3)))
  have h₂ := good_card (n/2) n (by omega)
  have h₃ := good_card (n/6) (n/3) (by omega)
  omega

private def testLinear (n : ℕ) (v : ℤ) : Bool := decide ((100 : ℤ) * |v| ≤ 23 * (n : ℤ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem target_bound : B22MertensElementaryXOver10Bound (23/100) := by
  intro n hn
  rw [← Int.cast_sum]
  by_cases hlarge : 500 ≤ n
  · have hh := wheel_bound n
    have hh' := (Int.cast_le (R := ℝ)).2 hh
    push_cast at hh' ⊢
    have hh₀ : (500 : ℝ) ≤ n := by exact_mod_cast hlarge
    linarith only [hh', hh₀]
  · have cert : scanBounds testLinear 40 (prefixM 40) 460 = true := by decide +kernel
    have hc := scanBounds_sound testLinear 40 460 n hn (by omega) cert
    have ht : (100 : ℤ) * |prefixM n| ≤ 23 * (n : ℤ) := of_decide_eq_true hc
    have hr : (100 : ℝ) * |(prefixM n : ℝ)| ≤ 23 * (n : ℝ) := by exact_mod_cast ht
    rw [← prefix_eq n (by omega)]
    linarith only [hr]

set_option maxRecDepth 8192 in
theorem coefficient_floor (C : ℝ) (h : B22MertensElementaryXOver10Bound C) : (3/43 : ℝ) ≤ C := by
  have hv : |prefixM 43| = 3 := by decide +kernel
  have hh := h 43 (by norm_num)
  rw [← Int.cast_sum, ← prefix_eq 43 (by norm_num), ← Int.cast_abs, hv] at hh
  norm_num at hh
  linarith only [hh]

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
