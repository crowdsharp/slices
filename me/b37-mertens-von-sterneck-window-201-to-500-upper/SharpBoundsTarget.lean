/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/me/b37-mertens-von-sterneck-window-201-to-500-upper/ (exclude .lake/) -/

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

open Classical

namespace SharpBounds

/-- Von Sterneck Mertens Ratio max_{201≤N≤500} |M(N)| / √N ≤ C (Strictly Below 1/2) (`max_{201 <= N <= 500} |sum_{n=1}^N mu(n)| / sqrt(N) <= C  (7 / sqrt(201) = 0.493742... < 1/2)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ N : ℕ, 201 ≤ N ∧ N ≤ 500 → |(((Finset.Icc 1 N).filter Squarefree).sum (fun n => (-1 : ℝ) ^ (((Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ∣ n)).card)))| ≤ C * Real.sqrt (N : ℝ)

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

private theorem realBound (n N D : ℕ) (hD : 0 < D)
    (hv : (prefixM n)^2 * (D : ℤ)^2 ≤ (N : ℤ)^2 * (n : ℤ)) :
    |(prefixM n : ℝ)| ≤ ((N : ℝ) / (D : ℝ)) * Real.sqrt (n : ℝ) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hreal : (prefixM n : ℝ)^2 * (D : ℝ)^2 ≤ (N : ℝ)^2 * (n : ℝ) := by exact_mod_cast hv
  have hp : 0 ≤ (N : ℝ) / D * Real.sqrt n := by positivity
  apply (sq_le_sq₀ (abs_nonneg _) hp).mp
  rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_mul_eq_mul_div]
  exact (le_div_iff₀ (sq_pos_of_pos hD')).2 hreal
private theorem primeFactors_eq_filter (n : ℕ) (hn : 0 < n) :
    n.primeFactors = (Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ∣ n) := by
  ext p
  rw [Nat.mem_primeFactors]
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hp, hd, _⟩
    exact ⟨⟨hp.two_le, Nat.le_of_dvd hn hd⟩, hp, hd⟩
  · rintro ⟨_, hp, hd⟩
    exact ⟨hp, hd, by omega⟩

private theorem mu_eq_of_sqfree {n : ℕ} (hn : Squarefree n) :
    ArithmeticFunction.moebius n = (-1 : ℤ) ^ n.primeFactors.card := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hn, ArithmeticFunction.cardFactors_apply,
    ← Nat.toFinset_factors, List.toFinset_card_of_nodup hn.nodup_primeFactorsList]

private theorem wheelPrefix (n : ℕ) (hn : n ≤ 1024) :
    (∑ k ∈ (Finset.Icc 1 n).filter Squarefree,
      (-1 : ℤ)^(((Finset.Icc 2 k).filter (fun p => Nat.Prime p ∧ p ∣ k)).card)) = prefixM n := by
  rw [prefix_eq n hn, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : Squarefree k
  · rw [if_pos h, ← primeFactors_eq_filter k (by have := (Finset.mem_Icc.mp hk).1; omega),
      mu_eq_of_sqfree h]
  · rw [if_neg h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

private def testBound (n : ℕ) (v : ℤ) : Bool :=
  decide (v^2 * (10000000000 : ℤ)^2 ≤ (4937419312 : ℤ)^2 * (n : ℤ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem target_bound : target_pred (0.4937419312 : ℝ) := by
  have cert : scanBounds testBound 201 (prefixM 201) 300 = true := by decide +kernel
  intro n hn
  obtain ⟨hlo,hhi⟩ := hn
  have hc := scanBounds_sound testBound 201 300 n hlo (by omega) cert
  have hv := of_decide_eq_true hc
  have hh := realBound n 4937419312 10000000000 (by norm_num) hv
  have he : (∑ k ∈ (Finset.Icc 1 n).filter Squarefree,
      (-1 : ℝ)^(((Finset.Icc 2 k).filter (fun p => Nat.Prime p ∧ p ∣ k)).card)) = (prefixM n : ℝ) := by
    exact_mod_cast wheelPrefix n (by omega)
  rw [he]
  norm_num at hh ⊢
  exact hh

#print axioms target_bound

end SharpBounds
