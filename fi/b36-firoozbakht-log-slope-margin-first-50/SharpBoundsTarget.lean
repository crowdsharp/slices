import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Classical

namespace SharpBounds

/-- Quantitative Firoozbakht Log-Slope Margin min_{1≤n≤50} ((log p_n)/n − (log p_{n+1})/(n+1)) ≥ C (`min_{1 <= n <= 50} ((log p_n)/n - (log p_{n+1})/(n+1)) >= C  (0.0012025... at n = 46: 199 -> 211)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p q : ℕ, 2 ≤ p ∧ p < q ∧ q ≤ 233 ∧ Nat.Prime p ∧ Nat.Prime q ∧ (∀ m : ℕ, p < m ∧ m < q → ¬ Nat.Prime m) → C ≤ Real.log (p : ℝ) / (((Finset.Icc 2 p).filter Nat.Prime).card : ℝ) - Real.log (q : ℝ) / ((((Finset.Icc 2 q).filter Nat.Prime).card : ℝ))

private def trial (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (n%(k+2) ≠ 0) && trial n k

private theorem trial_correct (n k : ℕ) :
    trial n k = true ↔ ∀ d, 2 ≤ d → d ≤ k+1 → ¬d ∣ n := by
  induction k with
  | zero => simp only [trial,true_iff]; intro d hd hdp; omega
  | succ k ih =>
    simp only [trial,Bool.and_eq_true,decide_eq_true_eq,ih,Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨ht,h⟩ d hmin hmax
      by_cases he : d=k+2
      · simpa only [he] using ht
      · exact h d hmin (by omega)
    · intro h
      exact ⟨h (k+2) (by omega) (by omega),fun d hd hdp => h d hd (by omega)⟩

private def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n (n.sqrt-1)

private theorem prime_correct (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,trial_correct]
  exact and_congr_right fun _ => ⟨fun h d hd hb => h d hd (by omega),
    fun h d hd hb => h d hd (by omega)⟩

private def nextPrime (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if primeTest (p+1) then p+1 else nextPrime (p+1) k

private theorem nextPrime_spec (p k : ℕ) (h : nextPrime p k ≠ 0) :
    p < nextPrime p k ∧ (nextPrime p k).Prime := by
  induction k generalizing p with
  | zero => exact (h rfl).elim
  | succ k ih =>
    rw [nextPrime] at h ⊢
    by_cases hp : primeTest (p+1) = true
    · simpa only [ite_eq_left hp] using And.intro (Nat.lt_succ_self p) ((prime_correct _).1 hp)
    · rw [ite_eq_right hp] at h ⊢
      obtain ⟨h₁,h₂⟩ := ih _ h
      exact ⟨(Nat.lt_succ_self p).trans h₁, h₂⟩

private theorem nextPrime_eq (p q : ℕ) (h : nextPrime p 64 ≠ 0)
    (hmin : ∀ m, p < m → m < q → ¬m.Prime) :
    q ≤ nextPrime p 64 := by
  obtain ⟨h₁,h₂⟩ := nextPrime_spec p 64 h
  exact le_of_not_gt (fun hlt => hmin _ h₁ hlt h₂)

private def count (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => count p n + if p n = true then 1 else 0

private theorem count_range (p : ℕ → Bool) (n : ℕ) :
    count p n = ((Finset.range n).filter (fun x => p x = true)).card := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    simpa only [count,ih,Finset.sum_boole,Nat.cast_id] using
      (Finset.sum_range_succ (fun x => if p x = true then (1 : ℕ) else 0) n).symm

private theorem count_Icc (p : ℕ → Bool) (lo hi : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ n, p n = true ↔ lo ≤ n ∧ P n) :
    (((Finset.Icc lo hi).filter P).card) = count p (hi+1) := by
  rw [count_range]
  congr 1
  ext x
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc,Nat.lt_succ_iff,hP]
  tauto

private def primeAt (lo : ℕ) (R : ℕ → Bool) (n : ℕ) : Bool :=
  decide (lo≤n) && primeTest n && R n

private theorem primeAt_correct (lo n : ℕ) (R : ℕ → Bool) :
    primeAt lo R n = true ↔ lo ≤ n ∧ Nat.Prime n ∧ R n = true := by
  simp only [primeAt,Bool.and_eq_true,decide_eq_true_eq,prime_correct,and_assoc]

private theorem prime_count (lo hi : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (R : ℕ → Bool) (hR : ∀ x, R x = true ↔ P x) :
    (((Finset.Icc lo hi).filter (fun x => Nat.Prime x ∧ P x)).card) =
      count (primeAt lo R) (hi+1) := by
  apply count_Icc
  intro n
  rw [primeAt_correct,hR]

private def pc (p : ℕ) : ℕ := count (primeAt 2 (fun _ => true)) (p+1)

private theorem pc_eq (p : ℕ) :
    pc p = ((Finset.Icc 2 p).filter Nat.Prime).card := by
  simpa only [pc,and_true] using
    (prime_count 2 p (fun _ => True) (fun _ => true) (by simp)).symm

private theorem pc_succ (p q : ℕ) (hpq : p < q) (hq : q.Prime)
    (hmin : ∀ m, p < m → m < q → ¬m.Prime) : pc q = pc p + 1 := by
  rw [pc_eq p,pc_eq q]
  have eqSet : (Finset.Icc 2 q).filter Nat.Prime = insert q ((Finset.Icc 2 p).filter Nat.Prime) := by
    ext m
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert]
    by_cases hm : m = q
    · subst m
      simp [hq.two_le,hq]
    · simp only [hm,false_or]
      constructor
      · rintro ⟨⟨hl,hu⟩,hp⟩
        by_cases hmp : m ≤ p
        · exact ⟨⟨hl,hmp⟩,hp⟩
        · exact (hmin m (by omega) (by omega) hp).elim
      · rintro ⟨⟨hl,hu⟩,hp⟩
        exact ⟨⟨hl,hu.trans hpq.le⟩,hp⟩
  rw [eqSet,Finset.card_insert_of_notMem]
  simp only [Finset.mem_filter,Finset.mem_Icc]
  omega

private def scanOK (check : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (!primeTest (lo+k) || check (lo+k)) && scanOK check lo k

private theorem scan_spec (check : ℕ → Bool) (lo k p : ℕ) (hl : lo ≤ p) (hu : p < lo+k)
    (hp : p.Prime) (h : scanOK check lo k = true) : check p = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [scanOK, Bool.and_eq_true] at h
    by_cases he : p = lo+k
    · subst p
      simpa only [(prime_correct _).2 hp, Bool.not_true, Bool.false_or] using h.1
    · exact ih (by omega) h.2

private def logPartial (x : ℚ) (n : ℕ) : ℚ :=
  2 * ∑ i ∈ Finset.range n, x^(2*i+1) / (2*i+1 : ℕ)

private def logRemainder (x : ℚ) (n : ℕ) : ℚ :=
  2 * x^(2*n+1) / (1-x^2)

private theorem log_bounds (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (logPartial x n : ℝ) ≤ Real.log ((1+x)/(1-x) : ℝ) ∧
      Real.log ((1+x)/(1-x) : ℝ) ≤ ((logPartial x n + logRemainder x n : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) ≤ x := by exact_mod_cast hx0
  have h1 : (x : ℝ) < 1 := by exact_mod_cast hx1
  have hL := Real.sum_range_le_log_div h0 h1 n
  have hU := Real.log_div_le_sum_range_add h0 h1 n
  unfold logPartial logRemainder
  push_cast
  constructor
  · linarith only [hL]
  · rw [mul_div_assoc]
    linarith only [hU]

private theorem log199_bounds :
    (5293304824724492395410/1000000000000000000000 : ℝ) ≤ Real.log 199 ∧ Real.log 199 ≤ (5293304824724492395411/1000000000000000000000 : ℝ) := by
  obtain ⟨h2L,h2U⟩ := log_bounds (1/3) (by norm_num) (by norm_num) 27
  obtain ⟨hmL,hmU⟩ := log_bounds (71/327) (by norm_num) (by norm_num) 27
  rw [show ((1 + ((1/3 : ℚ) : ℝ)) / (1 - ((1/3 : ℚ) : ℝ))) = 2 by norm_num] at h2L h2U
  rw [show ((1 + ((71/327 : ℚ) : ℝ)) / (1 - ((71/327 : ℚ) : ℝ))) = 199/128 by norm_num] at hmL hmU
  have hl : (5293304824724492395410/1000000000000000000000 : ℚ) ≤ 7 * logPartial (1/3) 27 + logPartial (71/327) 27 := by
    decide +kernel
  have hu : 7 * (logPartial (1/3) 27 + logRemainder (1/3) 27) +
      (logPartial (71/327) 27 + logRemainder (71/327) 27) ≤ (5293304824724492395411/1000000000000000000000 : ℚ) := by
    decide +kernel
  have hl' := (Rat.cast_le (K := ℝ)).2 hl
  have hu' := (Rat.cast_le (K := ℝ)).2 hu
  push_cast at hl' hu'
  simp only [Rat.cast_add] at h2U hmU
  have hm : Real.log (199/128 : ℝ) = Real.log 199 - 7 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (128 : ℝ) = 2^7 by norm_num,
      Real.log_pow]
    norm_num
  rw [hm] at hmL hmU
  constructor <;> linarith only [h2L,h2U,hmL,hmU,hl',hu']

private theorem log211_bounds :
    (5351858133476066495741/1000000000000000000000 : ℝ) ≤ Real.log 211 ∧ Real.log 211 ≤ (5351858133476066495742/1000000000000000000000 : ℝ) := by
  obtain ⟨h2L,h2U⟩ := log_bounds (1/3) (by norm_num) (by norm_num) 27
  obtain ⟨hmL,hmU⟩ := log_bounds (83/339) (by norm_num) (by norm_num) 27
  rw [show ((1 + ((1/3 : ℚ) : ℝ)) / (1 - ((1/3 : ℚ) : ℝ))) = 2 by norm_num] at h2L h2U
  rw [show ((1 + ((83/339 : ℚ) : ℝ)) / (1 - ((83/339 : ℚ) : ℝ))) = 211/128 by norm_num] at hmL hmU
  have hl : (5351858133476066495741/1000000000000000000000 : ℚ) ≤ 7 * logPartial (1/3) 27 + logPartial (83/339) 27 := by
    decide +kernel
  have hu : 7 * (logPartial (1/3) 27 + logRemainder (1/3) 27) +
      (logPartial (83/339) 27 + logRemainder (83/339) 27) ≤ (5351858133476066495742/1000000000000000000000 : ℚ) := by
    decide +kernel
  have hl' := (Rat.cast_le (K := ℝ)).2 hl
  have hu' := (Rat.cast_le (K := ℝ)).2 hu
  push_cast at hl' hu'
  simp only [Rat.cast_add] at h2U hmU
  have hm : Real.log (211/128 : ℝ) = Real.log 211 - 7 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (128 : ℝ) = 2^7 by norm_num,
      Real.log_pow]
    norm_num
  rw [hm] at hmL hmU
  constructor <;> linarith only [h2L,h2U,hmL,hmU,hl',hu']


private theorem p199 : Nat.Prime 199 := (prime_correct 199).1 (by decide +kernel)
private theorem p211 : Nat.Prime 211 := (prime_correct 211).1 (by decide +kernel)
private theorem noPrime199211 (m : ℕ) (hl : 199 < m) (hu : m < 211) : ¬ m.Prime := by
  intro hp
  have hc := (prime_correct m).2 hp
  interval_cases m <;> exact (by decide +kernel : primeTest _ ≠ true) hc

private theorem index199 : ((Finset.Icc 2 199).filter Nat.Prime).card = 46 := by
  rw [← pc_eq]
  decide +kernel

private theorem index211 : ((Finset.Icc 2 211).filter Nat.Prime).card = 47 := by
  rw [← pc_eq]
  decide +kernel

private theorem log223_bounds :
    (5407171771460118758636/1000000000000000000000 : ℝ) ≤ Real.log 223 ∧ Real.log 223 ≤ (5407171771460118758637/1000000000000000000000 : ℝ) := by
  obtain ⟨h2L,h2U⟩ := log_bounds (1/3) (by norm_num) (by norm_num) 27
  obtain ⟨hmL,hmU⟩ := log_bounds (95/351) (by norm_num) (by norm_num) 27
  rw [show ((1 + ((1/3 : ℚ) : ℝ)) / (1 - ((1/3 : ℚ) : ℝ))) = 2 by norm_num] at h2L h2U
  rw [show ((1 + ((95/351 : ℚ) : ℝ)) / (1 - ((95/351 : ℚ) : ℝ))) = 223/128 by norm_num] at hmL hmU
  have hl : (5407171771460118758636/1000000000000000000000 : ℚ) ≤ 7 * logPartial (1/3) 27 + logPartial (95/351) 27 := by
    decide +kernel
  have hu : 7 * (logPartial (1/3) 27 + logRemainder (1/3) 27) +
      (logPartial (95/351) 27 + logRemainder (95/351) 27) ≤ (5407171771460118758637/1000000000000000000000 : ℚ) := by
    decide +kernel
  have hl' := (Rat.cast_le (K := ℝ)).2 hl
  have hu' := (Rat.cast_le (K := ℝ)).2 hu
  push_cast at hl' hu'
  simp only [Rat.cast_add] at h2U hmU
  have hm : Real.log (223/128 : ℝ) = Real.log 223 - 7 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (128 : ℝ) = 2^7 by norm_num,
      Real.log_pow]
    norm_num
  rw [hm] at hmL hmU
  constructor <;> linarith only [h2L,h2U,hmL,hmU,hl',hu']


private theorem index223 : ((Finset.Icc 2 223).filter Nat.Prime).card = 48 := by
  rw [← pc_eq]
  decide +kernel

private theorem noPrime211223 (m : ℕ) (hl : 211 < m) (hu : m < 223) : ¬ m.Prime := by
  intro hp
  have hc := (prime_correct m).2 hp
  interval_cases m <;> exact (by decide +kernel : primeTest _ ≠ true) hc

private def testGap (p : ℕ) :=
  let r := nextPrime p 64
  let n := pc p
  (p == 199) || ((p == 211) || (decide (r ≠ 0) && decide (0 < n) && decide (n*(n+1) < 53184) &&
    decide (r^n*53184^64 ≤ p^(n+1)*(53184-n*(n+1))^64)))

section Verification
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
private theorem chunk0 : scanOK testGap 2 40 = true := by decide +kernel
private theorem chunk1 : scanOK testGap 42 40 = true := by decide +kernel
private theorem chunk2 : scanOK testGap 82 40 = true := by decide +kernel
private theorem chunk3 : scanOK testGap 122 40 = true := by decide +kernel
private theorem chunk4 : scanOK testGap 162 40 = true := by decide +kernel
private theorem chunk5 : scanOK testGap 202 31 = true := by decide +kernel
end Verification

private theorem gp p (hl : 2 ≤ p) (hu : p ≤ 232) (hp : p.Prime) : testGap p = true := by
  by_cases h : p < 42
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk0
  by_cases h : p < 82
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk1
  by_cases h : p < 122
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk2
  by_cases h : p < 162
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk3
  by_cases h : p < 202
  · exact scan_spec _ _ _ p (by omega) (by omega) hp chunk4
  exact scan_spec _ _ _ p (by omega) (by omega) hp chunk5

set_option maxRecDepth 2048 in
theorem target_bound : target_pred (24050440537947121/20000000000000000000) := by
  rintro p q ⟨hlo,hpq,hhi,hp,hq,hm⟩
  have hmin m h₁ h₂ := hm m ⟨h₁,h₂⟩
  by_cases hp199 : p = 199
  · subst p
    have hr : nextPrime 199 64 = 211 := by decide +kernel
    have hnz : nextPrime 199 64 ≠ 0 := by rw [hr]; decide
    have hle := nextPrime_eq 199 q hnz hmin
    rw [hr] at hle
    have he : q = 211 := by
      by_contra hne
      exact noPrime199211 q hpq (by omega) hq
    subst q
    rw [index199,index211]
    norm_num only [Nat.cast_ofNat]
    linarith only [log199_bounds.1,log211_bounds.2]
  by_cases hp211 : p = 211
  · subst p
    have hr : nextPrime 211 64 = 223 := by decide +kernel
    have hnz : nextPrime 211 64 ≠ 0 := by rw [hr]; decide
    have hle := nextPrime_eq 211 q hnz hmin
    rw [hr] at hle
    have he : q = 223 := by
      by_contra hne
      exact noPrime211223 q hpq (by omega) hq
    subst q
    rw [index211,index223]
    norm_num only [Nat.cast_ofNat]
    linarith only [log211_bounds.1,log223_bounds.2]
  have hw := gp p hlo (by omega) hp
  simp only [testGap,Bool.or_eq_true,beq_iff_eq,hp199,hp211,false_or,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨hnz,hnp⟩,hn'⟩,hgap⟩ := hw
  let r := nextPrime p 64
  let n := pc p
  have hqr : q ≤ r := nextPrime_eq p q hnz hmin
  have hqgap := (Nat.mul_le_mul_right (53184^64) (Nat.pow_le_pow_left hqr n)).trans hgap
  have htpos : (0 : ℝ) < (53184 : ℝ)-(n : ℝ)*((n : ℝ)+1) := by
    apply sub_pos.mpr
    exact_mod_cast hn'
  let t : ℝ := (53184-(n : ℝ)*((n : ℝ)+1))/53184
  have hT : 0 < t := div_pos htpos (by norm_num)
  have hncast : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnp
  have hnscast : 0 < (n : ℝ)+1 := by positivity
  have hpcast : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hqcast : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hgR : (q : ℝ)^n*(53184 : ℝ)^64 ≤
      (p : ℝ)^(n+1)*(((53184-n*(n+1) : ℕ) : ℝ)^64) := by exact_mod_cast hqgap
  rw [Nat.cast_sub hn'.le] at hgR
  push_cast at hgR
  have hscaled : (q : ℝ)^n ≤ (p : ℝ)^(n+1)*t^64 := by
    dsimp only [t]
    rw [div_pow, ← mul_div_assoc]
    exact (le_div_iff₀ (pow_pos (show (0 : ℝ) < 53184 by norm_num) 64)).2 hgR
  have hlog := Real.log_le_log (pow_pos hqcast n) hscaled
  rw [Real.log_mul (pow_ne_zero _ hpcast.ne') (pow_ne_zero _ hT.ne'),
    Real.log_pow,Real.log_pow,Real.log_pow] at hlog
  have hlogT := Real.log_le_sub_one_of_pos hT
  have hlin : (1/831 : ℝ)*(n : ℝ)*((n : ℝ)+1) ≤
      ((n : ℝ)+1)*Real.log (p : ℝ) - (n : ℝ)*Real.log (q : ℝ) := by
    push_cast at hlog
    dsimp only [t] at hlogT
    linarith only [hlog,hlogT]
  rw [← pc_eq,← pc_eq, pc_succ p q hpq hq hmin]
  apply le_trans (show (24050440537947121/20000000000000000000 : ℝ) ≤ (1/831 : ℝ) by norm_num)
  change (1/831 : ℝ) ≤ Real.log (p : ℝ)/(n : ℝ) -
    Real.log (q : ℝ)/((n+1 : ℕ) : ℝ)
  push_cast
  field_simp [hncast.ne',hnscast.ne']
  linarith only [hlin]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
