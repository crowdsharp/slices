import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

open Classical

namespace SharpBounds

/-- Verified unbroken Chebyshev mod-3 bias prefix `[5, C]` where `π(x; 3, 2) ≥ π(x; 3, 1)`. -/
def target_pred (C : ℝ) : Prop :=
  5 ≤ C ∧ ∀ x : ℕ, 5 ≤ x → (x : ℝ) ≤ C →
    ((Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ p % 3 = 1)).card ≤
      ((Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ p % 3 = 2)).card

private def trial (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => trial n k && decide (n%(k+2) ≠ 0)

private theorem trial_correct (n k : ℕ) :
    trial n k = true ↔ ∀ d, 2 ≤ d → d ≤ k+1 → ¬d ∣ n := by
  induction k with
  | zero => simp only [trial,true_iff]; intro d hd hdp; omega
  | succ k ih =>
    simp only [trial,Bool.and_eq_true,decide_eq_true_eq,ih,Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h,ht⟩ d hmin hmax
      by_cases he : d=k+2
      · simpa only [he] using ht
      · exact h d hmin (by omega)
    · intro h
      exact ⟨fun d hd hdp => h d hd (by omega),h (k+2) (by omega) (by omega)⟩

private def primeSlow (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial n (n.sqrt-1)

private theorem prime_slow_correct (n : ℕ) : primeSlow n = true ↔ Nat.Prime n := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeSlow,Bool.and_eq_true,decide_eq_true_eq,trial_correct]
  exact and_congr_right fun _ => ⟨fun h d hd hb => h d hd (by omega),
    fun h d hd hb => h d hd (by omega)⟩

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]

private theorem smallPrimes_correct {p : ℕ} (hp : p < 317) :
    p ∈ smallPrimes ↔ p.Prime := by
  have table : (List.range 317).all (fun q => decide (q ∈ smallPrimes) == primeSlow q) = true := by decide +kernel
  have ht := List.all_eq_true.mp table p (List.mem_range.mpr hp)
  have he : decide (p ∈ smallPrimes) = primeSlow p := by simpa only [beq_iff_eq] using ht
  rw [← prime_slow_correct, ← he]
  simp

private def primeTest (n : ℕ) : Bool :=
  if n ≤ 100000 then
    let root := n.sqrt
    decide (2 ≤ n) && smallPrimes.all (fun p => decide (root < p ∨ n % p ≠ 0))
  else primeSlow n

private theorem prime_correct (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  by_cases hn : n ≤ 100000
  · have hcap : n.sqrt < 317 := Nat.sqrt_lt'.2 (hn.trans_lt (by norm_num))
    simp only [primeTest, ite_eq_left hn, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    constructor
    · rintro ⟨h₂, hall⟩
      by_contra hnot
      have hMin := Nat.minFac_prime (show n ≠ 1 by omega)
      have hroot := Nat.le_sqrt'.2 (Nat.minFac_sq_le_self (show 0 < n by omega) hnot)
      have hmem := (smallPrimes_correct (hroot.trans_lt hcap)).2 hMin
      exact (hall _ hmem).elim (fun h => (Nat.not_lt_of_ge hroot) h)
        (fun h => h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)))
    · intro hPrime
      refine ⟨hPrime.two_le, fun p hp => ?_⟩
      by_cases hroot : p ≤ n.sqrt
      · have hp' := (smallPrimes_correct (hroot.trans_lt hcap)).1 hp
        exact Or.inr (fun hz => (Nat.prime_def_le_sqrt.mp hPrime).2 p hp'.two_le hroot (Nat.dvd_of_mod_eq_zero hz))
      · exact Or.inl (Nat.lt_of_not_ge hroot)
  · simpa only [primeTest, ite_eq_right hn] using prime_slow_correct n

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
  decide (lo≤n) && R n && primeTest n

private theorem primeAt_correct (lo n : ℕ) (R : ℕ → Bool) :
    primeAt lo R n = true ↔ lo ≤ n ∧ Nat.Prime n ∧ R n = true := by
  simp only [primeAt,Bool.and_eq_true,decide_eq_true_eq,prime_correct]
  tauto

private theorem prime_count (lo hi : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (R : ℕ → Bool) (hR : ∀ x, R x = true ↔ P x) :
    (((Finset.Icc lo hi).filter (fun x => Nat.Prime x ∧ P x)).card) =
      count (primeAt lo R) (hi+1) := by
  apply count_Icc
  intro n
  rw [primeAt_correct,hR]

private def tally (A B live : ℕ → Bool) (R : ℕ → ℕ → Bool) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0,0,0)
  | n+1 =>
    let (a,b,s) := tally A B live R n
    let a' := a + if A n = true then 1 else 0
    let b' := b + if B n = true then 1 else 0
    (a', b', s + if live n && R a' b' then 1 else 0)

private theorem tally_spec (A B live : ℕ → Bool) (R : ℕ → ℕ → Bool) (n : ℕ) :
    tally A B live R n =
      (count A n,count B n,count (fun x => live x && R (count A (x+1)) (count B (x+1))) n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tally,ih,count] <;> rfl

private theorem race_count (lo hi : ℕ) (A B live : ℕ → Bool) (R : ℕ → ℕ → Bool)
    (Q : ℕ → Prop) [DecidablePred Q]
    (hQ : ∀ x, (live x && R (count A (x+1)) (count B (x+1))) = true ↔ lo≤x ∧ Q x) :
    ((Finset.Icc lo hi).filter Q).card = (tally A B live R (hi+1)).2.2 := by
  rw [tally_spec]
  exact count_Icc _ _ _ _ hQ

private def race_step (A B live : ℕ → Bool) (R : ℕ → ℕ → Bool) (x : ℕ)
    (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (a,b,n) := s
  let a' := a + if A x = true then 1 else 0
  let b' := b + if B x = true then 1 else 0
  (a',b',n + if live x && R a' b' then 1 else 0)

private def tallyFrom (A B live : ℕ → Bool) (R : ℕ → ℕ → Bool) (start : ℕ)
    (state : ℕ × ℕ × ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => state
  | n+1 => race_step A B live R (start+n) (tallyFrom A B live R start state n)

private theorem tallyFrom_append (A B live : ℕ → Bool) (R : ℕ → ℕ → Bool)
    (i : ℕ) (s : ℕ × ℕ × ℕ) (m n : ℕ) :
    tallyFrom A B live R i s (m+n) =
      tallyFrom A B live R (i+m) (tallyFrom A B live R i s m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change race_step A B live R (i+(m+n)) (tallyFrom A B live R i s (m+n)) =
      race_step A B live R (i+m+n) (tallyFrom A B live R (i+m) (tallyFrom A B live R i s m) n)
    rw [ih,Nat.add_assoc]

private theorem tallyFrom_zero (A B live : ℕ → Bool) (R : ℕ → ℕ → Bool) (n : ℕ) :
    tallyFrom A B live R 0 (0,0,0) n = tally A B live R n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tallyFrom,tally,race_step,zero_add,ih]

private theorem all_false_of_count_zero (p : ℕ → Bool) (n : ℕ) (hz : count p n = 0) :
    ∀ x < n, p x = false := by
  induction n with
  | zero => intro x hx; omega
  | succ n ih =>
    intro x hx
    rw [count] at hz
    by_cases h : x=n
    · subst x
      cases he : p n <;> simp_all
    · exact ih (by omega) x (by omega)

private def residue (r : ℕ) (n : ℕ) : Bool := decide (n%3=r)
private abbrev A := primeAt 1 (residue 1)
private abbrev B := primeAt 1 (residue 2)
private def bad (a b : ℕ) : Bool := decide (b<a)
private abbrev advance := tallyFrom A B (fun _ => true) bad

private theorem residue_count (r N : ℕ) :
    ((Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p%3=r)).card =
      count (primeAt 1 (residue r)) (N+1) :=
  prime_count 1 N _ _ (fun _ => by simp only [residue,decide_eq_true_eq])

section FiniteCertificate
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

private theorem block0 : advance 0 (0, 0, 0) 1000 = (80, 87, 0) := by
  decide +kernel

private theorem through0 : advance 0 (0, 0, 0) 1000 = (80, 87, 0) := block0

private theorem block1 : advance 1000 (80, 87, 0) 1000 = (148, 154, 0) := by
  decide +kernel

private theorem through1 : advance 0 (0, 0, 0) 2000 = (148, 154, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 1000 1000
  simpa only [advance, zero_add, through0, block1] using h

private theorem block2 : advance 2000 (148, 154, 0) 1000 = (207, 222, 0) := by
  decide +kernel

private theorem through2 : advance 0 (0, 0, 0) 3000 = (207, 222, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 2000 1000
  simpa only [advance, zero_add, through1, block2] using h

private theorem block3 : advance 3000 (207, 222, 0) 1000 = (271, 278, 0) := by
  decide +kernel

private theorem through3 : advance 0 (0, 0, 0) 4000 = (271, 278, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 3000 1000
  simpa only [advance, zero_add, through2, block3] using h

private theorem block4 : advance 4000 (271, 278, 0) 1000 = (330, 338, 0) := by
  decide +kernel

private theorem through4 : advance 0 (0, 0, 0) 5000 = (330, 338, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 4000 1000
  simpa only [advance, zero_add, through3, block4] using h

private theorem block5 : advance 5000 (330, 338, 0) 1000 = (384, 398, 0) := by
  decide +kernel

private theorem through5 : advance 0 (0, 0, 0) 6000 = (384, 398, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 5000 1000
  simpa only [advance, zero_add, through4, block5] using h

private theorem block6 : advance 6000 (384, 398, 0) 1000 = (444, 455, 0) := by
  decide +kernel

private theorem through6 : advance 0 (0, 0, 0) 7000 = (444, 455, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 6000 1000
  simpa only [advance, zero_add, through5, block6] using h

private theorem block7 : advance 7000 (444, 455, 0) 1000 = (495, 511, 0) := by
  decide +kernel

private theorem through7 : advance 0 (0, 0, 0) 8000 = (495, 511, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 7000 1000
  simpa only [advance, zero_add, through6, block7] using h

private theorem block8 : advance 8000 (495, 511, 0) 1000 = (552, 564, 0) := by
  decide +kernel

private theorem through8 : advance 0 (0, 0, 0) 9000 = (552, 564, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 8000 1000
  simpa only [advance, zero_add, through7, block8] using h

private theorem block9 : advance 9000 (552, 564, 0) 1000 = (611, 617, 0) := by
  decide +kernel

private theorem through9 : advance 0 (0, 0, 0) 10000 = (611, 617, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 9000 1000
  simpa only [advance, zero_add, through8, block9] using h

private theorem block10 : advance 10000 (611, 617, 0) 1000 = (661, 673, 0) := by
  decide +kernel

private theorem through10 : advance 0 (0, 0, 0) 11000 = (661, 673, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 10000 1000
  simpa only [advance, zero_add, through9, block10] using h

private theorem block11 : advance 11000 (661, 673, 0) 1000 = (711, 726, 0) := by
  decide +kernel

private theorem through11 : advance 0 (0, 0, 0) 12000 = (711, 726, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 11000 1000
  simpa only [advance, zero_add, through10, block11] using h

private theorem block12 : advance 12000 (711, 726, 0) 1000 = (766, 780, 0) := by
  decide +kernel

private theorem through12 : advance 0 (0, 0, 0) 13000 = (766, 780, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 12000 1000
  simpa only [advance, zero_add, through11, block12] using h

private theorem block13 : advance 13000 (766, 780, 0) 1000 = (816, 835, 0) := by
  decide +kernel

private theorem through13 : advance 0 (0, 0, 0) 14000 = (816, 835, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 13000 1000
  simpa only [advance, zero_add, through12, block13] using h

private theorem block14 : advance 14000 (816, 835, 0) 1000 = (865, 888, 0) := by
  decide +kernel

private theorem through14 : advance 0 (0, 0, 0) 15000 = (865, 888, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 14000 1000
  simpa only [advance, zero_add, through13, block14] using h

private theorem block15 : advance 15000 (865, 888, 0) 1000 = (921, 940, 0) := by
  decide +kernel

private theorem through15 : advance 0 (0, 0, 0) 16000 = (921, 940, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 15000 1000
  simpa only [advance, zero_add, through14, block15] using h

private theorem block16 : advance 16000 (921, 940, 0) 1000 = (968, 991, 0) := by
  decide +kernel

private theorem through16 : advance 0 (0, 0, 0) 17000 = (968, 991, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 16000 1000
  simpa only [advance, zero_add, through15, block16] using h

private theorem block17 : advance 17000 (968, 991, 0) 1000 = (1025, 1038, 0) := by
  decide +kernel

private theorem through17 : advance 0 (0, 0, 0) 18000 = (1025, 1038, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 17000 1000
  simpa only [advance, zero_add, through16, block17] using h

private theorem block18 : advance 18000 (1025, 1038, 0) 1000 = (1072, 1085, 0) := by
  decide +kernel

private theorem through18 : advance 0 (0, 0, 0) 19000 = (1072, 1085, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 18000 1000
  simpa only [advance, zero_add, through17, block18] using h

private theorem block19 : advance 19000 (1072, 1085, 0) 1000 = (1124, 1137, 0) := by
  decide +kernel

private theorem through19 : advance 0 (0, 0, 0) 20000 = (1124, 1137, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 19000 1000
  simpa only [advance, zero_add, through18, block19] using h

private theorem block20 : advance 20000 (1124, 1137, 0) 1000 = (1173, 1186, 0) := by
  decide +kernel

private theorem through20 : advance 0 (0, 0, 0) 21000 = (1173, 1186, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 20000 1000
  simpa only [advance, zero_add, through19, block20] using h

private theorem block21 : advance 21000 (1173, 1186, 0) 1000 = (1226, 1237, 0) := by
  decide +kernel

private theorem through21 : advance 0 (0, 0, 0) 22000 = (1226, 1237, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 21000 1000
  simpa only [advance, zero_add, through20, block21] using h

private theorem block22 : advance 22000 (1226, 1237, 0) 1000 = (1270, 1293, 0) := by
  decide +kernel

private theorem through22 : advance 0 (0, 0, 0) 23000 = (1270, 1293, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 22000 1000
  simpa only [advance, zero_add, through21, block22] using h

private theorem block23 : advance 23000 (1270, 1293, 0) 1000 = (1322, 1345, 0) := by
  decide +kernel

private theorem through23 : advance 0 (0, 0, 0) 24000 = (1322, 1345, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 23000 1000
  simpa only [advance, zero_add, through22, block23] using h

private theorem block24 : advance 24000 (1322, 1345, 0) 1000 = (1371, 1390, 0) := by
  decide +kernel

private theorem through24 : advance 0 (0, 0, 0) 25000 = (1371, 1390, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 24000 1000
  simpa only [advance, zero_add, through23, block24] using h

private theorem block25 : advance 25000 (1371, 1390, 0) 1000 = (1422, 1437, 0) := by
  decide +kernel

private theorem through25 : advance 0 (0, 0, 0) 26000 = (1422, 1437, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 25000 1000
  simpa only [advance, zero_add, through24, block25] using h

private theorem block26 : advance 26000 (1422, 1437, 0) 1000 = (1464, 1496, 0) := by
  decide +kernel

private theorem through26 : advance 0 (0, 0, 0) 27000 = (1464, 1496, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 26000 1000
  simpa only [advance, zero_add, through25, block26] using h

private theorem block27 : advance 27000 (1464, 1496, 0) 1000 = (1512, 1542, 0) := by
  decide +kernel

private theorem through27 : advance 0 (0, 0, 0) 28000 = (1512, 1542, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 27000 1000
  simpa only [advance, zero_add, through26, block27] using h

private theorem block28 : advance 28000 (1512, 1542, 0) 1000 = (1565, 1587, 0) := by
  decide +kernel

private theorem through28 : advance 0 (0, 0, 0) 29000 = (1565, 1587, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 28000 1000
  simpa only [advance, zero_add, through27, block28] using h

private theorem block29 : advance 29000 (1565, 1587, 0) 1000 = (1610, 1634, 0) := by
  decide +kernel

private theorem through29 : advance 0 (0, 0, 0) 30000 = (1610, 1634, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 29000 1000
  simpa only [advance, zero_add, through28, block29] using h

private theorem block30 : advance 30000 (1610, 1634, 0) 1000 = (1660, 1679, 0) := by
  decide +kernel

private theorem through30 : advance 0 (0, 0, 0) 31000 = (1660, 1679, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 30000 1000
  simpa only [advance, zero_add, through29, block30] using h

private theorem block31 : advance 31000 (1660, 1679, 0) 1000 = (1706, 1725, 0) := by
  decide +kernel

private theorem through31 : advance 0 (0, 0, 0) 32000 = (1706, 1725, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 31000 1000
  simpa only [advance, zero_add, through30, block31] using h

private theorem block32 : advance 32000 (1706, 1725, 0) 1000 = (1757, 1780, 0) := by
  decide +kernel

private theorem through32 : advance 0 (0, 0, 0) 33000 = (1757, 1780, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 32000 1000
  simpa only [advance, zero_add, through31, block32] using h

private theorem block33 : advance 33000 (1757, 1780, 0) 1000 = (1805, 1832, 0) := by
  decide +kernel

private theorem through33 : advance 0 (0, 0, 0) 34000 = (1805, 1832, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 33000 1000
  simpa only [advance, zero_add, through32, block33] using h

private theorem block34 : advance 34000 (1805, 1832, 0) 1000 = (1851, 1880, 0) := by
  decide +kernel

private theorem through34 : advance 0 (0, 0, 0) 35000 = (1851, 1880, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 34000 1000
  simpa only [advance, zero_add, through33, block34] using h

private theorem block35 : advance 35000 (1851, 1880, 0) 1000 = (1896, 1927, 0) := by
  decide +kernel

private theorem through35 : advance 0 (0, 0, 0) 36000 = (1896, 1927, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 35000 1000
  simpa only [advance, zero_add, through34, block35] using h

private theorem block36 : advance 36000 (1896, 1927, 0) 1000 = (1948, 1974, 0) := by
  decide +kernel

private theorem through36 : advance 0 (0, 0, 0) 37000 = (1948, 1974, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 36000 1000
  simpa only [advance, zero_add, through35, block36] using h

private theorem block37 : advance 37000 (1948, 1974, 0) 1000 = (1999, 2017, 0) := by
  decide +kernel

private theorem through37 : advance 0 (0, 0, 0) 38000 = (1999, 2017, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 37000 1000
  simpa only [advance, zero_add, through36, block37] using h

private theorem block38 : advance 38000 (1999, 2017, 0) 1000 = (2044, 2062, 0) := by
  decide +kernel

private theorem through38 : advance 0 (0, 0, 0) 39000 = (2044, 2062, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 38000 1000
  simpa only [advance, zero_add, through37, block38] using h

private theorem block39 : advance 39000 (2044, 2062, 0) 1000 = (2089, 2113, 0) := by
  decide +kernel

private theorem through39 : advance 0 (0, 0, 0) 40000 = (2089, 2113, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 39000 1000
  simpa only [advance, zero_add, through38, block39] using h

private theorem block40 : advance 40000 (2089, 2113, 0) 1000 = (2137, 2153, 0) := by
  decide +kernel

private theorem through40 : advance 0 (0, 0, 0) 41000 = (2137, 2153, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 40000 1000
  simpa only [advance, zero_add, through39, block40] using h

private theorem block41 : advance 41000 (2137, 2153, 0) 1000 = (2186, 2205, 0) := by
  decide +kernel

private theorem through41 : advance 0 (0, 0, 0) 42000 = (2186, 2205, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 41000 1000
  simpa only [advance, zero_add, through40, block41] using h

private theorem block42 : advance 42000 (2186, 2205, 0) 1000 = (2238, 2255, 0) := by
  decide +kernel

private theorem through42 : advance 0 (0, 0, 0) 43000 = (2238, 2255, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 42000 1000
  simpa only [advance, zero_add, through41, block42] using h

private theorem block43 : advance 43000 (2238, 2255, 0) 1000 = (2280, 2298, 0) := by
  decide +kernel

private theorem through43 : advance 0 (0, 0, 0) 44000 = (2280, 2298, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 43000 1000
  simpa only [advance, zero_add, through42, block43] using h

private theorem block44 : advance 44000 (2280, 2298, 0) 1000 = (2325, 2349, 0) := by
  decide +kernel

private theorem through44 : advance 0 (0, 0, 0) 45000 = (2325, 2349, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 44000 1000
  simpa only [advance, zero_add, through43, block44] using h

private theorem block45 : advance 45000 (2325, 2349, 0) 1000 = (2365, 2395, 0) := by
  decide +kernel

private theorem through45 : advance 0 (0, 0, 0) 46000 = (2365, 2395, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 45000 1000
  simpa only [advance, zero_add, through44, block45] using h

private theorem block46 : advance 46000 (2365, 2395, 0) 1000 = (2412, 2438, 0) := by
  decide +kernel

private theorem through46 : advance 0 (0, 0, 0) 47000 = (2412, 2438, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 46000 1000
  simpa only [advance, zero_add, through45, block46] using h

private theorem block47 : advance 47000 (2412, 2438, 0) 1000 = (2459, 2486, 0) := by
  decide +kernel

private theorem through47 : advance 0 (0, 0, 0) 48000 = (2459, 2486, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 47000 1000
  simpa only [advance, zero_add, through46, block47] using h

private theorem block48 : advance 48000 (2459, 2486, 0) 1000 = (2504, 2530, 0) := by
  decide +kernel

private theorem through48 : advance 0 (0, 0, 0) 49000 = (2504, 2530, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 48000 1000
  simpa only [advance, zero_add, through47, block48] using h

private theorem block49 : advance 49000 (2504, 2530, 0) 1000 = (2556, 2576, 0) := by
  decide +kernel

private theorem through49 : advance 0 (0, 0, 0) 50000 = (2556, 2576, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 49000 1000
  simpa only [advance, zero_add, through48, block49] using h

private theorem block50 : advance 50000 (2556, 2576, 0) 1000 = (2598, 2623, 0) := by
  decide +kernel

private theorem through50 : advance 0 (0, 0, 0) 51000 = (2598, 2623, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 50000 1000
  simpa only [advance, zero_add, through49, block50] using h

private theorem block51 : advance 51000 (2598, 2623, 0) 1000 = (2645, 2673, 0) := by
  decide +kernel

private theorem through51 : advance 0 (0, 0, 0) 52000 = (2645, 2673, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 51000 1000
  simpa only [advance, zero_add, through50, block51] using h

private theorem block52 : advance 52000 (2645, 2673, 0) 1000 = (2690, 2717, 0) := by
  decide +kernel

private theorem through52 : advance 0 (0, 0, 0) 53000 = (2690, 2717, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 52000 1000
  simpa only [advance, zero_add, through51, block52] using h

private theorem block53 : advance 53000 (2690, 2717, 0) 1000 = (2735, 2764, 0) := by
  decide +kernel

private theorem through53 : advance 0 (0, 0, 0) 54000 = (2735, 2764, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 53000 1000
  simpa only [advance, zero_add, through52, block53] using h

private theorem block54 : advance 54000 (2735, 2764, 0) 1000 = (2783, 2806, 0) := by
  decide +kernel

private theorem through54 : advance 0 (0, 0, 0) 55000 = (2783, 2806, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 54000 1000
  simpa only [advance, zero_add, through53, block54] using h

private theorem block55 : advance 55000 (2783, 2806, 0) 1000 = (2827, 2855, 0) := by
  decide +kernel

private theorem through55 : advance 0 (0, 0, 0) 56000 = (2827, 2855, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 55000 1000
  simpa only [advance, zero_add, through54, block55] using h

private theorem block56 : advance 56000 (2827, 2855, 0) 1000 = (2880, 2901, 0) := by
  decide +kernel

private theorem through56 : advance 0 (0, 0, 0) 57000 = (2880, 2901, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 56000 1000
  simpa only [advance, zero_add, through55, block56] using h

private theorem block57 : advance 57000 (2880, 2901, 0) 1000 = (2924, 2948, 0) := by
  decide +kernel

private theorem through57 : advance 0 (0, 0, 0) 58000 = (2924, 2948, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 57000 1000
  simpa only [advance, zero_add, through56, block57] using h

private theorem block58 : advance 58000 (2924, 2948, 0) 1000 = (2967, 2995, 0) := by
  decide +kernel

private theorem through58 : advance 0 (0, 0, 0) 59000 = (2967, 2995, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 58000 1000
  simpa only [advance, zero_add, through57, block58] using h

private theorem block59 : advance 59000 (2967, 2995, 0) 1000 = (3014, 3042, 0) := by
  decide +kernel

private theorem through59 : advance 0 (0, 0, 0) 60000 = (3014, 3042, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 59000 1000
  simpa only [advance, zero_add, through58, block59] using h

private theorem block60 : advance 60000 (3014, 3042, 0) 1000 = (3058, 3086, 0) := by
  decide +kernel

private theorem through60 : advance 0 (0, 0, 0) 61000 = (3058, 3086, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 60000 1000
  simpa only [advance, zero_add, through59, block60] using h

private theorem block61 : advance 61000 (3058, 3086, 0) 1000 = (3103, 3128, 0) := by
  decide +kernel

private theorem through61 : advance 0 (0, 0, 0) 62000 = (3103, 3128, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 61000 1000
  simpa only [advance, zero_add, through60, block61] using h

private theorem block62 : advance 62000 (3103, 3128, 0) 1000 = (3144, 3175, 0) := by
  decide +kernel

private theorem through62 : advance 0 (0, 0, 0) 63000 = (3144, 3175, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 62000 1000
  simpa only [advance, zero_add, through61, block62] using h

private theorem block63 : advance 63000 (3144, 3175, 0) 1000 = (3194, 3218, 0) := by
  decide +kernel

private theorem through63 : advance 0 (0, 0, 0) 64000 = (3194, 3218, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 63000 1000
  simpa only [advance, zero_add, through62, block63] using h

private theorem block64 : advance 64000 (3194, 3218, 0) 1000 = (3232, 3260, 0) := by
  decide +kernel

private theorem through64 : advance 0 (0, 0, 0) 65000 = (3232, 3260, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 64000 1000
  simpa only [advance, zero_add, through63, block64] using h

private theorem block65 : advance 65000 (3232, 3260, 0) 1000 = (3284, 3306, 0) := by
  decide +kernel

private theorem through65 : advance 0 (0, 0, 0) 66000 = (3284, 3306, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 65000 1000
  simpa only [advance, zero_add, through64, block65] using h

private theorem block66 : advance 66000 (3284, 3306, 0) 1000 = (3322, 3352, 0) := by
  decide +kernel

private theorem through66 : advance 0 (0, 0, 0) 67000 = (3322, 3352, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 66000 1000
  simpa only [advance, zero_add, through65, block66] using h

private theorem block67 : advance 67000 (3322, 3352, 0) 1000 = (3368, 3405, 0) := by
  decide +kernel

private theorem through67 : advance 0 (0, 0, 0) 68000 = (3368, 3405, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 67000 1000
  simpa only [advance, zero_add, through66, block67] using h

private theorem block68 : advance 68000 (3368, 3405, 0) 1000 = (3406, 3447, 0) := by
  decide +kernel

private theorem through68 : advance 0 (0, 0, 0) 69000 = (3406, 3447, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 68000 1000
  simpa only [advance, zero_add, through67, block68] using h

private theorem block69 : advance 69000 (3406, 3447, 0) 1000 = (3443, 3491, 0) := by
  decide +kernel

private theorem through69 : advance 0 (0, 0, 0) 70000 = (3443, 3491, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 69000 1000
  simpa only [advance, zero_add, through68, block69] using h

private theorem block70 : advance 70000 (3443, 3491, 0) 1000 = (3495, 3537, 0) := by
  decide +kernel

private theorem through70 : advance 0 (0, 0, 0) 71000 = (3495, 3537, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 70000 1000
  simpa only [advance, zero_add, through69, block70] using h

private theorem block71 : advance 71000 (3495, 3537, 0) 1000 = (3545, 3582, 0) := by
  decide +kernel

private theorem through71 : advance 0 (0, 0, 0) 72000 = (3545, 3582, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 71000 1000
  simpa only [advance, zero_add, through70, block71] using h

private theorem block72 : advance 72000 (3545, 3582, 0) 1000 = (3595, 3622, 0) := by
  decide +kernel

private theorem through72 : advance 0 (0, 0, 0) 73000 = (3595, 3622, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 72000 1000
  simpa only [advance, zero_add, through71, block72] using h

private theorem block73 : advance 73000 (3595, 3622, 0) 1000 = (3632, 3668, 0) := by
  decide +kernel

private theorem through73 : advance 0 (0, 0, 0) 74000 = (3632, 3668, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 73000 1000
  simpa only [advance, zero_add, through72, block73] using h

private theorem block74 : advance 74000 (3632, 3668, 0) 1000 = (3681, 3711, 0) := by
  decide +kernel

private theorem through74 : advance 0 (0, 0, 0) 75000 = (3681, 3711, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 74000 1000
  simpa only [advance, zero_add, through73, block74] using h

private theorem block75 : advance 75000 (3681, 3711, 0) 1000 = (3723, 3760, 0) := by
  decide +kernel

private theorem through75 : advance 0 (0, 0, 0) 76000 = (3723, 3760, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 75000 1000
  simpa only [advance, zero_add, through74, block75] using h

private theorem block76 : advance 76000 (3723, 3760, 0) 1000 = (3763, 3803, 0) := by
  decide +kernel

private theorem through76 : advance 0 (0, 0, 0) 77000 = (3763, 3803, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 76000 1000
  simpa only [advance, zero_add, through75, block76] using h

private theorem block77 : advance 77000 (3763, 3803, 0) 1000 = (3813, 3848, 0) := by
  decide +kernel

private theorem through77 : advance 0 (0, 0, 0) 78000 = (3813, 3848, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 77000 1000
  simpa only [advance, zero_add, through76, block77] using h

private theorem block78 : advance 78000 (3813, 3848, 0) 1000 = (3855, 3890, 0) := by
  decide +kernel

private theorem through78 : advance 0 (0, 0, 0) 79000 = (3855, 3890, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 78000 1000
  simpa only [advance, zero_add, through77, block78] using h

private theorem block79 : advance 79000 (3855, 3890, 0) 1000 = (3898, 3938, 0) := by
  decide +kernel

private theorem through79 : advance 0 (0, 0, 0) 80000 = (3898, 3938, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 79000 1000
  simpa only [advance, zero_add, through78, block79] using h

private theorem block80 : advance 80000 (3898, 3938, 0) 1000 = (3944, 3980, 0) := by
  decide +kernel

private theorem through80 : advance 0 (0, 0, 0) 81000 = (3944, 3980, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 80000 1000
  simpa only [advance, zero_add, through79, block80] using h

private theorem block81 : advance 81000 (3944, 3980, 0) 1000 = (3990, 4026, 0) := by
  decide +kernel

private theorem through81 : advance 0 (0, 0, 0) 82000 = (3990, 4026, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 81000 1000
  simpa only [advance, zero_add, through80, block81] using h

private theorem block82 : advance 82000 (3990, 4026, 0) 1000 = (4035, 4070, 0) := by
  decide +kernel

private theorem through82 : advance 0 (0, 0, 0) 83000 = (4035, 4070, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 82000 1000
  simpa only [advance, zero_add, through81, block82] using h

private theorem block83 : advance 83000 (4035, 4070, 0) 1000 = (4078, 4111, 0) := by
  decide +kernel

private theorem through83 : advance 0 (0, 0, 0) 84000 = (4078, 4111, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 83000 1000
  simpa only [advance, zero_add, through82, block83] using h

private theorem block84 : advance 84000 (4078, 4111, 0) 1000 = (4119, 4157, 0) := by
  decide +kernel

private theorem through84 : advance 0 (0, 0, 0) 85000 = (4119, 4157, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 84000 1000
  simpa only [advance, zero_add, through83, block84] using h

private theorem block85 : advance 85000 (4119, 4157, 0) 1000 = (4159, 4202, 0) := by
  decide +kernel

private theorem through85 : advance 0 (0, 0, 0) 86000 = (4159, 4202, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 85000 1000
  simpa only [advance, zero_add, through84, block85] using h

private theorem block86 : advance 86000 (4159, 4202, 0) 1000 = (4205, 4244, 0) := by
  decide +kernel

private theorem through86 : advance 0 (0, 0, 0) 87000 = (4205, 4244, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 86000 1000
  simpa only [advance, zero_add, through85, block86] using h

private theorem block87 : advance 87000 (4205, 4244, 0) 1000 = (4253, 4289, 0) := by
  decide +kernel

private theorem through87 : advance 0 (0, 0, 0) 88000 = (4253, 4289, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 87000 1000
  simpa only [advance, zero_add, through86, block87] using h

private theorem block88 : advance 88000 (4253, 4289, 0) 1000 = (4292, 4326, 0) := by
  decide +kernel

private theorem through88 : advance 0 (0, 0, 0) 89000 = (4292, 4326, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 88000 1000
  simpa only [advance, zero_add, through87, block88] using h

private theorem block89 : advance 89000 (4292, 4326, 0) 1000 = (4338, 4374, 0) := by
  decide +kernel

private theorem through89 : advance 0 (0, 0, 0) 90000 = (4338, 4374, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 89000 1000
  simpa only [advance, zero_add, through88, block89] using h

private theorem block90 : advance 90000 (4338, 4374, 0) 1000 = (4382, 4419, 0) := by
  decide +kernel

private theorem through90 : advance 0 (0, 0, 0) 91000 = (4382, 4419, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 90000 1000
  simpa only [advance, zero_add, through89, block90] using h

private theorem block91 : advance 91000 (4382, 4419, 0) 1000 = (4426, 4460, 0) := by
  decide +kernel

private theorem through91 : advance 0 (0, 0, 0) 92000 = (4426, 4460, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 91000 1000
  simpa only [advance, zero_add, through90, block91] using h

private theorem block92 : advance 92000 (4426, 4460, 0) 1000 = (4478, 4505, 0) := by
  decide +kernel

private theorem through92 : advance 0 (0, 0, 0) 93000 = (4478, 4505, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 92000 1000
  simpa only [advance, zero_add, through91, block92] using h

private theorem block93 : advance 93000 (4478, 4505, 0) 1000 = (4520, 4549, 0) := by
  decide +kernel

private theorem through93 : advance 0 (0, 0, 0) 94000 = (4520, 4549, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 93000 1000
  simpa only [advance, zero_add, through92, block93] using h

private theorem block94 : advance 94000 (4520, 4549, 0) 1000 = (4568, 4588, 0) := by
  decide +kernel

private theorem through94 : advance 0 (0, 0, 0) 95000 = (4568, 4588, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 94000 1000
  simpa only [advance, zero_add, through93, block94] using h

private theorem block95 : advance 95000 (4568, 4588, 0) 1000 = (4616, 4635, 0) := by
  decide +kernel

private theorem through95 : advance 0 (0, 0, 0) 96000 = (4616, 4635, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 95000 1000
  simpa only [advance, zero_add, through94, block95] using h

private theorem block96 : advance 96000 (4616, 4635, 0) 1000 = (4657, 4678, 0) := by
  decide +kernel

private theorem through96 : advance 0 (0, 0, 0) 97000 = (4657, 4678, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 96000 1000
  simpa only [advance, zero_add, through95, block96] using h

private theorem block97 : advance 97000 (4657, 4678, 0) 1000 = (4696, 4721, 0) := by
  decide +kernel

private theorem through97 : advance 0 (0, 0, 0) 98000 = (4696, 4721, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 97000 1000
  simpa only [advance, zero_add, through96, block97] using h

private theorem block98 : advance 98000 (4696, 4721, 0) 1000 = (4739, 4765, 0) := by
  decide +kernel

private theorem through98 : advance 0 (0, 0, 0) 99000 = (4739, 4765, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 98000 1000
  simpa only [advance, zero_add, through97, block98] using h

private theorem block99 : advance 99000 (4739, 4765, 0) 1000 = (4784, 4807, 0) := by
  decide +kernel

private theorem through99 : advance 0 (0, 0, 0) 100000 = (4784, 4807, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 99000 1000
  simpa only [advance, zero_add, through98, block99] using h

private theorem block100 : advance 100000 (4784, 4807, 0) 1 = (4784, 4807, 0) := by
  decide +kernel

private theorem through100 : advance 0 (0, 0, 0) 100001 = (4784, 4807, 0) := by
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0, 0, 0) 100000 1
  simpa only [advance, zero_add, through99, block100] using h

end FiniteCertificate

private theorem evaluated : tally A B (fun _ => true) bad 100001 = (4784,4807,0) := by
  have h := through100
  rwa [advance,tallyFrom_zero] at h

private theorem prefix_of_tally (N a b : ℕ)
    (h : tally A B (fun _ => true) bad N = (a,b,0)) :
      ∀ x < N, count A (x+1) ≤ count B (x+1) := by
  intro x hx
  have h0 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h
  rw [tally_spec] at h0
  have h := all_false_of_count_zero _ _ h0 x hx
  simp only [Bool.true_and,bad,decide_eq_false_iff_not] at h
  exact le_of_not_gt h

theorem target_bound : target_pred 100000 := by
  refine ⟨by norm_num,?_⟩
  intro x _ hx
  have hx' : x < 100001 := by
    have h : x ≤ 100000 := by exact_mod_cast hx
    omega
  rw [residue_count 1 x,residue_count 2 x]
  exact prefix_of_tally 100001 4784 4807 evaluated x hx'

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

end SharpBounds
