/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b29-chebyshev-bias-first-lead-change/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Smallest integer `x ≤ C` where `π(x; 4, 1) > π(x; 4, 3)` (`C = 26861` exact, Leech 1957). -/
def target_pred (C : ℝ) : Prop :=
  ∃ x : ℕ, 1 ≤ x ∧ (x : ℝ) ≤ C ∧
    ((Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ p % 4 = 3)).card <
      ((Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ p % 4 = 1)).card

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

-- For n < 164², any composite n has a prime factor at most 163.
private def smallFactorial : ℕ := 2004401576545302577599591653441552787812849977066285969791842909503537700391898214353410600501293996807267197132074467682448564494675371562796423038301229264886150247730010662205704969956173185881152129393638460096840367667292791327201696065980922331136000000000000000000000000000000000000000

private theorem smallFactorial_value : (163 : ℕ).factorial = smallFactorial := by decide +kernel

private def primeTest (n : ℕ) : Bool :=
  if 163 < n ∧ n < 26896 then decide (n.Coprime smallFactorial)
  else decide (2 ≤ n) && trial n (n.sqrt-1)

private theorem prime_correct (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  by_cases hb : 163 < n ∧ n < 26896
  · rw [primeTest, ite_eq_left hb, decide_eq_true_eq, ← smallFactorial_value,
      Nat.coprime_factorial_iff (by omega : n ≠ 1)]
    constructor
    · intro h
      by_contra hnp
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      nlinarith only [hs, hb.2, Nat.mul_self_le_mul_self (show 164 ≤ n.minFac by omega)]
    · intro hp
      simpa only [hp.minFac_eq] using hb.1
  · rw [primeTest, ite_eq_right hb, Nat.prime_def_le_sqrt]
    simp only [Bool.and_eq_true, decide_eq_true_eq, trial_correct]
    exact and_congr_right fun _ => ⟨fun h d hd hb => h d hd (by omega),
      fun h d hd hb => h d hd (by omega)⟩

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

private def residue (r : ℕ) (n : ℕ) : Bool := decide (n%4=r)
private abbrev A := primeAt 1 (residue 1)
private abbrev B := primeAt 1 (residue 3)
private def bad (a b : ℕ) : Bool := decide (b<a)
private abbrev advance := tallyFrom A B (fun _ => true) bad

private theorem residue_count (r N : ℕ) :
    ((Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ p%4=r)).card =
      count (primeAt 1 (residue r)) (N+1) :=
  prime_count 1 N _ _ (fun _ => by simp only [residue,decide_eq_true_eq])

private theorem advance_prefix (n k total : ℕ) (before after : ℕ × ℕ × ℕ)
    (hTotal : n+k = total) (hPrefix : advance 0 (0,0,0) n = before)
    (hBlock : advance n before k = after) : advance 0 (0,0,0) total = after := by
  rw [← hTotal]
  have h := tallyFrom_append A B (fun _ => true) bad 0 (0,0,0) n k
  simpa only [advance, zero_add, hPrefix, hBlock] using h

section FiniteCertificate
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

private theorem through0 : advance 0 (0,0,0) 1000 = (80,87,0) := by decide +kernel

private theorem block1 : advance 1000 (80,87,0) 1000 = (147,155,0) := by decide +kernel

private theorem through1 : advance 0 (0,0,0) 2000 = (147,155,0) :=
  advance_prefix 1000 1000 2000 (80,87,0) (147,155,0) rfl through0 block1

private theorem block2 : advance 2000 (147,155,0) 1000 = (211,218,0) := by decide +kernel

private theorem through2 : advance 0 (0,0,0) 3000 = (211,218,0) :=
  advance_prefix 2000 1000 3000 (147,155,0) (211,218,0) rfl through1 block2

private theorem block3 : advance 3000 (211,218,0) 1000 = (269,280,0) := by decide +kernel

private theorem through3 : advance 0 (0,0,0) 4000 = (269,280,0) :=
  advance_prefix 3000 1000 4000 (211,218,0) (269,280,0) rfl through2 block3

private theorem block4 : advance 4000 (269,280,0) 1000 = (329,339,0) := by decide +kernel

private theorem through4 : advance 0 (0,0,0) 5000 = (329,339,0) :=
  advance_prefix 4000 1000 5000 (269,280,0) (329,339,0) rfl through3 block4

private theorem block5 : advance 5000 (329,339,0) 1000 = (383,399,0) := by decide +kernel

private theorem through5 : advance 0 (0,0,0) 6000 = (383,399,0) :=
  advance_prefix 5000 1000 6000 (329,339,0) (383,399,0) rfl through4 block5

private theorem block6 : advance 6000 (383,399,0) 1000 = (442,457,0) := by decide +kernel

private theorem through6 : advance 0 (0,0,0) 7000 = (442,457,0) :=
  advance_prefix 6000 1000 7000 (383,399,0) (442,457,0) rfl through5 block6

private theorem block7 : advance 7000 (442,457,0) 1000 = (499,507,0) := by decide +kernel

private theorem through7 : advance 0 (0,0,0) 8000 = (499,507,0) :=
  advance_prefix 7000 1000 8000 (442,457,0) (499,507,0) rfl through6 block7

private theorem block8 : advance 8000 (499,507,0) 1000 = (554,562,0) := by decide +kernel

private theorem through8 : advance 0 (0,0,0) 9000 = (554,562,0) :=
  advance_prefix 8000 1000 9000 (499,507,0) (554,562,0) rfl through7 block8

private theorem block9 : advance 9000 (554,562,0) 1000 = (609,619,0) := by decide +kernel

private theorem through9 : advance 0 (0,0,0) 10000 = (609,619,0) :=
  advance_prefix 9000 1000 10000 (554,562,0) (609,619,0) rfl through8 block9

private theorem block10 : advance 10000 (609,619,0) 1000 = (659,675,0) := by decide +kernel

private theorem through10 : advance 0 (0,0,0) 11000 = (659,675,0) :=
  advance_prefix 10000 1000 11000 (609,619,0) (659,675,0) rfl through9 block10

private theorem block11 : advance 11000 (659,675,0) 1000 = (707,730,0) := by decide +kernel

private theorem through11 : advance 0 (0,0,0) 12000 = (707,730,0) :=
  advance_prefix 11000 1000 12000 (659,675,0) (707,730,0) rfl through10 block11

private theorem block12 : advance 12000 (707,730,0) 1000 = (766,780,0) := by decide +kernel

private theorem through12 : advance 0 (0,0,0) 13000 = (766,780,0) :=
  advance_prefix 12000 1000 13000 (707,730,0) (766,780,0) rfl through11 block12

private theorem block13 : advance 13000 (766,780,0) 1000 = (818,833,0) := by decide +kernel

private theorem through13 : advance 0 (0,0,0) 14000 = (818,833,0) :=
  advance_prefix 13000 1000 14000 (766,780,0) (818,833,0) rfl through12 block13

private theorem block14 : advance 14000 (818,833,0) 1000 = (866,887,0) := by decide +kernel

private theorem through14 : advance 0 (0,0,0) 15000 = (866,887,0) :=
  advance_prefix 14000 1000 15000 (818,833,0) (866,887,0) rfl through13 block14

private theorem block15 : advance 15000 (866,887,0) 1000 = (920,941,0) := by decide +kernel

private theorem through15 : advance 0 (0,0,0) 16000 = (920,941,0) :=
  advance_prefix 15000 1000 16000 (866,887,0) (920,941,0) rfl through14 block15

private theorem block16 : advance 16000 (920,941,0) 1000 = (967,992,0) := by decide +kernel

private theorem through16 : advance 0 (0,0,0) 17000 = (967,992,0) :=
  advance_prefix 16000 1000 17000 (920,941,0) (967,992,0) rfl through15 block16

private theorem block17 : advance 17000 (967,992,0) 1000 = (1017,1046,0) := by decide +kernel

private theorem through17 : advance 0 (0,0,0) 18000 = (1017,1046,0) :=
  advance_prefix 17000 1000 18000 (967,992,0) (1017,1046,0) rfl through16 block17

private theorem block18 : advance 18000 (1017,1046,0) 1000 = (1068,1089,0) := by decide +kernel

private theorem through18 : advance 0 (0,0,0) 19000 = (1068,1089,0) :=
  advance_prefix 18000 1000 19000 (1017,1046,0) (1068,1089,0) rfl through17 block18

private theorem block19 : advance 19000 (1068,1089,0) 1000 = (1125,1136,0) := by decide +kernel

private theorem through19 : advance 0 (0,0,0) 20000 = (1125,1136,0) :=
  advance_prefix 19000 1000 20000 (1068,1089,0) (1125,1136,0) rfl through18 block19

private theorem block20 : advance 20000 (1125,1136,0) 1000 = (1172,1187,0) := by decide +kernel

private theorem through20 : advance 0 (0,0,0) 21000 = (1172,1187,0) :=
  advance_prefix 20000 1000 21000 (1125,1136,0) (1172,1187,0) rfl through19 block20

private theorem block21 : advance 21000 (1172,1187,0) 1000 = (1223,1240,0) := by decide +kernel

private theorem through21 : advance 0 (0,0,0) 22000 = (1223,1240,0) :=
  advance_prefix 21000 1000 22000 (1172,1187,0) (1223,1240,0) rfl through20 block21

private theorem block22 : advance 22000 (1223,1240,0) 1000 = (1272,1291,0) := by decide +kernel

private theorem through22 : advance 0 (0,0,0) 23000 = (1272,1291,0) :=
  advance_prefix 22000 1000 23000 (1223,1240,0) (1272,1291,0) rfl through21 block22

private theorem block23 : advance 23000 (1272,1291,0) 1000 = (1327,1340,0) := by decide +kernel

private theorem through23 : advance 0 (0,0,0) 24000 = (1327,1340,0) :=
  advance_prefix 23000 1000 24000 (1272,1291,0) (1327,1340,0) rfl through22 block23

private theorem block24 : advance 24000 (1327,1340,0) 1000 = (1372,1389,0) := by decide +kernel

private theorem through24 : advance 0 (0,0,0) 25000 = (1372,1389,0) :=
  advance_prefix 24000 1000 25000 (1327,1340,0) (1372,1389,0) rfl through23 block24

private theorem block25 : advance 25000 (1372,1389,0) 1000 = (1423,1436,0) := by decide +kernel

private theorem through25 : advance 0 (0,0,0) 26000 = (1423,1436,0) :=
  advance_prefix 25000 1000 26000 (1372,1389,0) (1423,1436,0) rfl through24 block25

private theorem block26 : advance 26000 (1423,1436,0) 861 = (1472,1472,0) := by decide +kernel

private theorem through26 : advance 0 (0,0,0) 26861 = (1472,1472,0) :=
  advance_prefix 26000 861 26861 (1423,1436,0) (1472,1472,0) rfl through25 block26

end FiniteCertificate

private theorem evaluated : tally A B (fun _ => true) bad 26861 = (1472,1472,0) := by
  have h := through26
  rwa [advance,tallyFrom_zero] at h

private theorem compared (n a b k : ℕ)
    (h : tally A B (fun _ => true) bad n = (a,b,k)) (hab : b < a) :
    count B n < count A n := by
  rw [tally_spec] at h
  have ha := congrArg Prod.fst h
  have hb := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h
  change count A n = a at ha
  change count B n = b at hb
  omega

private theorem next_from (n : ℕ) (s : ℕ × ℕ × ℕ)
    (h : tally A B (fun _ => true) bad n = s) :
    tally A B (fun _ => true) bad (n+1) = race_step A B (fun _ => true) bad n s := by
  simp only [tally,h,race_step]

private theorem evaluated_step :
    race_step A B (fun _ => true) bad 26861 (1472,1472,0) = (1473,1472,1) := by
  decide +kernel

private theorem evaluated_next :
    tally A B (fun _ => true) bad 26862 = (1473,1472,1) :=
  (next_from 26861 (1472,1472,0) evaluated).trans evaluated_step

theorem target_bound : target_pred 26861 := by
  refine ⟨26861,by norm_num,by norm_num,?_⟩
  rw [residue_count 1 26861,residue_count 3 26861]
  exact compared 26862 1473 1472 1 evaluated_next (by decide)

set_option pp.fullNames true in
#print axioms target_bound

end SharpBounds
