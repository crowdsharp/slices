import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Prime.Factorial
/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b36-chebyshev-mod4-strict-lead-fraction-p1000/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

namespace SharpBounds

/-- Chebyshev mod-4 Strict Lead Fraction Across Odd Primes p ≤ 1000: #{p : π(p;4,3) > π(p;4,1)} / 167 ≥ C (`|{3 <= p <= 1000 prime : pi(p; 4, 3) > pi(p; 4, 1)}| / |{3 <= p <= 1000 prime}| >= C  (163 / 167 = 0.976048...)`). -/
def target_pred (C : ℝ) : Prop :=
  C * ((((Finset.Icc 3 1000).filter Nat.Prime).card : ℕ) : ℝ) ≤ (((((Finset.Icc 3 1000).filter Nat.Prime).filter (fun x => (((Finset.Icc 3 x).filter (fun p => Nat.Prime p ∧ p % 4 = 1)).card) < (((Finset.Icc 3 x).filter (fun p => Nat.Prime p ∧ p % 4 = 3)).card))).card : ℕ) : ℝ)

private def smallFactorial : ℕ := 263130836933693530167218012160000000
private theorem smallFactorial_value : (32 : ℕ).factorial = smallFactorial := by decide +kernel

-- The finite certificate uses fast coprimality tests for 32 < n < 33².
private def primeTest (n : ℕ) : Bool :=
  if 32 < n ∧ n < 1089 then decide (n.Coprime smallFactorial)
  else decide (2 ≤ n ∧ n.minFac = n)

private theorem prime_correct (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  by_cases hb : 32 < n ∧ n < 1089
  · rw [primeTest, ite_eq_left hb, decide_eq_true_eq, ← smallFactorial_value,
      Nat.coprime_factorial_iff (by omega : n ≠ 1)]
    constructor
    · intro h
      by_contra hnp
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      nlinarith only [hs, hb.2, Nat.mul_self_le_mul_self (show 33 ≤ n.minFac by omega)]
    · intro hp
      simpa only [hp.minFac_eq] using hb.1
  · simp only [primeTest, ite_eq_right hb, decide_eq_true_eq, Nat.prime_def_minFac]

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

private def residue (r : ℕ) (n : ℕ) : Bool := decide (n%4=r)
private abbrev A := primeAt 3 (residue 1)
private abbrev B := primeAt 3 (residue 3)
private abbrev live := primeAt 3 (fun _ => true)

private theorem residue_count (r N : ℕ) :
    ((Finset.Icc 3 N).filter (fun p => Nat.Prime p ∧ p%4=r)).card =
      count (primeAt 3 (residue r)) (N+1) :=
  prime_count 3 N _ _ (fun _ => by simp only [residue,decide_eq_true_eq])

private theorem all_count (N : ℕ) :
    ((Finset.Icc 3 N).filter Nat.Prime).card = count live (N+1) := by
  apply count_Icc
  intro x
  simp only [primeAt_correct,and_true]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem evaluated : (tally A B live (fun a b => decide (a<b)) 1001).2.2 = 163 := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem evaluated_total : count live 1001 = 167 := by decide +kernel

theorem target_bound : target_pred (163/167 : ℝ) := by
  unfold target_pred
  rw [all_count,evaluated_total,Finset.filter_filter]
  rw [race_count 3 1000 A B live (fun a b => decide (a<b)) _ (by
    intro x
    rw [← residue_count 1 x,← residue_count 3 x]
    simp only [Bool.and_eq_true,primeAt_correct,decide_eq_true_eq,and_true,and_assoc])]
  rw [evaluated]
  norm_num

#print axioms target_bound

end SharpBounds
