/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b32-chebyshev-bias-mod8-nonres-100/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

open Classical

namespace SharpBounds

/-- Certified mod-8 prime race at `x = 100`: `π(100; 8, 1) < C` and `C ≤ π(100; 8, r)` for all `r ∈ {3, 5, 7}` (`C = 6` exact). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 1 100).filter (fun p => Nat.Prime p ∧ p % 8 = 1)).card : ℝ) < C ∧
  ∀ r ∈ ({3, 5, 7} : Finset ℕ),
    C ≤ (((Finset.Icc 1 100).filter (fun p => Nat.Prime p ∧ p % 8 = r)).card : ℝ)

private def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt - 1)).all (fun k => decide (n % (k + 2) ≠ 0))

private theorem prime_correct (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeTest, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h d hd hmax
    simpa only [Nat.sub_add_cancel hd] using h (d - 2) (by omega)
  · intro h k hk
    exact h (k + 2) (by omega) (by omega)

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

private theorem residue (r : ℕ) :
    ((Finset.Icc 1 100).filter (fun p => Nat.Prime p ∧ p%8=r)).card =
      count (primeAt 1 (fun p => decide (p%8=r))) 101 :=
  prime_count 1 100 _ _ (fun _ => by simp only [decide_eq_true_eq])

theorem target_bound : target_pred 6 := by
  have h₁ : count (primeAt 1 (fun p => decide (p % 8 = 1))) 101 = 5 := by decide +kernel
  have hrest : ∀ r ∈ ({3, 5, 7} : Finset ℕ),
      6 ≤ count (primeAt 1 (fun p => decide (p % 8 = r))) 101 := by decide +kernel
  constructor
  · rw [residue 1, h₁]
    norm_num
  · intro r hr
    rw [residue r]
    exact_mod_cast hrest r hr

#print axioms target_bound

end SharpBounds
