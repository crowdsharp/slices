/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sa/b41-sato-tate-noncm-fourth-moment-p50/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Empirical Sato–Tate Fourth Moment (1/14) ∑_{3≤p≤50, p≠23} a_p(E)⁴ / p² ≤ C on Non-CM y² = x³ − x + 1 (`(1/14) * sum_{3<=p<=50 prime, p!=23} a_p(y^2=x^3-x+1)^4 / p^2 <= C  (3 CM limit -> 2.435723...)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 3 50).filter (fun p => Nat.Prime p ∧ p ≠ 23)).sum (fun p => (((p : ℝ) - ((((Finset.Icc 0 (p - 1) ×ˢ Finset.Icc 0 (p - 1)).filter (fun pt => (pt.2 ^ 2 + pt.1) % p = (pt.1 ^ 3 + 1) % p)).card : ℕ) : ℝ)) ^ 4) / ((p ^ 2 : ℕ) : ℝ))) / 14) ≤ C

private theorem sum_range_list (p : ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ Finset.range p, f x) = ((List.range p).map f).sum := rfl

private def listCount (p : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] : ℕ :=
  ((List.range p).map (fun x => ((List.range p).map (fun y => if P x y then 1 else 0)).sum)).sum

private theorem card_product_filter (p : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (((Finset.range p ×ˢ Finset.range p).filter (fun xy => P xy.1 xy.2)).card) =
      listCount p P := by
  refine (Finset.sum_boole (R := ℕ) (fun xy : ℕ × ℕ => P xy.1 xy.2) _).symm.trans ?_
  simp only [Finset.sum_product, sum_range_list, listCount]

private theorem range_eq_Icc (p : ℕ) (hp : 0 < p) : Finset.range p = Finset.Icc 0 (p - 1) := by
  ext x
  simp only [Finset.mem_range, Finset.mem_Icc, Nat.zero_le, true_and]
  omega

private def pointCount (p : ℕ) : ℕ := listCount p (fun x y => (y ^ 2 + x) % p = (x ^ 3 + 1) % p)

private theorem pointCount_eq (p : ℕ) (hp : 0 < p) :
    pointCount p =
      ((Finset.Icc 0 (p - 1) ×ˢ Finset.Icc 0 (p - 1)).filter
        (fun pt => (pt.2 ^ 2 + pt.1) % p = (pt.1 ^ 3 + 1) % p)).card := by
  rw [← range_eq_Icc p hp]
  exact (card_product_filter p _).symm

theorem target_bound : target_pred (628648099161107944648547418517086/258095084095378546597367986524325) := by
  have hp : (Finset.Icc 3 50).filter (fun p => Nat.Prime p ∧ p ≠ 23) =
      ({3, 5, 7, 11, 13, 17, 19, 29, 31, 37, 41, 43, 47} : Finset ℕ) := by decide
  have hp3 : pointCount 3 = 6 := by decide
  have hp5 : pointCount 5 = 7 := by decide
  have hp7 : pointCount 7 = 11 := by decide
  have hp11 : pointCount 11 = 9 := by decide
  have hp13 : pointCount 13 = 18 := by decide
  have hp17 : pointCount 17 = 13 := by decide
  have hp19 : pointCount 19 = 21 := by decide
  have hp29 : pointCount 29 = 36 := by decide
  have hp31 : pointCount 31 = 34 := by decide
  have hp37 : pointCount 37 = 35 := by decide
  have hp41 : pointCount 41 = 50 := by decide
  have hp43 : pointCount 43 = 51 := by decide
  have hp47 : pointCount 47 = 38 := by decide
  unfold target_pred
  rw [hp]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, ← pointCount_eq, hp3, hp5, hp7, hp11, hp13, hp17, hp19, hp29, hp31, hp37, hp41, hp43, hp47]
  norm_num

#print axioms target_bound

end SharpBounds
