/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sa/b44-sato-tate-chebyshev-bias-37a1-p100/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Sarnak Elliptic Chebyshev-Bias Positive-Trace Fraction (1/24) #{p≤97, p≠37 : a_p(E_{37a1}) > 0} ≤ C (5/12) (`(1 / 24) * |{2 <= p <= 97 prime, p != 37 : #E_{37a1}^{aff}(F_p) < p}| <= C  (1/2 -> sharp 5/12)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 2 97).filter (fun p => Nat.Prime p ∧ p ≠ 37 ∧ ((Finset.Icc 0 (p - 1) ×ˢ Finset.Icc 0 (p - 1)).filter (fun xy => (xy.2 ^ 2 + xy.2) % p = (xy.1 ^ 3 + p ^ 2 - xy.1) % p)).card < p)).card : ℕ) : ℝ) / 24 ≤ C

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

private def pointCount (p : ℕ) : ℕ := listCount p (fun x y => (y ^ 2 + y) % p = (x ^ 3 + p ^ 2 - x) % p)

private theorem pointCount_eq (p : ℕ) (hp : 0 < p) :
    pointCount p =
      ((Finset.Icc 0 (p - 1) ×ˢ Finset.Icc 0 (p - 1)).filter
        (fun pt => (pt.2 ^ 2 + pt.2) % p = (pt.1 ^ 3 + p ^ 2 - pt.1) % p)).card := by
  rw [← range_eq_Icc p hp]
  exact (card_product_filter p _).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem target_bound : target_pred (5/12) := by
  have h0 : ((Finset.Icc 2 97).filter (fun p => Nat.Prime p ∧ p ≠ 37 ∧ pointCount p < p)).card = 10 := by
    unfold pointCount
    decide
  unfold target_pred
  have hfilter : (Finset.Icc 2 97).filter
      (fun p => Nat.Prime p ∧ p ≠ 37 ∧
        ((Finset.Icc 0 (p - 1) ×ˢ Finset.Icc 0 (p - 1)).filter
          (fun xy => (xy.2 ^ 2 + xy.2) % p = (xy.1 ^ 3 + p ^ 2 - xy.1) % p)).card < p) =
      (Finset.Icc 2 97).filter (fun p => Nat.Prime p ∧ p ≠ 37 ∧ pointCount p < p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    by_cases h : 0 < p
    · rw [pointCount_eq p h]
    · omega
  rw [hfilter, h0]
  norm_num

#print axioms target_bound

end SharpBounds
