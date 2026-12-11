/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pi/b46-piltz-d5-quinary-summatory-n30/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Summatory Quinary Divisor Count D₅(30) = ∑_{n=1}^{30} d₅(n) = #{abcde ≤ 30} ≥ C (Exact 1,011) (`|{(a,b,c,d,e) in [1,30]^5 : a*b*c*d*e <= 30}| = D_5(30) >= C  (900 -> sharp 1011)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 30 ×ˢ (Finset.Icc 1 30 ×ˢ (Finset.Icc 1 30 ×ˢ (Finset.Icc 1 30 ×ˢ Finset.Icc 1 30)))).filter (fun x => x.1 * x.2.1 * x.2.2.1 * x.2.2.2.1 * x.2.2.2.2 ≤ 30)).card : ℕ) : ℝ)

private theorem sumOnes {α : Type*} (s : Finset α) : (∑ _ ∈ s, (1:ℕ)) = s.card := by simp

private abbrev NTuple : ℕ → Type
  | 0 => ℕ
  | k+1 => ℕ × NTuple k

private def box (N : ℕ) : (k : ℕ) → Finset (NTuple k)
  | 0 => (show Finset ℕ from Finset.Icc 1 N)
  | k+1 => Finset.Icc 1 N ×ˢ box N k

private def productTuple : (k : ℕ) → NTuple k → ℕ
  | 0, a => a
  | k+1, a => a.1 * productTuple k a.2

private def countTuples : ℕ → ℕ → ℕ
  | 0, N => N
  | k+1, N => ((List.range' 1 N).map (fun a => countTuples k (N/a))).sum

private theorem count_zero (k : ℕ) : countTuples k 0=0 := by
  cases k <;> simp [countTuples]

private theorem tuple_card (k N X : ℕ) (hX : X ≤ N) :
    ((box N k).filter (fun a => productTuple k a ≤ X)).card = countTuples k X := by
  induction k generalizing X with
  | zero =>
      change ((Finset.Icc 1 N).filter (fun x : ℕ => x ≤ X)).card = X
      have he : (Finset.Icc 1 N).filter (fun x : ℕ => x ≤ X) = Finset.Icc 1 X := by
        ext x
        simp only [Finset.mem_filter,Finset.mem_Icc]
        omega
      simp only [he,Nat.card_Icc,Nat.add_sub_cancel]
  | succ k ih =>
      change ((Finset.Icc 1 N ×ˢ box N k).filter
        (fun a => a.1*productTuple k a.2 ≤ X)).card = _
      rw [← sumOnes,Finset.sum_filter,Finset.sum_product]
      have term (a : ℕ) (ha : a ∈ Finset.Icc 1 N) :
          (∑ b ∈ box N k, if a*productTuple k b ≤ X then 1 else 0) = countTuples k (X/a) := by
        have ha' : 0 < a := (Finset.mem_Icc.mp ha).1
        have hiff (b : NTuple k) : a*productTuple k b ≤ X ↔ productTuple k b ≤ X/a := by
          rw [Nat.le_div_iff_mul_le ha',Nat.mul_comm]
        simp_rw [hiff]
        rw [← Finset.sum_filter,sumOnes]
        have h : X/a ≤ N := (Nat.div_le_self _ _).trans hX
        exact ih (X/a) h
      calc
        _ = ∑ a ∈ Finset.Icc 1 N, countTuples k (X/a) :=
          Finset.sum_congr rfl (fun a ha => term a ha)
        _ = ∑ a ∈ Finset.Icc 1 X, countTuples k (X/a) := by
          symm
          apply Finset.sum_subset (fun a ha => Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp ha).1,(Finset.mem_Icc.mp ha).2.trans hX⟩)
          intro a ha hn
          have ha' := (Finset.mem_Icc.mp ha).1
          have hlt : X < a := by
            by_contra! h
            exact hn (Finset.mem_Icc.mpr ⟨ha',h⟩)
          rw [Nat.div_eq_of_lt hlt,count_zero]
        _ = _ := by
          change (∑ a ∈ Finset.Icc 1 X, countTuples k (X/a)) =
            ((List.range' 1 X).map (fun a => countTuples k (X/a))).sum
          rw [Nat.Icc_eq_range']
          simp


private theorem locked_card (N : ℕ) :
    ((box N 4).filter (fun a => a.1*a.2.1*a.2.2.1*a.2.2.2.1*a.2.2.2.2 ≤ N)).card = countTuples 4 N := by
  have he : (box N 4).filter (fun a => a.1*a.2.1*a.2.2.1*a.2.2.2.1*a.2.2.2.2 ≤ N) =
      (box N 4).filter (fun a => productTuple 4 a ≤ N) := by
    apply Finset.filter_congr
    intro a _
    simp [productTuple,Nat.mul_assoc]
  rw [he,tuple_card 4 N N le_rfl]

private theorem count_exact : countTuples 4 30 = 1011 := by
  decide +kernel

theorem target_bound : target_pred 1011 := by
  change (1011:ℝ) ≤ (((box 30 4).filter (fun a => a.1*a.2.1*a.2.2.1*a.2.2.2.1*a.2.2.2.2 ≤ 30)).card:ℝ)
  rw [locked_card,count_exact]
  norm_num

theorem coefficient_ceiling (C : ℝ) (h : target_pred C) : C ≤ 1011 := by
  change C ≤ (((box 30 4).filter (fun a => a.1*a.2.1*a.2.2.1*a.2.2.2.1*a.2.2.2.2 ≤ 30)).card:ℝ) at h
  rw [locked_card,count_exact] at h
  exact h

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
