import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/- @donor: power-logarithm-normalization | Normalizes exact positive-data bounds by powers of log using symbolic powers of 2 and 5. -/
section CrowdSharpDonor
namespace CrowdSharpLogNormalization

theorem log_two_five_lower (i j : ℕ) :
    (i : ℝ) * 0.6931471803 + (j : ℝ) * 1.6094379123 ≤
      Real.log ((2 : ℝ)^i * (5 : ℝ)^j) := by
  have h2 : (2 : ℝ)^i ≠ 0 := pow_ne_zero _ (by norm_num)
  have h5 : (5 : ℝ)^j ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [Real.log_mul h2 h5, Real.log_pow, Real.log_pow]
  exact add_le_add
    (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg i))
    (mul_le_mul_of_nonneg_left Real.log_five_gt_d9.le (Nat.cast_nonneg j))

theorem powerLogBound (count C x lower : ℝ) (k : ℕ)
    (hc : 0 ≤ C) (hx : 0 ≤ x) (hl : 0 ≤ lower) (hlog : lower ≤ Real.log x)
    (h : count ≤ C * (x * lower^k)) : count ≤ C * (x * (Real.log x)^k) :=
  h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hlog k) hx) hc)

example : (4.605170185 : ℝ) ≤ Real.log 100 := by
  have h := log_two_five_lower 2 2
  norm_num at h ⊢
  linarith only [h]

end CrowdSharpLogNormalization
end CrowdSharpDonor
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under slices/te/b36-ternary-divisor-sum-n100-normalized-upper/ (exclude .lake/) -/



open Classical

namespace SharpBounds

/-- Normalized Ternary Divisor Sum (∑_{n≤100} d₃(n)) / (100 (log 100)²) ≤ C (`(sum_{n=1}^{100} d_3(n)) / (100 * (log 100)^2) <= C  (1471 / (100 * (log 100)^2) = 0.6936195...)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 1 100 ×ˢ (Finset.Icc 1 100 ×ˢ Finset.Icc 1 100)).filter (fun t => t.1 * t.2.1 * t.2.2 ≤ 100)).card : ℝ)) ≤ C * (100 * (Real.log 100) ^ 2)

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
    ((box N 2).filter (fun a => a.1*a.2.1*a.2.2 ≤ N)).card = countTuples 2 N := by
  have he : (box N 2).filter (fun a => a.1*a.2.1*a.2.2 ≤ N) =
      (box N 2).filter (fun a => productTuple 2 a ≤ N) := by
    apply Finset.filter_congr
    intro a _
    simp [productTuple,Nat.mul_assoc]
  rw [he,tuple_card 2 N N le_rfl]

theorem target_bound : target_pred (69361951606/100000000000) := by
  change (((box 100 2).filter (fun a => a.1*a.2.1*a.2.2 ≤ 100)).card:ℝ) ≤ _
  have hc : countTuples 2 100 = 1471 := by decide +kernel
  rw [locked_card, hc]
  have hl := CrowdSharpLogNormalization.log_two_five_lower 2 2
  norm_num at hl
  exact CrowdSharpLogNormalization.powerLogBound _ _ 100 4.605170185 2
    (by norm_num) (by norm_num) (by norm_num) (by linarith only [hl]) (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
