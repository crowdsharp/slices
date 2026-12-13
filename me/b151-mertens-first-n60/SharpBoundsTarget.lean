import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Mertens First Sum ∑_{p≤60} (ln p)/p (N = 60). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 60), Real.log (p : ℝ) / (p : ℝ)

end SharpBounds

namespace SharpBounds
private noncomputable def expansion (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 10, t ^ (2*i+1) / (2*(i:ℝ)+1)

private theorem logLower (m j : ℕ) (t L : ℝ) (h0 : 0 ≤ t) (h1 : t < 1)
    (hfac : (2:ℝ)^j * ((1+t)/(1-t)) ≤ (m:ℝ))
    (hnum : L ≤ j * (0.6931471803:ℝ) + 2*expansion t) :
    L ≤ Real.log (m:ℝ) := by
  have hL := Real.sum_range_le_log_div h0 h1 10
  push_cast at hL
  have jL := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j)
  have ht : 0 < (1+t)/(1-t) := div_pos (by linarith) (by linarith)
  have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^j * ((1+t)/(1-t))) hfac
  rw [Real.log_mul (by positivity) ht.ne', Real.log_pow] at hlog
  unfold expansion at hnum
  linarith only [hL,jL,hnum,hlog]


private theorem term2 : (3465735901/10000000000 : ℝ) ≤ Real.log (2 : ℝ) / 2 := by
  have h : (6931471803/10000000000 : ℝ) ≤ Real.log (2 : ℝ) := by
    apply logLower 2 1 (0/1 : ℝ) (6931471803/10000000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (3465735901/10000000000 : ℝ) ≤ (6931471803/10000000000 : ℝ) / 2).trans
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem term3 : (3662040961/10000000000 : ℝ) ≤ Real.log (3 : ℝ) / 3 := by
  have h : (2746530721/2500000000 : ℝ) ≤ Real.log (3 : ℝ) := by
    apply logLower 3 1 (1/5 : ℝ) (2746530721/2500000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (3662040961/10000000000 : ℝ) ≤ (2746530721/2500000000 : ℝ) / 3).trans
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem term5 : (3218875823/10000000000 : ℝ) ≤ Real.log (5 : ℝ) / 5 := by
  have h : (16094379119/10000000000 : ℝ) ≤ Real.log (5 : ℝ) := by
    apply logLower 5 2 (1/9 : ℝ) (16094379119/10000000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (3218875823/10000000000 : ℝ) ≤ (16094379119/10000000000 : ℝ) / 5).trans
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem term7 : (69496791/250000000 : ℝ) ≤ Real.log (7 : ℝ) / 7 := by
  have h : (3891820297/2000000000 : ℝ) ≤ Real.log (7 : ℝ) := by
    apply logLower 7 2 (3/11 : ℝ) (3891820297/2000000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (69496791/250000000 : ℝ) ≤ (3891820297/2000000000 : ℝ) / 7).trans
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem term11 : (272488099/1250000000 : ℝ) ≤ Real.log (11 : ℝ) / 11 := by
  have h : (299736909/125000000 : ℝ) ≤ Real.log (11 : ℝ) := by
    apply logLower 11 3 (3/19 : ℝ) (299736909/125000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (272488099/1250000000 : ℝ) ≤ (299736909/125000000 : ℝ) / 11).trans
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem term13 : (986518983/5000000000 : ℝ) ≤ Real.log (13 : ℝ) / 13 := by
  have h : (12824746783/5000000000 : ℝ) ≤ Real.log (13 : ℝ) := by
    apply logLower 13 3 (5/21 : ℝ) (12824746783/5000000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (986518983/5000000000 : ℝ) ≤ (12824746783/5000000000 : ℝ) / 13).trans
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem term17 : (416649021/2500000000 : ℝ) ≤ Real.log (17 : ℝ) / 17 := by
  have h : (2833213343/1000000000 : ℝ) ≤ Real.log (17 : ℝ) := by
    apply logLower 17 4 (1/33 : ℝ) (2833213343/1000000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (416649021/2500000000 : ℝ) ≤ (2833213343/1000000000 : ℝ) / 17).trans
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem term19 : (61988189/400000000 : ℝ) ≤ Real.log (19 : ℝ) / 19 := by
  have h : (29444389781/10000000000 : ℝ) ≤ Real.log (19 : ℝ) := by
    apply logLower 19 4 (3/35 : ℝ) (29444389781/10000000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (61988189/400000000 : ℝ) ≤ (29444389781/10000000000 : ℝ) / 19).trans
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem term23 : (681629177/5000000000 : ℝ) ≤ Real.log (23 : ℝ) / 23 := by
  have h : (7838735537/2500000000 : ℝ) ≤ Real.log (23 : ℝ) := by
    apply logLower 23 4 (7/39 : ℝ) (7838735537/2500000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (681629177/5000000000 : ℝ) ≤ (7838735537/2500000000 : ℝ) / 23).trans
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem term29 : (290284123/2500000000 : ℝ) ≤ Real.log (29 : ℝ) / 29 := by
  have h : (33672958289/10000000000 : ℝ) ≤ Real.log (29 : ℝ) := by
    apply logLower 29 4 (13/45 : ℝ) (33672958289/10000000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (290284123/2500000000 : ℝ) ≤ (33672958289/10000000000 : ℝ) / 29).trans
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem term31 : (1107737807/10000000000 : ℝ) ≤ Real.log (31 : ℝ) / 31 := by
  have h : (17169936017/5000000000 : ℝ) ≤ Real.log (31 : ℝ) := by
    apply logLower 31 4 (15/47 : ℝ) (17169936017/5000000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (1107737807/10000000000 : ℝ) ≤ (17169936017/5000000000 : ℝ) / 31).trans
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem term37 : (975923759/10000000000 : ℝ) ≤ Real.log (37 : ℝ) / 37 := by
  have h : (36109179113/10000000000 : ℝ) ≤ Real.log (37 : ℝ) := by
    apply logLower 37 5 (5/69 : ℝ) (36109179113/10000000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (975923759/10000000000 : ℝ) ≤ (36109179113/10000000000 : ℝ) / 37).trans
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem term41 : (226437321/2500000000 : ℝ) ≤ Real.log (41 : ℝ) / 41 := by
  have h : (18567860327/5000000000 : ℝ) ≤ Real.log (41 : ℝ) := by
    apply logLower 41 5 (9/73 : ℝ) (18567860327/5000000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (226437321/2500000000 : ℝ) ≤ (18567860327/5000000000 : ℝ) / 41).trans
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem term43 : (874697701/10000000000 : ℝ) ≤ Real.log (43 : ℝ) / 43 := by
  have h : (37612001143/10000000000 : ℝ) ≤ Real.log (43 : ℝ) := by
    apply logLower 43 5 (11/75 : ℝ) (37612001143/10000000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (874697701/10000000000 : ℝ) ≤ (37612001143/10000000000 : ℝ) / 43).trans
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem term47 : (40959017/500000000 : ℝ) ≤ Real.log (47 : ℝ) / 47 := by
  have h : (9625369001/2500000000 : ℝ) ≤ Real.log (47 : ℝ) := by
    apply logLower 47 5 (15/79 : ℝ) (9625369001/2500000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (40959017/500000000 : ℝ) ≤ (9625369001/2500000000 : ℝ) / 47).trans
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem term53 : (749111681/10000000000 : ℝ) ≤ Real.log (53 : ℝ) / 53 := by
  have h : (19851459561/5000000000 : ℝ) ≤ Real.log (53 : ℝ) := by
    apply logLower 53 5 (21/85 : ℝ) (19851459561/5000000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (749111681/10000000000 : ℝ) ≤ (19851459561/5000000000 : ℝ) / 53).trans
    (div_le_div_of_nonneg_right h (by norm_num))

private theorem term59 : (691108041/10000000000 : ℝ) ≤ Real.log (59 : ℝ) / 59 := by
  have h : (20387687213/5000000000 : ℝ) ≤ Real.log (59 : ℝ) := by
    apply logLower 59 5 (27/91 : ℝ) (20387687213/5000000000 : ℝ)
    all_goals norm_num [expansion, Finset.sum_range_succ]
  exact (by norm_num : (691108041/10000000000 : ℝ) ≤ (20387687213/5000000000 : ℝ) / 59).trans
    (div_le_div_of_nonneg_right h (by norm_num))

theorem target_bound : target_pred (29143671351/10000000000 : ℝ) := by
  unfold target_pred
  have checkedPrimes : (Finset.Icc (1 : ℕ) 60).filter Nat.Prime =
      {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59} := by decide +kernel
  rw [checkedPrimes]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  linarith only [term2, term3, term5, term7, term11, term13, term17, term19, term23, term29, term31, term37, term41, term43, term47, term53, term59]

end SharpBounds

#print axioms SharpBounds.target_bound
