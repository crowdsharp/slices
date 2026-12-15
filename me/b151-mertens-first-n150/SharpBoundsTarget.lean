import Mathlib.Analysis.Complex.ExponentialBounds

namespace SharpBounds

/-- Mertens First Sum ∑_{p≤150} (ln p)/p (N = 150). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 150), Real.log (p : ℝ) / (p : ℝ)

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


private theorem logDivLower (m j : ℕ) (t L R : ℝ)
    (h0 : 0 ≤ t) (h1 : t < 1)
    (hfac : (2 : ℝ)^j * ((1+t)/(1-t)) ≤ m)
    (hnum : L ≤ j * (0.6931471803 : ℝ) + 2 * expansion t)
    (hR : R ≤ L / m) : R ≤ Real.log (m : ℝ) / m :=
  hR.trans (div_le_div_of_nonneg_right (logLower m j t L h0 h1 hfac hnum) (Nat.cast_nonneg _))

private theorem term2 : (3465735901/10000000000 : ℝ) ≤ Real.log (2 : ℝ) / 2 := by
  apply logDivLower 2 1 (0/1 : ℝ) (6931471803/10000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term3 : (3662040961/10000000000 : ℝ) ≤ Real.log (3 : ℝ) / 3 := by
  apply logDivLower 3 1 (1/5 : ℝ) (2746530721/2500000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term5 : (3218875823/10000000000 : ℝ) ≤ Real.log (5 : ℝ) / 5 := by
  apply logDivLower 5 2 (1/9 : ℝ) (16094379119/10000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term7 : (69496791/250000000 : ℝ) ≤ Real.log (7 : ℝ) / 7 := by
  apply logDivLower 7 2 (3/11 : ℝ) (3891820297/2000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term11 : (272488099/1250000000 : ℝ) ≤ Real.log (11 : ℝ) / 11 := by
  apply logDivLower 11 3 (3/19 : ℝ) (299736909/125000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term13 : (986518983/5000000000 : ℝ) ≤ Real.log (13 : ℝ) / 13 := by
  apply logDivLower 13 3 (5/21 : ℝ) (12824746783/5000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term17 : (416649021/2500000000 : ℝ) ≤ Real.log (17 : ℝ) / 17 := by
  apply logDivLower 17 4 (1/33 : ℝ) (2833213343/1000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term19 : (61988189/400000000 : ℝ) ≤ Real.log (19 : ℝ) / 19 := by
  apply logDivLower 19 4 (3/35 : ℝ) (29444389781/10000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term23 : (681629177/5000000000 : ℝ) ≤ Real.log (23 : ℝ) / 23 := by
  apply logDivLower 23 4 (7/39 : ℝ) (7838735537/2500000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term29 : (290284123/2500000000 : ℝ) ≤ Real.log (29 : ℝ) / 29 := by
  apply logDivLower 29 4 (13/45 : ℝ) (33672958289/10000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term31 : (1107737807/10000000000 : ℝ) ≤ Real.log (31 : ℝ) / 31 := by
  apply logDivLower 31 4 (15/47 : ℝ) (17169936017/5000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term37 : (975923759/10000000000 : ℝ) ≤ Real.log (37 : ℝ) / 37 := by
  apply logDivLower 37 5 (5/69 : ℝ) (36109179113/10000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term41 : (226437321/2500000000 : ℝ) ≤ Real.log (41 : ℝ) / 41 := by
  apply logDivLower 41 5 (9/73 : ℝ) (18567860327/5000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term43 : (874697701/10000000000 : ℝ) ≤ Real.log (43 : ℝ) / 43 := by
  apply logDivLower 43 5 (11/75 : ℝ) (37612001143/10000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term47 : (40959017/500000000 : ℝ) ≤ Real.log (47 : ℝ) / 47 := by
  apply logDivLower 47 5 (15/79 : ℝ) (9625369001/2500000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term53 : (749111681/10000000000 : ℝ) ≤ Real.log (53 : ℝ) / 53 := by
  apply logDivLower 53 5 (21/85 : ℝ) (19851459561/5000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term59 : (691108041/10000000000 : ℝ) ≤ Real.log (59 : ℝ) / 59 := by
  apply logDivLower 59 5 (27/91 : ℝ) (20387687213/5000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term61 : (168478437/2500000000 : ℝ) ≤ Real.log (61 : ℝ) / 61 := by
  apply logDivLower 61 5 (29/93 : ℝ) (10277184657/2500000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term67 : (313783031/5000000000 : ℝ) ≤ Real.log (67 : ℝ) / 67 := by
  apply logDivLower 67 6 (3/131 : ℝ) (21023463089/5000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term71 : (600377447/10000000000 : ℝ) ≤ Real.log (71 : ℝ) / 71 := by
  apply logDivLower 71 6 (7/135 : ℝ) (21313399377/5000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term73 : (587734169/10000000000 : ℝ) ≤ Real.log (73 : ℝ) / 73 := by
  apply logDivLower 73 6 (9/137 : ℝ) (8580918879/2000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term79 : (69136833/1250000000 : ℝ) ≤ Real.log (79 : ℝ) / 79 := by
  apply logDivLower 79 6 (15/143 : ℝ) (43694478509/10000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term83 : (266195217/5000000000 : ℝ) ≤ Real.log (83 : ℝ) / 83 := by
  apply logDivLower 83 6 (19/147 : ℝ) (22094203031/5000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term89 : (126085291/2500000000 : ℝ) ≤ Real.log (89 : ℝ) / 89 := by
  apply logDivLower 89 6 (25/153 : ℝ) (44886363681/10000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term97 : (58952461/1250000000 : ℝ) ≤ Real.log (97 : ℝ) / 97 := by
  apply logDivLower 97 6 (33/161 : ℝ) (45747109769/10000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term101 : (3655541/80000000 : ℝ) ≤ Real.log (101 : ℝ) / 101 := by
  apply logDivLower 101 6 (37/165 : ℝ) (1442225161/312500000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term103 : (56246711/1250000000 : ℝ) ≤ Real.log (103 : ℝ) / 103 := by
  apply logDivLower 103 6 (39/167 : ℝ) (23173644933/5000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term107 : (17468519/400000000 : ℝ) ≤ Real.log (107 : ℝ) / 107 := by
  apply logDivLower 107 6 (43/171 : ℝ) (46728288329/10000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term109 : (53799861/1250000000 : ℝ) ≤ Real.log (109 : ℝ) / 109 := by
  apply logDivLower 109 6 (45/173 : ℝ) (23456739403/5000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term113 : (52294113/1250000000 : ℝ) ≤ Real.log (113 : ℝ) / 113 := by
  apply logDivLower 113 6 (49/177 : ℝ) (47273878171/10000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term127 : (381432053/10000000000 : ℝ) ≤ Real.log (127 : ℝ) / 127 := by
  apply logDivLower 127 6 (63/191 : ℝ) (94613029/19531250 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term131 : (372152467/10000000000 : ℝ) ≤ Real.log (131 : ℝ) / 131 := by
  apply logDivLower 131 7 (3/259 : ℝ) (48751973213/10000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term137 : (71824539/2000000000 : ℝ) ≤ Real.log (137 : ℝ) / 137 := by
  apply logDivLower 137 7 (9/265 : ℝ) (1229995231/250000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term139 : (88749531/2500000000 : ℝ) ≤ Real.log (139 : ℝ) / 139 := by
  apply logDivLower 139 7 (11/267 : ℝ) (49344739313/10000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

private theorem term149 : (167917661/5000000000 : ℝ) ≤ Real.log (149 : ℝ) / 149 := by
  apply logDivLower 149 7 (21/277 : ℝ) (50039463041/10000000000 : ℝ)
  all_goals norm_num [expansion, Finset.sum_range_succ]

theorem target_bound : target_pred (9422657617/2500000000 : ℝ) := by
  unfold target_pred
  have checkedPrimes : (Finset.Icc (1 : ℕ) 150).filter Nat.Prime =
      {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149} := by decide +kernel
  rw [checkedPrimes]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  linarith only [term2, term3, term5, term7, term11, term13, term17, term19, term23, term29, term31, term37, term41, term43, term47, term53, term59, term61, term67, term71, term73, term79, term83, term89, term97, term101, term103, term107, term109, term113, term127, term131, term137, term139, term149]

end SharpBounds

#print axioms SharpBounds.target_bound
