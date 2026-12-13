import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale N vs. Chebyshev ϑ(N) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  50 ≤ x ∧ 1 ≤ y ∧ ∃ N ∈ ({50, 100, 200} : Finset ℕ), (N : ℝ) ≤ x ∧ y ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 N), Real.log (p : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private def primeFactor (n : ℕ) : ℕ := if n.Prime then n else 1

private def primeProduct (n : ℕ) : ℕ := ∏ p ∈ Finset.Icc 1 n, primeFactor p

private theorem productStep (n : ℕ) :
    primeProduct (n+1) = primeProduct n * primeFactor (n+1) :=
  Finset.prod_Icc_succ_top (by omega) _

private theorem product0 : primeProduct 0 = 1 := by simp [primeProduct]

private theorem thetaAsLog (N : ℕ) :
    (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 N), Real.log (p : ℝ)) =
      Real.log (primeProduct N : ℝ) := by
  have hp : primeProduct N = ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p := by
    simp [primeProduct, Finset.prod_filter, primeFactor]
  rw [hp, Nat.cast_prod]
  symm
  apply Real.log_prod
  intro p hp'
  exact_mod_cast (Finset.mem_filter.mp hp').2.ne_zero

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

private theorem product10 : primeProduct 10 = 210 := by
  rw [productStep (9 : ℕ), productStep (8 : ℕ), productStep (7 : ℕ), productStep (6 : ℕ), productStep (5 : ℕ), productStep (4 : ℕ), productStep (3 : ℕ), productStep (2 : ℕ), productStep (1 : ℕ), productStep (0 : ℕ), product0]
  norm_num [primeFactor]

private theorem product20 : primeProduct 20 = 9699690 := by
  rw [productStep (19 : ℕ), productStep (18 : ℕ), productStep (17 : ℕ), productStep (16 : ℕ), productStep (15 : ℕ), productStep (14 : ℕ), productStep (13 : ℕ), productStep (12 : ℕ), productStep (11 : ℕ), productStep (10 : ℕ), product10]
  norm_num [primeFactor]

private theorem product30 : primeProduct 30 = 6469693230 := by
  rw [productStep (29 : ℕ), productStep (28 : ℕ), productStep (27 : ℕ), productStep (26 : ℕ), productStep (25 : ℕ), productStep (24 : ℕ), productStep (23 : ℕ), productStep (22 : ℕ), productStep (21 : ℕ), productStep (20 : ℕ), product20]
  norm_num [primeFactor]

private theorem product40 : primeProduct 40 = 7420738134810 := by
  rw [productStep (39 : ℕ), productStep (38 : ℕ), productStep (37 : ℕ), productStep (36 : ℕ), productStep (35 : ℕ), productStep (34 : ℕ), productStep (33 : ℕ), productStep (32 : ℕ), productStep (31 : ℕ), productStep (30 : ℕ), product30]
  norm_num [primeFactor]

private theorem product50 : primeProduct 50 = 614889782588491410 := by
  rw [productStep (49 : ℕ), productStep (48 : ℕ), productStep (47 : ℕ), productStep (46 : ℕ), productStep (45 : ℕ), productStep (44 : ℕ), productStep (43 : ℕ), productStep (42 : ℕ), productStep (41 : ℕ), productStep (40 : ℕ), product40]
  norm_num [primeFactor]

private theorem product60 : primeProduct 60 = 1922760350154212639070 := by
  rw [productStep (59 : ℕ), productStep (58 : ℕ), productStep (57 : ℕ), productStep (56 : ℕ), productStep (55 : ℕ), productStep (54 : ℕ), productStep (53 : ℕ), productStep (52 : ℕ), productStep (51 : ℕ), productStep (50 : ℕ), product50]
  norm_num [primeFactor]

private theorem product70 : primeProduct 70 = 7858321551080267055879090 := by
  rw [productStep (69 : ℕ), productStep (68 : ℕ), productStep (67 : ℕ), productStep (66 : ℕ), productStep (65 : ℕ), productStep (64 : ℕ), productStep (63 : ℕ), productStep (62 : ℕ), productStep (61 : ℕ), productStep (60 : ℕ), product60]
  norm_num [primeFactor]

private theorem product80 : primeProduct 80 = 3217644767340672907899084554130 := by
  rw [productStep (79 : ℕ), productStep (78 : ℕ), productStep (77 : ℕ), productStep (76 : ℕ), productStep (75 : ℕ), productStep (74 : ℕ), productStep (73 : ℕ), productStep (72 : ℕ), productStep (71 : ℕ), productStep (70 : ℕ), product70]
  norm_num [primeFactor]

private theorem product90 : primeProduct 90 = 23768741896345550770650537601358310 := by
  rw [productStep (89 : ℕ), productStep (88 : ℕ), productStep (87 : ℕ), productStep (86 : ℕ), productStep (85 : ℕ), productStep (84 : ℕ), productStep (83 : ℕ), productStep (82 : ℕ), productStep (81 : ℕ), productStep (80 : ℕ), product80]
  norm_num [primeFactor]

private theorem product100 : primeProduct 100 = 2305567963945518424753102147331756070 := by
  rw [productStep (99 : ℕ), productStep (98 : ℕ), productStep (97 : ℕ), productStep (96 : ℕ), productStep (95 : ℕ), productStep (94 : ℕ), productStep (93 : ℕ), productStep (92 : ℕ), productStep (91 : ℕ), productStep (90 : ℕ), product90]
  norm_num [primeFactor]

private theorem product110 : primeProduct 110 = 279734996817854936178276161872067809674997230 := by
  rw [productStep (109 : ℕ), productStep (108 : ℕ), productStep (107 : ℕ), productStep (106 : ℕ), productStep (105 : ℕ), productStep (104 : ℕ), productStep (103 : ℕ), productStep (102 : ℕ), productStep (101 : ℕ), productStep (100 : ℕ), product100]
  norm_num [primeFactor]

private theorem product120 : primeProduct 120 = 31610054640417607788145206291543662493274686990 := by
  rw [productStep (119 : ℕ), productStep (118 : ℕ), productStep (117 : ℕ), productStep (116 : ℕ), productStep (115 : ℕ), productStep (114 : ℕ), productStep (113 : ℕ), productStep (112 : ℕ), productStep (111 : ℕ), productStep (110 : ℕ), product110]
  norm_num [primeFactor]

private theorem product130 : primeProduct 130 = 4014476939333036189094441199026045136645885247730 := by
  rw [productStep (129 : ℕ), productStep (128 : ℕ), productStep (127 : ℕ), productStep (126 : ℕ), productStep (125 : ℕ), productStep (124 : ℕ), productStep (123 : ℕ), productStep (122 : ℕ), productStep (121 : ℕ), productStep (120 : ℕ), product120]
  norm_num [primeFactor]

private theorem product140 : primeProduct 140 = 10014646650599190067509233131649940057366334653200433090 := by
  rw [productStep (139 : ℕ), productStep (138 : ℕ), productStep (137 : ℕ), productStep (136 : ℕ), productStep (135 : ℕ), productStep (134 : ℕ), productStep (133 : ℕ), productStep (132 : ℕ), productStep (131 : ℕ), productStep (130 : ℕ), product130]
  norm_num [primeFactor]

private theorem product150 : primeProduct 150 = 1492182350939279320058875736615841068547583863326864530410 := by
  rw [productStep (149 : ℕ), productStep (148 : ℕ), productStep (147 : ℕ), productStep (146 : ℕ), productStep (145 : ℕ), productStep (144 : ℕ), productStep (143 : ℕ), productStep (142 : ℕ), productStep (141 : ℕ), productStep (140 : ℕ), product140]
  norm_num [primeFactor]

private theorem product160 : primeProduct 160 = 35375166993717494840635767087951744212057570647889977422429870 := by
  rw [productStep (159 : ℕ), productStep (158 : ℕ), productStep (157 : ℕ), productStep (156 : ℕ), productStep (155 : ℕ), productStep (154 : ℕ), productStep (153 : ℕ), productStep (152 : ℕ), productStep (151 : ℕ), productStep (150 : ℕ), product150]
  norm_num [primeFactor]

private theorem product170 : primeProduct 170 = 962947420735983927056946215901134429196419130606213075415963491270 := by
  rw [productStep (169 : ℕ), productStep (168 : ℕ), productStep (167 : ℕ), productStep (166 : ℕ), productStep (165 : ℕ), productStep (164 : ℕ), productStep (163 : ℕ), productStep (162 : ℕ), productStep (161 : ℕ), productStep (160 : ℕ), product160]
  norm_num [primeFactor]

private theorem product180 : primeProduct 180 = 29819592777931214269172453467810429868925511217482600306406141434158090 := by
  rw [productStep (179 : ℕ), productStep (178 : ℕ), productStep (177 : ℕ), productStep (176 : ℕ), productStep (175 : ℕ), productStep (174 : ℕ), productStep (173 : ℕ), productStep (172 : ℕ), productStep (171 : ℕ), productStep (170 : ℕ), product170]
  norm_num [primeFactor]

private theorem product190 : primeProduct 190 = 5397346292805549782720214077673687806275517530364350655459511599582614290 := by
  rw [productStep (189 : ℕ), productStep (188 : ℕ), productStep (187 : ℕ), productStep (186 : ℕ), productStep (185 : ℕ), productStep (184 : ℕ), productStep (183 : ℕ), productStep (182 : ℕ), productStep (181 : ℕ), productStep (180 : ℕ), product180]
  norm_num [primeFactor]

private theorem product200 : primeProduct 200 = 7799922041683461553249199106329813876687996789903550945093032474868511536164700810 := by
  rw [productStep (199 : ℕ), productStep (198 : ℕ), productStep (197 : ℕ), productStep (196 : ℕ), productStep (195 : ℕ), productStep (194 : ℕ), productStep (193 : ℕ), productStep (192 : ℕ), productStep (191 : ℕ), productStep (190 : ℕ), product190]
  norm_num [primeFactor]

private theorem thetaLower :
    (942817531/5000000 : ℝ) ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 200), Real.log (p : ℝ) := by
  rw [thetaAsLog, product200]
  apply logLower 7799922041683461553249199106329813876687996789903550945093032474868511536164700810 272 (858482229/62500000000 : ℝ) (942817531/5000000 : ℝ)
  · norm_num
  · norm_num
  · rw [show (272 : ℕ) = 136 + 136 by decide, pow_add]
    norm_num
  · norm_num [expansion, Finset.sum_range_succ]

theorem target_point : pareto_pred (200 : ℝ) (942817531/5000000 : ℝ) := by
  exact ⟨by norm_num, by norm_num, 200, by simp, le_rfl, thetaLower⟩

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
