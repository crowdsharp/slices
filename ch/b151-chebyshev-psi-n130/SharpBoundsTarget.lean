import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Chebyshev Second Function ψ(130) Lower Bound (N = 130). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ n ∈ Finset.Icc 1 130, ArithmeticFunction.vonMangoldt n

end SharpBounds

namespace SharpBounds

private theorem lcmStep (n : ℕ) :
    Nat.lcmUpto (n+1) = Nat.lcm (n+1) (Nat.lcmUpto n) := by
  have he : insert (n+1) (Finset.Icc 1 n) = Finset.Icc 1 (n+1) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  unfold Nat.lcmUpto
  rw [← he, Finset.lcm_insert] <;> rfl

private theorem lcm0 : Nat.lcmUpto 0 = 1 := by simp [Nat.lcmUpto]

private theorem psiAsLog (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) =
      Real.log (Nat.lcmUpto N) := by
  have hi : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hl := Chebyshev.psi_eq_log_lcmUpto N
  simpa only [Chebyshev.psi, Nat.floor_natCast, hi] using hl
private noncomputable def expansion (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 10, t ^ (2*i+1) / (2*(i:ℝ)+1)

private theorem logLower (m j : ℕ) (t L : ℝ) (h0 : 0 ≤ t) (h1 : t < 1)
    (hfac : (2:ℝ)^j * ((1+t)/(1-t)) ≤ (m:ℝ))
    (hnum : L ≤ j * (0.6931471803:ℝ) + 2*expansion t) :
    L ≤ Real.log (m:ℝ) := by
  have hL := Real.sum_range_le_log_div h0 h1 10
  have jL := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j)
  have ht : 0 < (1+t)/(1-t) := div_pos (by linarith) (by linarith)
  have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^j * ((1+t)/(1-t))) hfac
  rw [Real.log_mul (by positivity) ht.ne', Real.log_pow] at hlog
  unfold expansion at hnum
  linarith only [hL,jL,hnum,hlog]


private theorem lcm10 : Nat.lcmUpto 10 = 2520 := by
  rw [lcmStep (9 : ℕ), lcmStep (8 : ℕ), lcmStep (7 : ℕ), lcmStep (6 : ℕ), lcmStep (5 : ℕ), lcmStep (4 : ℕ), lcmStep (3 : ℕ), lcmStep (2 : ℕ), lcmStep (1 : ℕ), lcmStep (0 : ℕ), lcm0] <;> decide +kernel

private theorem lcm20 : Nat.lcmUpto 20 = 232792560 := by
  rw [lcmStep (19 : ℕ), lcmStep (18 : ℕ), lcmStep (17 : ℕ), lcmStep (16 : ℕ), lcmStep (15 : ℕ), lcmStep (14 : ℕ), lcmStep (13 : ℕ), lcmStep (12 : ℕ), lcmStep (11 : ℕ), lcmStep (10 : ℕ), lcm10] <;> decide +kernel

private theorem lcm30 : Nat.lcmUpto 30 = 2329089562800 := by
  rw [lcmStep (29 : ℕ), lcmStep (28 : ℕ), lcmStep (27 : ℕ), lcmStep (26 : ℕ), lcmStep (25 : ℕ), lcmStep (24 : ℕ), lcmStep (23 : ℕ), lcmStep (22 : ℕ), lcmStep (21 : ℕ), lcmStep (20 : ℕ), lcm20] <;> decide +kernel

private theorem lcm40 : Nat.lcmUpto 40 = 5342931457063200 := by
  rw [lcmStep (39 : ℕ), lcmStep (38 : ℕ), lcmStep (37 : ℕ), lcmStep (36 : ℕ), lcmStep (35 : ℕ), lcmStep (34 : ℕ), lcmStep (33 : ℕ), lcmStep (32 : ℕ), lcmStep (31 : ℕ), lcmStep (30 : ℕ), lcm30] <;> decide +kernel

private theorem lcm50 : Nat.lcmUpto 50 = 3099044504245996706400 := by
  rw [lcmStep (49 : ℕ), lcmStep (48 : ℕ), lcmStep (47 : ℕ), lcmStep (46 : ℕ), lcmStep (45 : ℕ), lcmStep (44 : ℕ), lcmStep (43 : ℕ), lcmStep (42 : ℕ), lcmStep (41 : ℕ), lcmStep (40 : ℕ), lcm40] <;> decide +kernel

private theorem lcm60 : Nat.lcmUpto 60 = 9690712164777231700912800 := by
  rw [lcmStep (59 : ℕ), lcmStep (58 : ℕ), lcmStep (57 : ℕ), lcmStep (56 : ℕ), lcmStep (55 : ℕ), lcmStep (54 : ℕ), lcmStep (53 : ℕ), lcmStep (52 : ℕ), lcmStep (51 : ℕ), lcmStep (50 : ℕ), lcm50] <;> decide +kernel

private theorem lcm70 : Nat.lcmUpto 70 = 79211881234889091923261227200 := by
  rw [lcmStep (69 : ℕ), lcmStep (68 : ℕ), lcmStep (67 : ℕ), lcmStep (66 : ℕ), lcmStep (65 : ℕ), lcmStep (64 : ℕ), lcmStep (63 : ℕ), lcmStep (62 : ℕ), lcmStep (61 : ℕ), lcmStep (60 : ℕ), lcm60] <;> decide +kernel

private theorem lcm80 : Nat.lcmUpto 80 = 32433859254793982911622772305630400 := by
  rw [lcmStep (79 : ℕ), lcmStep (78 : ℕ), lcmStep (77 : ℕ), lcmStep (76 : ℕ), lcmStep (75 : ℕ), lcmStep (74 : ℕ), lcmStep (73 : ℕ), lcmStep (72 : ℕ), lcmStep (71 : ℕ), lcmStep (70 : ℕ), lcm70] <;> decide +kernel

private theorem lcm90 : Nat.lcmUpto 90 = 718766754945489455304472257065075294400 := by
  rw [lcmStep (89 : ℕ), lcmStep (88 : ℕ), lcmStep (87 : ℕ), lcmStep (86 : ℕ), lcmStep (85 : ℕ), lcmStep (84 : ℕ), lcmStep (83 : ℕ), lcmStep (82 : ℕ), lcmStep (81 : ℕ), lcmStep (80 : ℕ), lcm80] <;> decide +kernel

private theorem lcm100 : Nat.lcmUpto 100 = 69720375229712477164533808935312303556800 := by
  rw [lcmStep (99 : ℕ), lcmStep (98 : ℕ), lcmStep (97 : ℕ), lcmStep (96 : ℕ), lcmStep (95 : ℕ), lcmStep (94 : ℕ), lcmStep (93 : ℕ), lcmStep (92 : ℕ), lcmStep (91 : ℕ), lcmStep (90 : ℕ), lcm90] <;> decide +kernel

private theorem lcm110 : Nat.lcmUpto 110 = 8459186303771933270031071135011330564571916235200 := by
  rw [lcmStep (109 : ℕ), lcmStep (108 : ℕ), lcmStep (107 : ℕ), lcmStep (106 : ℕ), lcmStep (105 : ℕ), lcmStep (104 : ℕ), lcmStep (103 : ℕ), lcmStep (102 : ℕ), lcmStep (101 : ℕ), lcmStep (100 : ℕ), lcm100] <;> decide +kernel

private theorem lcm120 : Nat.lcmUpto 120 = 955888052326228459513511038256280353796626534577600 := by
  rw [lcmStep (119 : ℕ), lcmStep (118 : ℕ), lcmStep (117 : ℕ), lcmStep (116 : ℕ), lcmStep (115 : ℕ), lcmStep (114 : ℕ), lcmStep (113 : ℕ), lcmStep (112 : ℕ), lcmStep (111 : ℕ), lcmStep (110 : ℕ), lcm110] <;> decide +kernel

private theorem lcm130 : Nat.lcmUpto 130 = 13353756090997411579403749204440236542538872688049072000 := by
  rw [lcmStep (129 : ℕ), lcmStep (128 : ℕ), lcmStep (127 : ℕ), lcmStep (126 : ℕ), lcmStep (125 : ℕ), lcmStep (124 : ℕ), lcmStep (123 : ℕ), lcmStep (122 : ℕ), lcmStep (121 : ℕ), lcmStep (120 : ℕ), lcm120] <;> decide +kernel

private theorem checkedLower :
    (12693139267/100000000 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 130, ArithmeticFunction.vonMangoldt n := by
  rw [psiAsLog, lcm130]
  apply logLower 13353756090997411579403749204440236542538872688049072000 183 (21351676879/500000000000 : ℝ) (12693139267/100000000 : ℝ)
  all_goals norm_num [expansion,Finset.sum_range_succ]

theorem target_bound : target_pred (12693139267/100000000 : ℝ) := checkedLower

end SharpBounds

#print axioms SharpBounds.target_bound
