/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under in/b39-ingham-five-eighths-gap-coeff-le-2000/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.GCongr.Core

namespace SharpBounds

/-- Ingham 5/8-Power Prime-Gap Ratio max_{2≤p<q≤2000} (q − p) / p^{5/8} ≤ C (`max_{2 <= p < q <= 2000 consec primes} (q - p) / p^(5/8) <= C  (4 / 7^(5/8) = 1.185424... at 7 -> 11)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p q : ℕ, 2 ≤ p ∧ p < q ∧ q ≤ 2000 ∧ Nat.Prime p ∧ Nat.Prime q ∧ (∀ m : ℕ, p < m ∧ m < q → ¬ Nat.Prime m) → ∀ r : ℝ, 0 < r ∧ r ^ 8 = (p : ℝ) ^ 5 → ((q : ℝ) - (p : ℝ)) ≤ C * r

end SharpBounds

namespace SharpBounds

private def certificate (p : ℕ) : Prop :=
  ∃ a b : ℕ, a ≤ p ∧ p < b ∧ Nat.Prime b ∧ (100 * (b - a)) ^ 8 ≤ 119 ^ 8 * a ^ 5
private theorem table0 (p : ℕ) (hl : 2 ≤ p) (hu : p < 59) : certificate p := by
  by_cases h0 : p < 3
  · exact ⟨2, 3, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h1 : p < 5
  · exact ⟨3, 5, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h2 : p < 7
  · exact ⟨5, 7, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h3 : p < 11
  · exact ⟨7, 11, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h4 : p < 13
  · exact ⟨11, 13, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h5 : p < 17
  · exact ⟨13, 17, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h6 : p < 19
  · exact ⟨17, 19, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h7 : p < 23
  · exact ⟨19, 23, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h8 : p < 29
  · exact ⟨23, 29, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h9 : p < 31
  · exact ⟨29, 31, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h10 : p < 37
  · exact ⟨31, 37, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h11 : p < 41
  · exact ⟨37, 41, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h12 : p < 43
  · exact ⟨41, 43, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h13 : p < 47
  · exact ⟨43, 47, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h14 : p < 53
  · exact ⟨47, 53, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨53, 59, by omega, by omega, by norm_num, by norm_num⟩
private theorem table1 (p : ℕ) (hl : 59 ≤ p) (hu : p < 137) : certificate p := by
  by_cases h16 : p < 61
  · exact ⟨59, 61, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h17 : p < 67
  · exact ⟨61, 67, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h18 : p < 71
  · exact ⟨67, 71, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h19 : p < 73
  · exact ⟨71, 73, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h20 : p < 79
  · exact ⟨73, 79, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h21 : p < 83
  · exact ⟨79, 83, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h22 : p < 89
  · exact ⟨83, 89, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h23 : p < 97
  · exact ⟨89, 97, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h24 : p < 101
  · exact ⟨97, 101, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h25 : p < 103
  · exact ⟨101, 103, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h26 : p < 107
  · exact ⟨103, 107, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h27 : p < 109
  · exact ⟨107, 109, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h28 : p < 113
  · exact ⟨109, 113, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h29 : p < 127
  · exact ⟨113, 127, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h30 : p < 131
  · exact ⟨127, 131, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨131, 137, by omega, by omega, by norm_num, by norm_num⟩
private theorem table2 (p : ℕ) (hl : 137 ≤ p) (hu : p < 227) : certificate p := by
  by_cases h32 : p < 139
  · exact ⟨137, 139, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h33 : p < 149
  · exact ⟨139, 149, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h34 : p < 151
  · exact ⟨149, 151, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h35 : p < 157
  · exact ⟨151, 157, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h36 : p < 163
  · exact ⟨157, 163, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h37 : p < 167
  · exact ⟨163, 167, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h38 : p < 173
  · exact ⟨167, 173, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h39 : p < 179
  · exact ⟨173, 179, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h40 : p < 181
  · exact ⟨179, 181, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h41 : p < 191
  · exact ⟨181, 191, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h42 : p < 193
  · exact ⟨191, 193, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h43 : p < 197
  · exact ⟨193, 197, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h44 : p < 199
  · exact ⟨197, 199, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h45 : p < 211
  · exact ⟨199, 211, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h46 : p < 223
  · exact ⟨211, 223, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨223, 227, by omega, by omega, by norm_num, by norm_num⟩
private theorem table3 (p : ℕ) (hl : 227 ≤ p) (hu : p < 313) : certificate p := by
  by_cases h48 : p < 229
  · exact ⟨227, 229, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h49 : p < 233
  · exact ⟨229, 233, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h50 : p < 239
  · exact ⟨233, 239, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h51 : p < 241
  · exact ⟨239, 241, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h52 : p < 251
  · exact ⟨241, 251, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h53 : p < 257
  · exact ⟨251, 257, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h54 : p < 263
  · exact ⟨257, 263, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h55 : p < 269
  · exact ⟨263, 269, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h56 : p < 271
  · exact ⟨269, 271, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h57 : p < 277
  · exact ⟨271, 277, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h58 : p < 281
  · exact ⟨277, 281, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h59 : p < 283
  · exact ⟨281, 283, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h60 : p < 293
  · exact ⟨283, 293, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h61 : p < 307
  · exact ⟨293, 307, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h62 : p < 311
  · exact ⟨307, 311, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨311, 313, by omega, by omega, by norm_num, by norm_num⟩
private theorem table4 (p : ℕ) (hl : 313 ≤ p) (hu : p < 419) : certificate p := by
  by_cases h64 : p < 317
  · exact ⟨313, 317, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h65 : p < 331
  · exact ⟨317, 331, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h66 : p < 337
  · exact ⟨331, 337, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h67 : p < 347
  · exact ⟨337, 347, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h68 : p < 349
  · exact ⟨347, 349, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h69 : p < 353
  · exact ⟨349, 353, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h70 : p < 359
  · exact ⟨353, 359, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h71 : p < 367
  · exact ⟨359, 367, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h72 : p < 373
  · exact ⟨367, 373, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h73 : p < 379
  · exact ⟨373, 379, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h74 : p < 383
  · exact ⟨379, 383, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h75 : p < 389
  · exact ⟨383, 389, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h76 : p < 397
  · exact ⟨389, 397, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h77 : p < 401
  · exact ⟨397, 401, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h78 : p < 409
  · exact ⟨401, 409, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨409, 419, by omega, by omega, by norm_num, by norm_num⟩
private theorem table5 (p : ℕ) (hl : 419 ≤ p) (hu : p < 509) : certificate p := by
  by_cases h80 : p < 421
  · exact ⟨419, 421, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h81 : p < 431
  · exact ⟨421, 431, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h82 : p < 433
  · exact ⟨431, 433, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h83 : p < 439
  · exact ⟨433, 439, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h84 : p < 443
  · exact ⟨439, 443, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h85 : p < 449
  · exact ⟨443, 449, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h86 : p < 457
  · exact ⟨449, 457, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h87 : p < 461
  · exact ⟨457, 461, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h88 : p < 463
  · exact ⟨461, 463, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h89 : p < 467
  · exact ⟨463, 467, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h90 : p < 479
  · exact ⟨467, 479, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h91 : p < 487
  · exact ⟨479, 487, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h92 : p < 491
  · exact ⟨487, 491, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h93 : p < 499
  · exact ⟨491, 499, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h94 : p < 503
  · exact ⟨499, 503, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨503, 509, by omega, by omega, by norm_num, by norm_num⟩
private theorem table6 (p : ℕ) (hl : 509 ≤ p) (hu : p < 617) : certificate p := by
  by_cases h96 : p < 521
  · exact ⟨509, 521, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h97 : p < 523
  · exact ⟨521, 523, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h98 : p < 541
  · exact ⟨523, 541, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h99 : p < 547
  · exact ⟨541, 547, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h100 : p < 557
  · exact ⟨547, 557, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h101 : p < 563
  · exact ⟨557, 563, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h102 : p < 569
  · exact ⟨563, 569, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h103 : p < 571
  · exact ⟨569, 571, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h104 : p < 577
  · exact ⟨571, 577, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h105 : p < 587
  · exact ⟨577, 587, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h106 : p < 593
  · exact ⟨587, 593, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h107 : p < 599
  · exact ⟨593, 599, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h108 : p < 601
  · exact ⟨599, 601, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h109 : p < 607
  · exact ⟨601, 607, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h110 : p < 613
  · exact ⟨607, 613, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨613, 617, by omega, by omega, by norm_num, by norm_num⟩
private theorem table7 (p : ℕ) (hl : 617 ≤ p) (hu : p < 727) : certificate p := by
  by_cases h112 : p < 619
  · exact ⟨617, 619, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h113 : p < 631
  · exact ⟨619, 631, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h114 : p < 641
  · exact ⟨631, 641, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h115 : p < 643
  · exact ⟨641, 643, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h116 : p < 647
  · exact ⟨643, 647, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h117 : p < 653
  · exact ⟨647, 653, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h118 : p < 659
  · exact ⟨653, 659, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h119 : p < 661
  · exact ⟨659, 661, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h120 : p < 673
  · exact ⟨661, 673, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h121 : p < 677
  · exact ⟨673, 677, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h122 : p < 683
  · exact ⟨677, 683, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h123 : p < 691
  · exact ⟨683, 691, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h124 : p < 701
  · exact ⟨691, 701, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h125 : p < 709
  · exact ⟨701, 709, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h126 : p < 719
  · exact ⟨709, 719, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨719, 727, by omega, by omega, by norm_num, by norm_num⟩
private theorem table8 (p : ℕ) (hl : 727 ≤ p) (hu : p < 829) : certificate p := by
  by_cases h128 : p < 733
  · exact ⟨727, 733, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h129 : p < 739
  · exact ⟨733, 739, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h130 : p < 743
  · exact ⟨739, 743, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h131 : p < 751
  · exact ⟨743, 751, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h132 : p < 757
  · exact ⟨751, 757, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h133 : p < 761
  · exact ⟨757, 761, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h134 : p < 769
  · exact ⟨761, 769, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h135 : p < 773
  · exact ⟨769, 773, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h136 : p < 787
  · exact ⟨773, 787, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h137 : p < 797
  · exact ⟨787, 797, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h138 : p < 809
  · exact ⟨797, 809, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h139 : p < 811
  · exact ⟨809, 811, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h140 : p < 821
  · exact ⟨811, 821, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h141 : p < 823
  · exact ⟨821, 823, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h142 : p < 827
  · exact ⟨823, 827, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨827, 829, by omega, by omega, by norm_num, by norm_num⟩
private theorem table9 (p : ℕ) (hl : 829 ≤ p) (hu : p < 947) : certificate p := by
  by_cases h144 : p < 839
  · exact ⟨829, 839, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h145 : p < 853
  · exact ⟨839, 853, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h146 : p < 857
  · exact ⟨853, 857, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h147 : p < 859
  · exact ⟨857, 859, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h148 : p < 863
  · exact ⟨859, 863, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h149 : p < 877
  · exact ⟨863, 877, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h150 : p < 881
  · exact ⟨877, 881, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h151 : p < 883
  · exact ⟨881, 883, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h152 : p < 887
  · exact ⟨883, 887, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h153 : p < 907
  · exact ⟨887, 907, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h154 : p < 911
  · exact ⟨907, 911, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h155 : p < 919
  · exact ⟨911, 919, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h156 : p < 929
  · exact ⟨919, 929, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h157 : p < 937
  · exact ⟨929, 937, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h158 : p < 941
  · exact ⟨937, 941, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨941, 947, by omega, by omega, by norm_num, by norm_num⟩
private theorem table10 (p : ℕ) (hl : 947 ≤ p) (hu : p < 1051) : certificate p := by
  by_cases h160 : p < 953
  · exact ⟨947, 953, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h161 : p < 967
  · exact ⟨953, 967, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h162 : p < 971
  · exact ⟨967, 971, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h163 : p < 977
  · exact ⟨971, 977, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h164 : p < 983
  · exact ⟨977, 983, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h165 : p < 991
  · exact ⟨983, 991, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h166 : p < 997
  · exact ⟨991, 997, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h167 : p < 1009
  · exact ⟨997, 1009, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h168 : p < 1013
  · exact ⟨1009, 1013, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h169 : p < 1019
  · exact ⟨1013, 1019, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h170 : p < 1021
  · exact ⟨1019, 1021, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h171 : p < 1031
  · exact ⟨1021, 1031, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h172 : p < 1033
  · exact ⟨1031, 1033, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h173 : p < 1039
  · exact ⟨1033, 1039, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h174 : p < 1049
  · exact ⟨1039, 1049, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨1049, 1051, by omega, by omega, by norm_num, by norm_num⟩
private theorem table11 (p : ℕ) (hl : 1051 ≤ p) (hu : p < 1171) : certificate p := by
  by_cases h176 : p < 1061
  · exact ⟨1051, 1061, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h177 : p < 1063
  · exact ⟨1061, 1063, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h178 : p < 1069
  · exact ⟨1063, 1069, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h179 : p < 1087
  · exact ⟨1069, 1087, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h180 : p < 1091
  · exact ⟨1087, 1091, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h181 : p < 1093
  · exact ⟨1091, 1093, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h182 : p < 1097
  · exact ⟨1093, 1097, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h183 : p < 1103
  · exact ⟨1097, 1103, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h184 : p < 1109
  · exact ⟨1103, 1109, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h185 : p < 1117
  · exact ⟨1109, 1117, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h186 : p < 1123
  · exact ⟨1117, 1123, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h187 : p < 1129
  · exact ⟨1123, 1129, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h188 : p < 1151
  · exact ⟨1129, 1151, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h189 : p < 1153
  · exact ⟨1151, 1153, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h190 : p < 1163
  · exact ⟨1153, 1163, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨1163, 1171, by omega, by omega, by norm_num, by norm_num⟩
private theorem table12 (p : ℕ) (hl : 1171 ≤ p) (hu : p < 1289) : certificate p := by
  by_cases h192 : p < 1181
  · exact ⟨1171, 1181, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h193 : p < 1187
  · exact ⟨1181, 1187, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h194 : p < 1193
  · exact ⟨1187, 1193, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h195 : p < 1201
  · exact ⟨1193, 1201, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h196 : p < 1213
  · exact ⟨1201, 1213, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h197 : p < 1217
  · exact ⟨1213, 1217, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h198 : p < 1223
  · exact ⟨1217, 1223, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h199 : p < 1229
  · exact ⟨1223, 1229, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h200 : p < 1231
  · exact ⟨1229, 1231, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h201 : p < 1237
  · exact ⟨1231, 1237, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h202 : p < 1249
  · exact ⟨1237, 1249, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h203 : p < 1259
  · exact ⟨1249, 1259, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h204 : p < 1277
  · exact ⟨1259, 1277, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h205 : p < 1279
  · exact ⟨1277, 1279, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h206 : p < 1283
  · exact ⟨1279, 1283, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨1283, 1289, by omega, by omega, by norm_num, by norm_num⟩
private theorem table13 (p : ℕ) (hl : 1289 ≤ p) (hu : p < 1427) : certificate p := by
  by_cases h208 : p < 1291
  · exact ⟨1289, 1291, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h209 : p < 1297
  · exact ⟨1291, 1297, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h210 : p < 1301
  · exact ⟨1297, 1301, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h211 : p < 1303
  · exact ⟨1301, 1303, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h212 : p < 1307
  · exact ⟨1303, 1307, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h213 : p < 1319
  · exact ⟨1307, 1319, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h214 : p < 1321
  · exact ⟨1319, 1321, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h215 : p < 1327
  · exact ⟨1321, 1327, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h216 : p < 1361
  · exact ⟨1327, 1361, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h217 : p < 1367
  · exact ⟨1361, 1367, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h218 : p < 1373
  · exact ⟨1367, 1373, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h219 : p < 1381
  · exact ⟨1373, 1381, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h220 : p < 1399
  · exact ⟨1381, 1399, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h221 : p < 1409
  · exact ⟨1399, 1409, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h222 : p < 1423
  · exact ⟨1409, 1423, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨1423, 1427, by omega, by omega, by norm_num, by norm_num⟩
private theorem table14 (p : ℕ) (hl : 1427 ≤ p) (hu : p < 1523) : certificate p := by
  by_cases h224 : p < 1429
  · exact ⟨1427, 1429, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h225 : p < 1433
  · exact ⟨1429, 1433, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h226 : p < 1439
  · exact ⟨1433, 1439, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h227 : p < 1447
  · exact ⟨1439, 1447, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h228 : p < 1451
  · exact ⟨1447, 1451, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h229 : p < 1453
  · exact ⟨1451, 1453, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h230 : p < 1459
  · exact ⟨1453, 1459, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h231 : p < 1471
  · exact ⟨1459, 1471, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h232 : p < 1481
  · exact ⟨1471, 1481, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h233 : p < 1483
  · exact ⟨1481, 1483, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h234 : p < 1487
  · exact ⟨1483, 1487, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h235 : p < 1489
  · exact ⟨1487, 1489, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h236 : p < 1493
  · exact ⟨1489, 1493, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h237 : p < 1499
  · exact ⟨1493, 1499, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h238 : p < 1511
  · exact ⟨1499, 1511, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨1511, 1523, by omega, by omega, by norm_num, by norm_num⟩
private theorem table15 (p : ℕ) (hl : 1523 ≤ p) (hu : p < 1621) : certificate p := by
  by_cases h240 : p < 1531
  · exact ⟨1523, 1531, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h241 : p < 1543
  · exact ⟨1531, 1543, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h242 : p < 1549
  · exact ⟨1543, 1549, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h243 : p < 1553
  · exact ⟨1549, 1553, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h244 : p < 1559
  · exact ⟨1553, 1559, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h245 : p < 1567
  · exact ⟨1559, 1567, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h246 : p < 1571
  · exact ⟨1567, 1571, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h247 : p < 1579
  · exact ⟨1571, 1579, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h248 : p < 1583
  · exact ⟨1579, 1583, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h249 : p < 1597
  · exact ⟨1583, 1597, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h250 : p < 1601
  · exact ⟨1597, 1601, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h251 : p < 1607
  · exact ⟨1601, 1607, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h252 : p < 1609
  · exact ⟨1607, 1609, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h253 : p < 1613
  · exact ⟨1609, 1613, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h254 : p < 1619
  · exact ⟨1613, 1619, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨1619, 1621, by omega, by omega, by norm_num, by norm_num⟩
private theorem table16 (p : ℕ) (hl : 1621 ≤ p) (hu : p < 1753) : certificate p := by
  by_cases h256 : p < 1627
  · exact ⟨1621, 1627, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h257 : p < 1637
  · exact ⟨1627, 1637, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h258 : p < 1657
  · exact ⟨1637, 1657, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h259 : p < 1663
  · exact ⟨1657, 1663, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h260 : p < 1667
  · exact ⟨1663, 1667, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h261 : p < 1669
  · exact ⟨1667, 1669, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h262 : p < 1693
  · exact ⟨1669, 1693, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h263 : p < 1697
  · exact ⟨1693, 1697, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h264 : p < 1699
  · exact ⟨1697, 1699, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h265 : p < 1709
  · exact ⟨1699, 1709, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h266 : p < 1721
  · exact ⟨1709, 1721, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h267 : p < 1723
  · exact ⟨1721, 1723, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h268 : p < 1733
  · exact ⟨1723, 1733, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h269 : p < 1741
  · exact ⟨1733, 1741, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h270 : p < 1747
  · exact ⟨1741, 1747, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨1747, 1753, by omega, by omega, by norm_num, by norm_num⟩
private theorem table17 (p : ℕ) (hl : 1753 ≤ p) (hu : p < 1879) : certificate p := by
  by_cases h272 : p < 1759
  · exact ⟨1753, 1759, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h273 : p < 1777
  · exact ⟨1759, 1777, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h274 : p < 1783
  · exact ⟨1777, 1783, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h275 : p < 1787
  · exact ⟨1783, 1787, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h276 : p < 1789
  · exact ⟨1787, 1789, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h277 : p < 1801
  · exact ⟨1789, 1801, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h278 : p < 1811
  · exact ⟨1801, 1811, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h279 : p < 1823
  · exact ⟨1811, 1823, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h280 : p < 1831
  · exact ⟨1823, 1831, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h281 : p < 1847
  · exact ⟨1831, 1847, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h282 : p < 1861
  · exact ⟨1847, 1861, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h283 : p < 1867
  · exact ⟨1861, 1867, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h284 : p < 1871
  · exact ⟨1867, 1871, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h285 : p < 1873
  · exact ⟨1871, 1873, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h286 : p < 1877
  · exact ⟨1873, 1877, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨1877, 1879, by omega, by omega, by norm_num, by norm_num⟩
private theorem table18 (p : ℕ) (hl : 1879 ≤ p) (hu : p < 1999) : certificate p := by
  by_cases h288 : p < 1889
  · exact ⟨1879, 1889, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h289 : p < 1901
  · exact ⟨1889, 1901, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h290 : p < 1907
  · exact ⟨1901, 1907, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h291 : p < 1913
  · exact ⟨1907, 1913, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h292 : p < 1931
  · exact ⟨1913, 1931, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h293 : p < 1933
  · exact ⟨1931, 1933, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h294 : p < 1949
  · exact ⟨1933, 1949, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h295 : p < 1951
  · exact ⟨1949, 1951, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h296 : p < 1973
  · exact ⟨1951, 1973, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h297 : p < 1979
  · exact ⟨1973, 1979, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h298 : p < 1987
  · exact ⟨1979, 1987, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h299 : p < 1993
  · exact ⟨1987, 1993, by omega, by omega, by norm_num, by norm_num⟩
  by_cases h300 : p < 1997
  · exact ⟨1993, 1997, by omega, by omega, by norm_num, by norm_num⟩
  exact ⟨1997, 1999, by omega, by omega, by norm_num, by norm_num⟩
private theorem certify (p : ℕ) (hl : 2 ≤ p) (hu : p < 1999) : certificate p := by
  by_cases h0 : p < 59
  · exact table0 p (by omega) (by omega)
  by_cases h1 : p < 137
  · exact table1 p (by omega) (by omega)
  by_cases h2 : p < 227
  · exact table2 p (by omega) (by omega)
  by_cases h3 : p < 313
  · exact table3 p (by omega) (by omega)
  by_cases h4 : p < 419
  · exact table4 p (by omega) (by omega)
  by_cases h5 : p < 509
  · exact table5 p (by omega) (by omega)
  by_cases h6 : p < 617
  · exact table6 p (by omega) (by omega)
  by_cases h7 : p < 727
  · exact table7 p (by omega) (by omega)
  by_cases h8 : p < 829
  · exact table8 p (by omega) (by omega)
  by_cases h9 : p < 947
  · exact table9 p (by omega) (by omega)
  by_cases h10 : p < 1051
  · exact table10 p (by omega) (by omega)
  by_cases h11 : p < 1171
  · exact table11 p (by omega) (by omega)
  by_cases h12 : p < 1289
  · exact table12 p (by omega) (by omega)
  by_cases h13 : p < 1427
  · exact table13 p (by omega) (by omega)
  by_cases h14 : p < 1523
  · exact table14 p (by omega) (by omega)
  by_cases h15 : p < 1621
  · exact table15 p (by omega) (by omega)
  by_cases h16 : p < 1753
  · exact table16 p (by omega) (by omega)
  by_cases h17 : p < 1879
  · exact table17 p (by omega) (by omega)
  exact table18 p (by omega) (by omega)
private theorem gap_of_certificate (p q : ℕ) (hpq : p < q)
    (hn : ∀ m : ℕ, p < m ∧ m < q → ¬ Nat.Prime m) (h : certificate p)
    (r : ℝ) (hr : 0 < r) (hpow : r ^ 8 = (p : ℝ) ^ 5) :
    ((q - p : ℕ) : ℝ) ≤ (119 / 100 : ℝ) * r := by
  obtain ⟨a, b, hap, hpb, hb, hgap⟩ := h
  have hqb : q ≤ b := by
    by_contra hq
    exact hn b ⟨hpb, by omega⟩ hb
  have hg : q - p ≤ b - a := by omega
  have hp : (100 * (q - p)) ^ 8 ≤ 119 ^ 8 * p ^ 5 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 100 hg) 8).trans
      (hgap.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hap 5)))
  have hreal : (100 * ((q - p : ℕ) : ℝ)) ^ 8 ≤ (119 : ℝ)^8 * (p : ℝ)^5 := by
    exact_mod_cast hp
  have hh : (100 * ((q - p : ℕ) : ℝ)) ^ 8 ≤ (119 * r)^8 := by
    simpa only [mul_pow, hpow] using hreal
  have hle : 100 * ((q - p : ℕ) : ℝ) ≤ 119 * r :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 8 ≠ 0)).mp hh
  linarith

theorem target_bound : target_pred (119 / 100) := by
  intro p q ⟨hp, hpq, hq, hprimep, hprimeq, hn⟩ r ⟨hr, hpow⟩
  have hlast : q ≤ 1999 := by
    have h' : q ≠ 2000 := by intro he; subst q; norm_num at hprimeq
    omega
  have h := gap_of_certificate p q hpq hn (certify p hp (by omega)) r hr hpow
  rw [Nat.cast_sub (Nat.le_of_lt hpq)] at h
  exact h

end SharpBounds

#print axioms SharpBounds.target_bound
