import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Maximal Consecutive P₂ Almost-Prime Gap max_{2≤a<b≤1000} (b − a) ≤ C (`max_{2 <= a < b <= 1000 consec P_2 numbers} (b - a) <= C  (sharp max = 6 at 871 -> 877)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℕ, 2 ≤ a ∧ a < b ∧ b ≤ 1000 ∧ (Nat.Prime a ∨ ∃ p ∈ Finset.Icc 2 a, ∃ q ∈ Finset.Icc p a, Nat.Prime p ∧ Nat.Prime q ∧ p * q = a) ∧ (Nat.Prime b ∨ ∃ p ∈ Finset.Icc 2 b, ∃ q ∈ Finset.Icc p b, Nat.Prime p ∧ Nat.Prime q ∧ p * q = b) ∧ (∀ m : ℕ, a < m ∧ m < b → ¬ (Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p * q = m)) → ((b : ℝ) - (a : ℝ)) ≤ C

end SharpBounds

namespace SharpBounds
private def gapP2 (m : ℕ) : Prop :=
  Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p*q=m


set_option maxHeartbeats 800000 in
private theorem gap2 (a : ℕ) (ha : 2 ≤ a) (hb : a ≤ 60) :
    ∃ m : ℕ, a < m ∧ m ≤ a+6 ∧ gapP2 m := by
  by_cases h : a < 7
  · exact ⟨7, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 13
  · exact ⟨13, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 19
  · exact ⟨19, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 25
  · exact ⟨25, h, by omega, Or.inr ⟨5,by norm_num,5,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 31
  · exact ⟨31, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 37
  · exact ⟨37, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 43
  · exact ⟨43, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 49
  · exact ⟨49, h, by omega, Or.inr ⟨7,by norm_num,7,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 55
  · exact ⟨55, h, by omega, Or.inr ⟨5,by norm_num,11,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  exact ⟨61, by omega, by omega, Or.inl (by norm_num)⟩

set_option maxHeartbeats 800000 in
private theorem gap61 (a : ℕ) (ha : 61 ≤ a) (hb : a ≤ 120) :
    ∃ m : ℕ, a < m ∧ m ≤ a+6 ∧ gapP2 m := by
  by_cases h : a < 67
  · exact ⟨67, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 73
  · exact ⟨73, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 79
  · exact ⟨79, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 85
  · exact ⟨85, h, by omega, Or.inr ⟨5,by norm_num,17,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 91
  · exact ⟨91, h, by omega, Or.inr ⟨7,by norm_num,13,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 97
  · exact ⟨97, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 103
  · exact ⟨103, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 109
  · exact ⟨109, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 115
  · exact ⟨115, h, by omega, Or.inr ⟨5,by norm_num,23,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  exact ⟨121, by omega, by omega, Or.inr ⟨11,by norm_num,11,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩

set_option maxHeartbeats 800000 in
private theorem gap121 (a : ℕ) (ha : 121 ≤ a) (hb : a ≤ 178) :
    ∃ m : ℕ, a < m ∧ m ≤ a+6 ∧ gapP2 m := by
  by_cases h : a < 127
  · exact ⟨127, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 133
  · exact ⟨133, h, by omega, Or.inr ⟨7,by norm_num,19,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 139
  · exact ⟨139, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 145
  · exact ⟨145, h, by omega, Or.inr ⟨5,by norm_num,29,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 151
  · exact ⟨151, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 157
  · exact ⟨157, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 163
  · exact ⟨163, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 169
  · exact ⟨169, h, by omega, Or.inr ⟨13,by norm_num,13,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 173
  · exact ⟨173, h, by omega, Or.inl (by norm_num)⟩
  exact ⟨179, by omega, by omega, Or.inl (by norm_num)⟩

set_option maxHeartbeats 800000 in
private theorem gap179 (a : ℕ) (ha : 179 ≤ a) (hb : a ≤ 238) :
    ∃ m : ℕ, a < m ∧ m ≤ a+6 ∧ gapP2 m := by
  by_cases h : a < 185
  · exact ⟨185, h, by omega, Or.inr ⟨5,by norm_num,37,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 191
  · exact ⟨191, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 197
  · exact ⟨197, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 203
  · exact ⟨203, h, by omega, Or.inr ⟨7,by norm_num,29,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 209
  · exact ⟨209, h, by omega, Or.inr ⟨11,by norm_num,19,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 215
  · exact ⟨215, h, by omega, Or.inr ⟨5,by norm_num,43,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 221
  · exact ⟨221, h, by omega, Or.inr ⟨13,by norm_num,17,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 227
  · exact ⟨227, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 233
  · exact ⟨233, h, by omega, Or.inl (by norm_num)⟩
  exact ⟨239, by omega, by omega, Or.inl (by norm_num)⟩

set_option maxHeartbeats 800000 in
private theorem gap239 (a : ℕ) (ha : 239 ≤ a) (hb : a ≤ 294) :
    ∃ m : ℕ, a < m ∧ m ≤ a+6 ∧ gapP2 m := by
  by_cases h : a < 241
  · exact ⟨241, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 247
  · exact ⟨247, h, by omega, Or.inr ⟨13,by norm_num,19,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 253
  · exact ⟨253, h, by omega, Or.inr ⟨11,by norm_num,23,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 259
  · exact ⟨259, h, by omega, Or.inr ⟨7,by norm_num,37,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 265
  · exact ⟨265, h, by omega, Or.inr ⟨5,by norm_num,53,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 271
  · exact ⟨271, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 277
  · exact ⟨277, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 283
  · exact ⟨283, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 289
  · exact ⟨289, h, by omega, Or.inr ⟨17,by norm_num,17,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  exact ⟨295, by omega, by omega, Or.inr ⟨5,by norm_num,59,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩

set_option maxHeartbeats 800000 in
private theorem gap295 (a : ℕ) (ha : 295 ≤ a) (hb : a ≤ 352) :
    ∃ m : ℕ, a < m ∧ m ≤ a+6 ∧ gapP2 m := by
  by_cases h : a < 301
  · exact ⟨301, h, by omega, Or.inr ⟨7,by norm_num,43,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 307
  · exact ⟨307, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 313
  · exact ⟨313, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 319
  · exact ⟨319, h, by omega, Or.inr ⟨11,by norm_num,29,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 323
  · exact ⟨323, h, by omega, Or.inr ⟨17,by norm_num,19,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 329
  · exact ⟨329, h, by omega, Or.inr ⟨7,by norm_num,47,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 335
  · exact ⟨335, h, by omega, Or.inr ⟨5,by norm_num,67,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 341
  · exact ⟨341, h, by omega, Or.inr ⟨11,by norm_num,31,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 347
  · exact ⟨347, h, by omega, Or.inl (by norm_num)⟩
  exact ⟨353, by omega, by omega, Or.inl (by norm_num)⟩

set_option maxHeartbeats 800000 in
private theorem gap353 (a : ℕ) (ha : 353 ≤ a) (hb : a ≤ 412) :
    ∃ m : ℕ, a < m ∧ m ≤ a+6 ∧ gapP2 m := by
  by_cases h : a < 359
  · exact ⟨359, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 365
  · exact ⟨365, h, by omega, Or.inr ⟨5,by norm_num,73,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 371
  · exact ⟨371, h, by omega, Or.inr ⟨7,by norm_num,53,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 377
  · exact ⟨377, h, by omega, Or.inr ⟨13,by norm_num,29,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 383
  · exact ⟨383, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 389
  · exact ⟨389, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 395
  · exact ⟨395, h, by omega, Or.inr ⟨5,by norm_num,79,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 401
  · exact ⟨401, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 407
  · exact ⟨407, h, by omega, Or.inr ⟨11,by norm_num,37,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  exact ⟨413, by omega, by omega, Or.inr ⟨7,by norm_num,59,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩

set_option maxHeartbeats 800000 in
private theorem gap413 (a : ℕ) (ha : 413 ≤ a) (hb : a ≤ 468) :
    ∃ m : ℕ, a < m ∧ m ≤ a+6 ∧ gapP2 m := by
  by_cases h : a < 419
  · exact ⟨419, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 422
  · exact ⟨422, h, by omega, Or.inr ⟨2,by norm_num,211,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 427
  · exact ⟨427, h, by omega, Or.inr ⟨7,by norm_num,61,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 433
  · exact ⟨433, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 439
  · exact ⟨439, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 445
  · exact ⟨445, h, by omega, Or.inr ⟨5,by norm_num,89,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 451
  · exact ⟨451, h, by omega, Or.inr ⟨11,by norm_num,41,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 457
  · exact ⟨457, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 463
  · exact ⟨463, h, by omega, Or.inl (by norm_num)⟩
  exact ⟨469, by omega, by omega, Or.inr ⟨7,by norm_num,67,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩

set_option maxHeartbeats 800000 in
private theorem gap469 (a : ℕ) (ha : 469 ≤ a) (hb : a ≤ 526) :
    ∃ m : ℕ, a < m ∧ m ≤ a+6 ∧ gapP2 m := by
  by_cases h : a < 473
  · exact ⟨473, h, by omega, Or.inr ⟨11,by norm_num,43,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 479
  · exact ⟨479, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 485
  · exact ⟨485, h, by omega, Or.inr ⟨5,by norm_num,97,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 491
  · exact ⟨491, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 497
  · exact ⟨497, h, by omega, Or.inr ⟨7,by norm_num,71,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 503
  · exact ⟨503, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 509
  · exact ⟨509, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 515
  · exact ⟨515, h, by omega, Or.inr ⟨5,by norm_num,103,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 521
  · exact ⟨521, h, by omega, Or.inl (by norm_num)⟩
  exact ⟨527, by omega, by omega, Or.inr ⟨17,by norm_num,31,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩

set_option maxHeartbeats 800000 in
private theorem gap527 (a : ℕ) (ha : 527 ≤ a) (hb : a ≤ 582) :
    ∃ m : ℕ, a < m ∧ m ≤ a+6 ∧ gapP2 m := by
  by_cases h : a < 533
  · exact ⟨533, h, by omega, Or.inr ⟨13,by norm_num,41,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 538
  · exact ⟨538, h, by omega, Or.inr ⟨2,by norm_num,269,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 543
  · exact ⟨543, h, by omega, Or.inr ⟨3,by norm_num,181,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 547
  · exact ⟨547, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 553
  · exact ⟨553, h, by omega, Or.inr ⟨7,by norm_num,79,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 559
  · exact ⟨559, h, by omega, Or.inr ⟨13,by norm_num,43,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 565
  · exact ⟨565, h, by omega, Or.inr ⟨5,by norm_num,113,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 571
  · exact ⟨571, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 577
  · exact ⟨577, h, by omega, Or.inl (by norm_num)⟩
  exact ⟨583, by omega, by omega, Or.inr ⟨11,by norm_num,53,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩

set_option maxHeartbeats 800000 in
private theorem gap583 (a : ℕ) (ha : 583 ≤ a) (hb : a ≤ 634) :
    ∃ m : ℕ, a < m ∧ m ≤ a+6 ∧ gapP2 m := by
  by_cases h : a < 589
  · exact ⟨589, h, by omega, Or.inr ⟨19,by norm_num,31,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 593
  · exact ⟨593, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 599
  · exact ⟨599, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 601
  · exact ⟨601, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 607
  · exact ⟨607, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 613
  · exact ⟨613, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 619
  · exact ⟨619, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 623
  · exact ⟨623, h, by omega, Or.inr ⟨7,by norm_num,89,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 629
  · exact ⟨629, h, by omega, Or.inr ⟨17,by norm_num,37,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  exact ⟨635, by omega, by omega, Or.inr ⟨5,by norm_num,127,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩

set_option maxHeartbeats 800000 in
private theorem gap635 (a : ℕ) (ha : 635 ≤ a) (hb : a ≤ 690) :
    ∃ m : ℕ, a < m ∧ m ≤ a+6 ∧ gapP2 m := by
  by_cases h : a < 641
  · exact ⟨641, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 647
  · exact ⟨647, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 653
  · exact ⟨653, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 659
  · exact ⟨659, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 662
  · exact ⟨662, h, by omega, Or.inr ⟨2,by norm_num,331,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 667
  · exact ⟨667, h, by omega, Or.inr ⟨23,by norm_num,29,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 673
  · exact ⟨673, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 679
  · exact ⟨679, h, by omega, Or.inr ⟨7,by norm_num,97,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 685
  · exact ⟨685, h, by omega, Or.inr ⟨5,by norm_num,137,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  exact ⟨691, by omega, by omega, Or.inl (by norm_num)⟩

set_option maxHeartbeats 800000 in
private theorem gap691 (a : ℕ) (ha : 691 ≤ a) (hb : a ≤ 744) :
    ∃ m : ℕ, a < m ∧ m ≤ a+6 ∧ gapP2 m := by
  by_cases h : a < 697
  · exact ⟨697, h, by omega, Or.inr ⟨17,by norm_num,41,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 703
  · exact ⟨703, h, by omega, Or.inr ⟨19,by norm_num,37,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 709
  · exact ⟨709, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 713
  · exact ⟨713, h, by omega, Or.inr ⟨23,by norm_num,31,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 719
  · exact ⟨719, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 723
  · exact ⟨723, h, by omega, Or.inr ⟨3,by norm_num,241,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 727
  · exact ⟨727, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 733
  · exact ⟨733, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 739
  · exact ⟨739, h, by omega, Or.inl (by norm_num)⟩
  exact ⟨745, by omega, by omega, Or.inr ⟨5,by norm_num,149,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩

set_option maxHeartbeats 800000 in
private theorem gap745 (a : ℕ) (ha : 745 ≤ a) (hb : a ≤ 802) :
    ∃ m : ℕ, a < m ∧ m ≤ a+6 ∧ gapP2 m := by
  by_cases h : a < 751
  · exact ⟨751, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 757
  · exact ⟨757, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 763
  · exact ⟨763, h, by omega, Or.inr ⟨7,by norm_num,109,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 769
  · exact ⟨769, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 773
  · exact ⟨773, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 779
  · exact ⟨779, h, by omega, Or.inr ⟨19,by norm_num,41,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 785
  · exact ⟨785, h, by omega, Or.inr ⟨5,by norm_num,157,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 791
  · exact ⟨791, h, by omega, Or.inr ⟨7,by norm_num,113,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 797
  · exact ⟨797, h, by omega, Or.inl (by norm_num)⟩
  exact ⟨803, by omega, by omega, Or.inr ⟨11,by norm_num,73,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩

set_option maxHeartbeats 800000 in
private theorem gap803 (a : ℕ) (ha : 803 ≤ a) (hb : a ≤ 852) :
    ∃ m : ℕ, a < m ∧ m ≤ a+6 ∧ gapP2 m := by
  by_cases h : a < 809
  · exact ⟨809, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 815
  · exact ⟨815, h, by omega, Or.inr ⟨5,by norm_num,163,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 821
  · exact ⟨821, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 827
  · exact ⟨827, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 831
  · exact ⟨831, h, by omega, Or.inr ⟨3,by norm_num,277,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 835
  · exact ⟨835, h, by omega, Or.inr ⟨5,by norm_num,167,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 841
  · exact ⟨841, h, by omega, Or.inr ⟨29,by norm_num,29,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 843
  · exact ⟨843, h, by omega, Or.inr ⟨3,by norm_num,281,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 849
  · exact ⟨849, h, by omega, Or.inr ⟨3,by norm_num,283,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  exact ⟨853, by omega, by omega, Or.inl (by norm_num)⟩

set_option maxHeartbeats 800000 in
private theorem gap853 (a : ℕ) (ha : 853 ≤ a) (hb : a ≤ 912) :
    ∃ m : ℕ, a < m ∧ m ≤ a+6 ∧ gapP2 m := by
  by_cases h : a < 859
  · exact ⟨859, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 865
  · exact ⟨865, h, by omega, Or.inr ⟨5,by norm_num,173,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 871
  · exact ⟨871, h, by omega, Or.inr ⟨13,by norm_num,67,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 877
  · exact ⟨877, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 883
  · exact ⟨883, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 889
  · exact ⟨889, h, by omega, Or.inr ⟨7,by norm_num,127,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 895
  · exact ⟨895, h, by omega, Or.inr ⟨5,by norm_num,179,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 901
  · exact ⟨901, h, by omega, Or.inr ⟨17,by norm_num,53,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 907
  · exact ⟨907, h, by omega, Or.inl (by norm_num)⟩
  exact ⟨913, by omega, by omega, Or.inr ⟨11,by norm_num,83,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩

set_option maxHeartbeats 800000 in
private theorem gap913 (a : ℕ) (ha : 913 ≤ a) (hb : a ≤ 966) :
    ∃ m : ℕ, a < m ∧ m ≤ a+6 ∧ gapP2 m := by
  by_cases h : a < 919
  · exact ⟨919, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 923
  · exact ⟨923, h, by omega, Or.inr ⟨13,by norm_num,71,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 929
  · exact ⟨929, h, by omega, Or.inl (by norm_num)⟩
  by_cases h : a < 934
  · exact ⟨934, h, by omega, Or.inr ⟨2,by norm_num,467,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 939
  · exact ⟨939, h, by omega, Or.inr ⟨3,by norm_num,313,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 943
  · exact ⟨943, h, by omega, Or.inr ⟨23,by norm_num,41,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 949
  · exact ⟨949, h, by omega, Or.inr ⟨13,by norm_num,73,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 955
  · exact ⟨955, h, by omega, Or.inr ⟨5,by norm_num,191,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 961
  · exact ⟨961, h, by omega, Or.inr ⟨31,by norm_num,31,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  exact ⟨967, by omega, by omega, Or.inl (by norm_num)⟩

set_option maxHeartbeats 800000 in
private theorem gap967 (a : ℕ) (ha : 967 ≤ a) (hb : a ≤ 996) :
    ∃ m : ℕ, a < m ∧ m ≤ a+6 ∧ gapP2 m := by
  by_cases h : a < 973
  · exact ⟨973, h, by omega, Or.inr ⟨7,by norm_num,139,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 979
  · exact ⟨979, h, by omega, Or.inr ⟨11,by norm_num,89,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 985
  · exact ⟨985, h, by omega, Or.inr ⟨5,by norm_num,197,by norm_num,by norm_num,by norm_num,by norm_num⟩⟩
  by_cases h : a < 991
  · exact ⟨991, h, by omega, Or.inl (by norm_num)⟩
  exact ⟨997, by omega, by omega, Or.inl (by norm_num)⟩

private theorem haveGapWitness (a : ℕ) (hl : 2 ≤ a) (hu : a ≤ 993) :
    ∃ m : ℕ, a < m ∧ m ≤ a+6 ∧ gapP2 m := by
  by_cases hb : a ≤ 60
  · exact gap2 a (by omega) (by omega)
  by_cases hb : a ≤ 120
  · exact gap61 a (by omega) (by omega)
  by_cases hb : a ≤ 178
  · exact gap121 a (by omega) (by omega)
  by_cases hb : a ≤ 238
  · exact gap179 a (by omega) (by omega)
  by_cases hb : a ≤ 294
  · exact gap239 a (by omega) (by omega)
  by_cases hb : a ≤ 352
  · exact gap295 a (by omega) (by omega)
  by_cases hb : a ≤ 412
  · exact gap353 a (by omega) (by omega)
  by_cases hb : a ≤ 468
  · exact gap413 a (by omega) (by omega)
  by_cases hb : a ≤ 526
  · exact gap469 a (by omega) (by omega)
  by_cases hb : a ≤ 582
  · exact gap527 a (by omega) (by omega)
  by_cases hb : a ≤ 634
  · exact gap583 a (by omega) (by omega)
  by_cases hb : a ≤ 690
  · exact gap635 a (by omega) (by omega)
  by_cases hb : a ≤ 744
  · exact gap691 a (by omega) (by omega)
  by_cases hb : a ≤ 802
  · exact gap745 a (by omega) (by omega)
  by_cases hb : a ≤ 852
  · exact gap803 a (by omega) (by omega)
  by_cases hb : a ≤ 912
  · exact gap853 a (by omega) (by omega)
  by_cases hb : a ≤ 966
  · exact gap913 a (by omega) (by omega)
  exact gap967 a (by omega) (by omega)

theorem target_bound : target_pred (6 : ℝ) := by
  intro a b h
  by_contra! hab
  have hR : (a : ℝ)+6 < (b : ℝ) := by linarith
  have hN : a+6 < b := by exact_mod_cast hR
  obtain ⟨m,hma,hmb,hm⟩ := haveGapWitness a h.1 (by have := h.2.2.1; omega)
  exact h.2.2.2.2.2 m ⟨hma, by omega⟩ hm
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
