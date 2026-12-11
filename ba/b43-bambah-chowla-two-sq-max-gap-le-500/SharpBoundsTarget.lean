import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Maximum Gap Between Consecutive Sums of Two Squares in [0, 500] ≤ C (Bambah–Chowla Benchmark) (`max{b - a : 0 <= a < b <= 500, a, b in S_2, no m in (a,b) in S_2} <= C  (12 -> sharp 9)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a ∈ Finset.Icc 0 500, ∀ b ∈ Finset.Icc 0 500, a < b → (∃ x ∈ Finset.Icc 0 23, ∃ y ∈ Finset.Icc 0 23, x ^ 2 + y ^ 2 = a) → (∃ x ∈ Finset.Icc 0 23, ∃ y ∈ Finset.Icc 0 23, x ^ 2 + y ^ 2 = b) → (∀ m ∈ Finset.Icc (a + 1) (b - 1), ¬ ∃ x ∈ Finset.Icc 0 23, ∃ y ∈ Finset.Icc 0 23, x ^ 2 + y ^ 2 = m) → ((b - a : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
private theorem coverGroup0 (a : ℕ) (ha : 0 ≤ a)
    (hb : a ≤ 97) : ∃ w : ℕ, a < w ∧ w ≤ a + 9 ∧
      ∃ x ∈ Finset.Icc 0 23, ∃ y ∈ Finset.Icc 0 23, x^2 + y^2 = w := by
  by_cases hh : a ≤ 8
  · exact ⟨9,by omega,by omega,0,by norm_num,3,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 17
  · exact ⟨18,by omega,by omega,3,by norm_num,3,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 25
  · exact ⟨26,by omega,by omega,1,by norm_num,5,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 33
  · exact ⟨34,by omega,by omega,3,by norm_num,5,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 40
  · exact ⟨41,by omega,by omega,4,by norm_num,5,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 49
  · exact ⟨50,by omega,by omega,5,by norm_num,5,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 57
  · exact ⟨58,by omega,by omega,3,by norm_num,7,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 64
  · exact ⟨65,by omega,by omega,4,by norm_num,7,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 73
  · exact ⟨74,by omega,by omega,5,by norm_num,7,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 81
  · exact ⟨82,by omega,by omega,1,by norm_num,9,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 89
  · exact ⟨90,by omega,by omega,3,by norm_num,9,by norm_num,by norm_num⟩
  exact ⟨98,by omega,by omega,7,by norm_num,7,by norm_num,by norm_num⟩

private theorem coverGroup12 (a : ℕ) (ha : 98 ≤ a)
    (hb : a ≤ 193) : ∃ w : ℕ, a < w ∧ w ≤ a + 9 ∧
      ∃ x ∈ Finset.Icc 0 23, ∃ y ∈ Finset.Icc 0 23, x^2 + y^2 = w := by
  by_cases hh : a ≤ 105
  · exact ⟨106,by omega,by omega,5,by norm_num,9,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 112
  · exact ⟨113,by omega,by omega,7,by norm_num,8,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 121
  · exact ⟨122,by omega,by omega,1,by norm_num,11,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 129
  · exact ⟨130,by omega,by omega,7,by norm_num,9,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 136
  · exact ⟨137,by omega,by omega,4,by norm_num,11,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 145
  · exact ⟨146,by omega,by omega,5,by norm_num,11,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 152
  · exact ⟨153,by omega,by omega,3,by norm_num,12,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 161
  · exact ⟨162,by omega,by omega,9,by norm_num,9,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 169
  · exact ⟨170,by omega,by omega,7,by norm_num,11,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 177
  · exact ⟨178,by omega,by omega,3,by norm_num,13,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 184
  · exact ⟨185,by omega,by omega,8,by norm_num,11,by norm_num,by norm_num⟩
  exact ⟨194,by omega,by omega,5,by norm_num,13,by norm_num,by norm_num⟩

private theorem coverGroup24 (a : ℕ) (ha : 194 ≤ a)
    (hb : a ≤ 280) : ∃ w : ℕ, a < w ∧ w ≤ a + 9 ∧
      ∃ x ∈ Finset.Icc 0 23, ∃ y ∈ Finset.Icc 0 23, x^2 + y^2 = w := by
  by_cases hh : a ≤ 201
  · exact ⟨202,by omega,by omega,9,by norm_num,11,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 207
  · exact ⟨208,by omega,by omega,8,by norm_num,12,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 211
  · exact ⟨212,by omega,by omega,4,by norm_num,14,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 220
  · exact ⟨221,by omega,by omega,10,by norm_num,11,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 228
  · exact ⟨229,by omega,by omega,2,by norm_num,15,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 233
  · exact ⟨234,by omega,by omega,3,by norm_num,15,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 241
  · exact ⟨242,by omega,by omega,11,by norm_num,11,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 249
  · exact ⟨250,by omega,by omega,9,by norm_num,13,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 256
  · exact ⟨257,by omega,by omega,1,by norm_num,16,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 264
  · exact ⟨265,by omega,by omega,11,by norm_num,12,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 273
  · exact ⟨274,by omega,by omega,7,by norm_num,15,by norm_num,by norm_num⟩
  exact ⟨281,by omega,by omega,5,by norm_num,16,by norm_num,by norm_num⟩

private theorem coverGroup36 (a : ℕ) (ha : 281 ≤ a)
    (hb : a ≤ 376) : ∃ w : ℕ, a < w ∧ w ≤ a + 9 ∧
      ∃ x ∈ Finset.Icc 0 23, ∃ y ∈ Finset.Icc 0 23, x^2 + y^2 = w := by
  by_cases hh : a ≤ 289
  · exact ⟨290,by omega,by omega,11,by norm_num,13,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 297
  · exact ⟨298,by omega,by omega,3,by norm_num,17,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 305
  · exact ⟨306,by omega,by omega,9,by norm_num,15,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 313
  · exact ⟨314,by omega,by omega,5,by norm_num,17,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 319
  · exact ⟨320,by omega,by omega,8,by norm_num,16,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 327
  · exact ⟨328,by omega,by omega,2,by norm_num,18,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 336
  · exact ⟨337,by omega,by omega,9,by norm_num,16,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 345
  · exact ⟨346,by omega,by omega,11,by norm_num,15,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 352
  · exact ⟨353,by omega,by omega,8,by norm_num,17,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 361
  · exact ⟨362,by omega,by omega,1,by norm_num,19,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 369
  · exact ⟨370,by omega,by omega,9,by norm_num,17,by norm_num,by norm_num⟩
  exact ⟨377,by omega,by omega,11,by norm_num,16,by norm_num,by norm_num⟩

private theorem coverGroup48 (a : ℕ) (ha : 377 ≤ a)
    (hb : a ≤ 467) : ∃ w : ℕ, a < w ∧ w ≤ a + 9 ∧
      ∃ x ∈ Finset.Icc 0 23, ∃ y ∈ Finset.Icc 0 23, x^2 + y^2 = w := by
  by_cases hh : a ≤ 385
  · exact ⟨386,by omega,by omega,5,by norm_num,19,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 393
  · exact ⟨394,by omega,by omega,13,by norm_num,15,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 400
  · exact ⟨401,by omega,by omega,1,by norm_num,20,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 409
  · exact ⟨410,by omega,by omega,11,by norm_num,17,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 415
  · exact ⟨416,by omega,by omega,4,by norm_num,20,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 424
  · exact ⟨425,by omega,by omega,13,by norm_num,16,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 432
  · exact ⟨433,by omega,by omega,12,by norm_num,17,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 441
  · exact ⟨442,by omega,by omega,9,by norm_num,19,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 449
  · exact ⟨450,by omega,by omega,15,by norm_num,15,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 457
  · exact ⟨458,by omega,by omega,13,by norm_num,17,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 465
  · exact ⟨466,by omega,by omega,5,by norm_num,21,by norm_num,by norm_num⟩
  exact ⟨468,by omega,by omega,12,by norm_num,18,by norm_num,by norm_num⟩

private theorem coverGroup60 (a : ℕ) (ha : 468 ≤ a)
    (hb : a ≤ 492) : ∃ w : ℕ, a < w ∧ w ≤ a + 9 ∧
      ∃ x ∈ Finset.Icc 0 23, ∃ y ∈ Finset.Icc 0 23, x^2 + y^2 = w := by
  by_cases hh : a ≤ 476
  · exact ⟨477,by omega,by omega,6,by norm_num,21,by norm_num,by norm_num⟩
  by_cases hh : a ≤ 484
  · exact ⟨485,by omega,by omega,14,by norm_num,17,by norm_num,by norm_num⟩
  exact ⟨493,by omega,by omega,13,by norm_num,18,by norm_num,by norm_num⟩

private theorem covered (a : ℕ) (ha : a ≤ 490) : ∃ w : ℕ, a < w ∧ w ≤ a + 9 ∧
      ∃ x ∈ Finset.Icc 0 23, ∃ y ∈ Finset.Icc 0 23, x^2 + y^2 = w := by
  by_cases h : a ≤ 97
  · exact coverGroup0 a (by omega) (by omega)
  by_cases h : a ≤ 193
  · exact coverGroup12 a (by omega) (by omega)
  by_cases h : a ≤ 280
  · exact coverGroup24 a (by omega) (by omega)
  by_cases h : a ≤ 376
  · exact coverGroup36 a (by omega) (by omega)
  by_cases h : a ≤ 467
  · exact coverGroup48 a (by omega) (by omega)
  exact coverGroup60 a (by omega) (by omega)
set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (9 : ℝ) := by
  intro a ha b hb hab _ _ hno
  have hb' := (Finset.mem_Icc.mp hb).2
  have hd : b - a ≤ 9 := by
    by_contra! h
    obtain ⟨w,h1,h2,hw⟩ := covered a (by omega)
    exact hno w (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hw
  exact_mod_cast hd
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
