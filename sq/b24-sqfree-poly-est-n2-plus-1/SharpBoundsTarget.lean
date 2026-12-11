import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Estermann's constant `∏_{p ≡ 1 (4)} (1 - 2/p²)` is `≥ c`
    (`C_Est ≈ 0.8948412`, the exact asymptotic density of squarefree values of `n² + 1`). -/
def B24SqfreePolyEstN2Plus1Bound (c : ℝ) : Prop :=
  ∃ C_Est : ℝ,
    Filter.Tendsto
      (fun N : ℕ => ∏ p ∈ (Finset.Icc 5 N).filter (fun p => p.Prime ∧ p % 4 = 1), (1 - 2 / (p : ℝ) ^ 2))
      Filter.atTop (nhds C_Est) ∧
    c ≤ C_Est

end SharpBounds

namespace SharpBounds

open Filter
open scoped Topology

private noncomputable def weight (p : ℕ) : ℝ := 2/(p:ℝ)^2
private def indices (N : ℕ) := (Finset.Icc 5 N).filter (fun p => p.Prime ∧ p % 4 = 1)
private noncomputable def partialProduct (N : ℕ) := ∏ p ∈ indices N, (1-weight p)

private theorem weight_nonneg (p : ℕ) : 0 ≤ weight p := by unfold weight; positivity
private theorem weight_le {p : ℕ} (hp : 5 ≤ p) : weight p ≤ 1 := by
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
  unfold weight
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg ((p:ℝ)-5)]

private theorem prod_lower (s : Finset ℕ) (hs : ∀ p ∈ s, 5 ≤ p) :
    1 - (∑ p ∈ s, weight p) ≤ ∏ p ∈ s, (1 - weight p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have h₁ := weight_nonneg a
    have h₂ := weight_le (hs a (Finset.mem_insert_self a t))
    have h₃ : 0 ≤ ∑ p ∈ t, weight p := Finset.sum_nonneg fun p _ => weight_nonneg p
    have h₄ := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith [mul_nonneg h₁ h₃, mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₄)]

private theorem partial_anti : Antitone partialProduct := by
  intro a b hab
  unfold partialProduct
  apply Finset.prod_le_prod_of_subset_of_le_one₀
  · intro p hp
    obtain ⟨hr, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi.trans hab⟩, hprime⟩
  · exact fun p hp => sub_nonneg.mpr (weight_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
  · exact fun p _ _ => sub_le_self _ (weight_nonneg p)

private def prefixPrimes : Finset ℕ := {5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197}

private def trialDivisors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private def score (k : ℕ) : ℕ :=
  let p := 4*k+1
  if trialDivisors.all (fun q => decide (p%q ≠ 0)) then 2000000000000/(p^2)+1 else 0

private theorem sum_range_list (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
  change ((Multiset.range n).map f).sum = _
  rfl

private theorem score_sum (a n : ℕ) :
    (∑ k ∈ Finset.Ico a (a+n), score k) =
      ((List.range n).map (fun j => score (a+j))).sum := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sum_range_list]

set_option maxHeartbeats 400000 in
private theorem prefix0 (p : ℕ) (ha : 5 ≤ p) (hb : p ≤ 29) :
    (p.Prime ∧ p%4=1) ↔ p ∈ prefixPrimes := by
  interval_cases p <;> norm_num [prefixPrimes]

set_option maxHeartbeats 400000 in
private theorem prefix1 (p : ℕ) (ha : 30 ≤ p) (hb : p ≤ 54) :
    (p.Prime ∧ p%4=1) ↔ p ∈ prefixPrimes := by
  interval_cases p <;> norm_num [prefixPrimes]

set_option maxHeartbeats 400000 in
private theorem prefix2 (p : ℕ) (ha : 55 ≤ p) (hb : p ≤ 79) :
    (p.Prime ∧ p%4=1) ↔ p ∈ prefixPrimes := by
  interval_cases p <;> norm_num [prefixPrimes]

set_option maxHeartbeats 400000 in
private theorem prefix3 (p : ℕ) (ha : 80 ≤ p) (hb : p ≤ 104) :
    (p.Prime ∧ p%4=1) ↔ p ∈ prefixPrimes := by
  interval_cases p <;> norm_num [prefixPrimes]

set_option maxHeartbeats 400000 in
private theorem prefix4 (p : ℕ) (ha : 105 ≤ p) (hb : p ≤ 129) :
    (p.Prime ∧ p%4=1) ↔ p ∈ prefixPrimes := by
  interval_cases p <;> norm_num [prefixPrimes]

set_option maxHeartbeats 400000 in
private theorem prefix5 (p : ℕ) (ha : 130 ≤ p) (hb : p ≤ 154) :
    (p.Prime ∧ p%4=1) ↔ p ∈ prefixPrimes := by
  interval_cases p <;> norm_num [prefixPrimes]

set_option maxHeartbeats 400000 in
private theorem prefix6 (p : ℕ) (ha : 155 ≤ p) (hb : p ≤ 179) :
    (p.Prime ∧ p%4=1) ↔ p ∈ prefixPrimes := by
  interval_cases p <;> norm_num [prefixPrimes]

set_option maxHeartbeats 400000 in
private theorem prefix7 (p : ℕ) (ha : 180 ≤ p) (hb : p ≤ 200) :
    (p.Prime ∧ p%4=1) ↔ p ∈ prefixPrimes := by
  interval_cases p <;> norm_num [prefixPrimes]

private theorem prefix_exact : partialProduct 200 = (5580917285364363330810367205587753413897588984321729344430417881787119 : ℝ) / 6232265423962054149084626842066179012022925531402493818129171029117825 := by
  have h : indices 200 = prefixPrimes := by
    ext p
    by_cases hp₁ : 5 ≤ p
    · by_cases hp₂ : p ≤ 200
      · simp only [indices, Finset.mem_filter, Finset.mem_Icc, hp₁, hp₂, and_self, true_and]
        by_cases h0 : p ≤ 29
        · exact prefix0 p (by omega) h0
        · skip
          by_cases h1 : p ≤ 54
          · exact prefix1 p (by omega) h1
          · skip
            by_cases h2 : p ≤ 79
            · exact prefix2 p (by omega) h2
            · skip
              by_cases h3 : p ≤ 104
              · exact prefix3 p (by omega) h3
              · skip
                by_cases h4 : p ≤ 129
                · exact prefix4 p (by omega) h4
                · skip
                  by_cases h5 : p ≤ 154
                  · exact prefix5 p (by omega) h5
                  · skip
                    by_cases h6 : p ≤ 179
                    · exact prefix6 p (by omega) h6
                    · skip
                      exact prefix7 p (by omega) hp₂
      · simp [indices, hp₂, prefixPrimes]
        omega
    · simp [indices, hp₁, prefixPrimes]
      omega
  unfold partialProduct
  rw [h]
  norm_num [prefixPrimes, Finset.prod_insert, weight]

set_option maxRecDepth 5000 in
private theorem score_block0 : (∑ k ∈ Finset.Ico 50 200, score k) = 561816448 := by
  rw [score_sum 50 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block1 : (∑ k ∈ Finset.Ico 200 350, score k) = 75419786 := by
  rw [score_sum 200 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block2 : (∑ k ∈ Finset.Ico 350 500, score k) = 26901683 := by
  rw [score_sum 350 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block3 : (∑ k ∈ Finset.Ico 500 650, score k) = 14362999 := by
  rw [score_sum 500 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block4 : (∑ k ∈ Finset.Ico 650 800, score k) = 9329674 := by
  rw [score_sum 650 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block5 : (∑ k ∈ Finset.Ico 800 950, score k) = 6238471 := by
  rw [score_sum 800 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block6 : (∑ k ∈ Finset.Ico 950 1100, score k) = 4150110 := by
  rw [score_sum 950 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block7 : (∑ k ∈ Finset.Ico 1100 1250, score k) = 3077805 := by
  rw [score_sum 1100 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block8 : (∑ k ∈ Finset.Ico 1250 1400, score k) = 2272330 := by
  rw [score_sum 1250 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block9 : (∑ k ∈ Finset.Ico 1400 1550, score k) = 1907778 := by
  rw [score_sum 1400 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block10 : (∑ k ∈ Finset.Ico 1550 1700, score k) = 1806101 := by
  rw [score_sum 1550 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block11 : (∑ k ∈ Finset.Ico 1700 1850, score k) = 1190214 := by
  rw [score_sum 1700 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block12 : (∑ k ∈ Finset.Ico 1850 2000, score k) = 1254494 := by
  rw [score_sum 1850 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block13 : (∑ k ∈ Finset.Ico 2000 2150, score k) = 960986 := by
  rw [score_sum 2000 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block14 : (∑ k ∈ Finset.Ico 2150 2300, score k) = 861799 := by
  rw [score_sum 2150 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block15 : (∑ k ∈ Finset.Ico 2300 2450, score k) = 755489 := by
  rw [score_sum 2300 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block16 : (∑ k ∈ Finset.Ico 2450 2600, score k) = 587031 := by
  rw [score_sum 2450 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block17 : (∑ k ∈ Finset.Ico 2600 2750, score k) = 506396 := by
  rw [score_sum 2600 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block18 : (∑ k ∈ Finset.Ico 2750 2900, score k) = 408173 := by
  rw [score_sum 2750 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block19 : (∑ k ∈ Finset.Ico 2900 3050, score k) = 480319 := by
  rw [score_sum 2900 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block20 : (∑ k ∈ Finset.Ico 3050 3200, score k) = 461490 := by
  rw [score_sum 3050 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block21 : (∑ k ∈ Finset.Ico 3200 3350, score k) = 351064 := by
  rw [score_sum 3200 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block22 : (∑ k ∈ Finset.Ico 3350 3500, score k) = 352489 := by
  rw [score_sum 3350 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block23 : (∑ k ∈ Finset.Ico 3500 3650, score k) = 283249 := by
  rw [score_sum 3500 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block24 : (∑ k ∈ Finset.Ico 3650 3800, score k) = 288305 := by
  rw [score_sum 3650 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block25 : (∑ k ∈ Finset.Ico 3800 3950, score k) = 266741 := by
  rw [score_sum 3800 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block26 : (∑ k ∈ Finset.Ico 3950 4100, score k) = 231358 := by
  rw [score_sum 3950 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block27 : (∑ k ∈ Finset.Ico 4100 4250, score k) = 187329 := by
  rw [score_sum 4100 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block28 : (∑ k ∈ Finset.Ico 4250 4400, score k) = 207029 := by
  rw [score_sum 4250 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block29 : (∑ k ∈ Finset.Ico 4400 4550, score k) = 193044 := by
  rw [score_sum 4400 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block30 : (∑ k ∈ Finset.Ico 4550 4700, score k) = 205021 := by
  rw [score_sum 4550 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block31 : (∑ k ∈ Finset.Ico 4700 4850, score k) = 136514 := by
  rw [score_sum 4700 150]
  rfl

set_option maxRecDepth 5000 in
private theorem score_block32 : (∑ k ∈ Finset.Ico 4850 5000, score k) = 185710 := by
  rw [score_sum 4850 150]
  rfl

private theorem score_tail32 : (∑ k ∈ Finset.Ico 4850 5000, score k) = 185710 := by
  exact score_block32

private theorem score_tail31 : (∑ k ∈ Finset.Ico 4700 5000, score k) = 322224 := by
  rw [← Finset.sum_Ico_consecutive score (show 4700 ≤ 4850 by decide) (show 4850 ≤ 5000 by decide),
    score_block31, score_tail32]

private theorem score_tail30 : (∑ k ∈ Finset.Ico 4550 5000, score k) = 527245 := by
  rw [← Finset.sum_Ico_consecutive score (show 4550 ≤ 4700 by decide) (show 4700 ≤ 5000 by decide),
    score_block30, score_tail31]

private theorem score_tail29 : (∑ k ∈ Finset.Ico 4400 5000, score k) = 720289 := by
  rw [← Finset.sum_Ico_consecutive score (show 4400 ≤ 4550 by decide) (show 4550 ≤ 5000 by decide),
    score_block29, score_tail30]

private theorem score_tail28 : (∑ k ∈ Finset.Ico 4250 5000, score k) = 927318 := by
  rw [← Finset.sum_Ico_consecutive score (show 4250 ≤ 4400 by decide) (show 4400 ≤ 5000 by decide),
    score_block28, score_tail29]

private theorem score_tail27 : (∑ k ∈ Finset.Ico 4100 5000, score k) = 1114647 := by
  rw [← Finset.sum_Ico_consecutive score (show 4100 ≤ 4250 by decide) (show 4250 ≤ 5000 by decide),
    score_block27, score_tail28]

private theorem score_tail26 : (∑ k ∈ Finset.Ico 3950 5000, score k) = 1346005 := by
  rw [← Finset.sum_Ico_consecutive score (show 3950 ≤ 4100 by decide) (show 4100 ≤ 5000 by decide),
    score_block26, score_tail27]

private theorem score_tail25 : (∑ k ∈ Finset.Ico 3800 5000, score k) = 1612746 := by
  rw [← Finset.sum_Ico_consecutive score (show 3800 ≤ 3950 by decide) (show 3950 ≤ 5000 by decide),
    score_block25, score_tail26]

private theorem score_tail24 : (∑ k ∈ Finset.Ico 3650 5000, score k) = 1901051 := by
  rw [← Finset.sum_Ico_consecutive score (show 3650 ≤ 3800 by decide) (show 3800 ≤ 5000 by decide),
    score_block24, score_tail25]

private theorem score_tail23 : (∑ k ∈ Finset.Ico 3500 5000, score k) = 2184300 := by
  rw [← Finset.sum_Ico_consecutive score (show 3500 ≤ 3650 by decide) (show 3650 ≤ 5000 by decide),
    score_block23, score_tail24]

private theorem score_tail22 : (∑ k ∈ Finset.Ico 3350 5000, score k) = 2536789 := by
  rw [← Finset.sum_Ico_consecutive score (show 3350 ≤ 3500 by decide) (show 3500 ≤ 5000 by decide),
    score_block22, score_tail23]

private theorem score_tail21 : (∑ k ∈ Finset.Ico 3200 5000, score k) = 2887853 := by
  rw [← Finset.sum_Ico_consecutive score (show 3200 ≤ 3350 by decide) (show 3350 ≤ 5000 by decide),
    score_block21, score_tail22]

private theorem score_tail20 : (∑ k ∈ Finset.Ico 3050 5000, score k) = 3349343 := by
  rw [← Finset.sum_Ico_consecutive score (show 3050 ≤ 3200 by decide) (show 3200 ≤ 5000 by decide),
    score_block20, score_tail21]

private theorem score_tail19 : (∑ k ∈ Finset.Ico 2900 5000, score k) = 3829662 := by
  rw [← Finset.sum_Ico_consecutive score (show 2900 ≤ 3050 by decide) (show 3050 ≤ 5000 by decide),
    score_block19, score_tail20]

private theorem score_tail18 : (∑ k ∈ Finset.Ico 2750 5000, score k) = 4237835 := by
  rw [← Finset.sum_Ico_consecutive score (show 2750 ≤ 2900 by decide) (show 2900 ≤ 5000 by decide),
    score_block18, score_tail19]

private theorem score_tail17 : (∑ k ∈ Finset.Ico 2600 5000, score k) = 4744231 := by
  rw [← Finset.sum_Ico_consecutive score (show 2600 ≤ 2750 by decide) (show 2750 ≤ 5000 by decide),
    score_block17, score_tail18]

private theorem score_tail16 : (∑ k ∈ Finset.Ico 2450 5000, score k) = 5331262 := by
  rw [← Finset.sum_Ico_consecutive score (show 2450 ≤ 2600 by decide) (show 2600 ≤ 5000 by decide),
    score_block16, score_tail17]

private theorem score_tail15 : (∑ k ∈ Finset.Ico 2300 5000, score k) = 6086751 := by
  rw [← Finset.sum_Ico_consecutive score (show 2300 ≤ 2450 by decide) (show 2450 ≤ 5000 by decide),
    score_block15, score_tail16]

private theorem score_tail14 : (∑ k ∈ Finset.Ico 2150 5000, score k) = 6948550 := by
  rw [← Finset.sum_Ico_consecutive score (show 2150 ≤ 2300 by decide) (show 2300 ≤ 5000 by decide),
    score_block14, score_tail15]

private theorem score_tail13 : (∑ k ∈ Finset.Ico 2000 5000, score k) = 7909536 := by
  rw [← Finset.sum_Ico_consecutive score (show 2000 ≤ 2150 by decide) (show 2150 ≤ 5000 by decide),
    score_block13, score_tail14]

private theorem score_tail12 : (∑ k ∈ Finset.Ico 1850 5000, score k) = 9164030 := by
  rw [← Finset.sum_Ico_consecutive score (show 1850 ≤ 2000 by decide) (show 2000 ≤ 5000 by decide),
    score_block12, score_tail13]

private theorem score_tail11 : (∑ k ∈ Finset.Ico 1700 5000, score k) = 10354244 := by
  rw [← Finset.sum_Ico_consecutive score (show 1700 ≤ 1850 by decide) (show 1850 ≤ 5000 by decide),
    score_block11, score_tail12]

private theorem score_tail10 : (∑ k ∈ Finset.Ico 1550 5000, score k) = 12160345 := by
  rw [← Finset.sum_Ico_consecutive score (show 1550 ≤ 1700 by decide) (show 1700 ≤ 5000 by decide),
    score_block10, score_tail11]

private theorem score_tail9 : (∑ k ∈ Finset.Ico 1400 5000, score k) = 14068123 := by
  rw [← Finset.sum_Ico_consecutive score (show 1400 ≤ 1550 by decide) (show 1550 ≤ 5000 by decide),
    score_block9, score_tail10]

private theorem score_tail8 : (∑ k ∈ Finset.Ico 1250 5000, score k) = 16340453 := by
  rw [← Finset.sum_Ico_consecutive score (show 1250 ≤ 1400 by decide) (show 1400 ≤ 5000 by decide),
    score_block8, score_tail9]

private theorem score_tail7 : (∑ k ∈ Finset.Ico 1100 5000, score k) = 19418258 := by
  rw [← Finset.sum_Ico_consecutive score (show 1100 ≤ 1250 by decide) (show 1250 ≤ 5000 by decide),
    score_block7, score_tail8]

private theorem score_tail6 : (∑ k ∈ Finset.Ico 950 5000, score k) = 23568368 := by
  rw [← Finset.sum_Ico_consecutive score (show 950 ≤ 1100 by decide) (show 1100 ≤ 5000 by decide),
    score_block6, score_tail7]

private theorem score_tail5 : (∑ k ∈ Finset.Ico 800 5000, score k) = 29806839 := by
  rw [← Finset.sum_Ico_consecutive score (show 800 ≤ 950 by decide) (show 950 ≤ 5000 by decide),
    score_block5, score_tail6]

private theorem score_tail4 : (∑ k ∈ Finset.Ico 650 5000, score k) = 39136513 := by
  rw [← Finset.sum_Ico_consecutive score (show 650 ≤ 800 by decide) (show 800 ≤ 5000 by decide),
    score_block4, score_tail5]

private theorem score_tail3 : (∑ k ∈ Finset.Ico 500 5000, score k) = 53499512 := by
  rw [← Finset.sum_Ico_consecutive score (show 500 ≤ 650 by decide) (show 650 ≤ 5000 by decide),
    score_block3, score_tail4]

private theorem score_tail2 : (∑ k ∈ Finset.Ico 350 5000, score k) = 80401195 := by
  rw [← Finset.sum_Ico_consecutive score (show 350 ≤ 500 by decide) (show 500 ≤ 5000 by decide),
    score_block2, score_tail3]

private theorem score_tail1 : (∑ k ∈ Finset.Ico 200 5000, score k) = 155820981 := by
  rw [← Finset.sum_Ico_consecutive score (show 200 ≤ 350 by decide) (show 350 ≤ 5000 by decide),
    score_block1, score_tail2]

private theorem score_tail0 : (∑ k ∈ Finset.Ico 50 5000, score k) = 717637429 := by
  rw [← Finset.sum_Ico_consecutive score (show 50 ≤ 200 by decide) (show 200 ≤ 5000 by decide),
    score_block0, score_tail1]

private theorem p_index {p : ℕ} (hp : p%4=1) : p = 4*(p/4)+1 := by
  have h := Nat.div_add_mod p 4
  omega

private theorem scaled_score {p : ℕ} (hp : p.Prime) (hp₁ : 200 < p) (hp₄ : p%4=1) :
    weight p ≤ (score (p/4) : ℝ) / 1000000000000 := by
  have hall : trialDivisors.all (fun q => decide (p%q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    simp only [decide_eq_true_eq]
    have hq₂ : 2 ≤ q ∧ q ≤ 139 := by simp [trialDivisors] at hq; omega
    intro hh
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hh) with e | e <;> omega
  have he : 4*(p/4)+1 = p := (p_index hp₄).symm
  simp only [score, he, hall, if_true]
  have hz : 0 < p^2 := by positivity
  have hpr : 0 < ((p:ℝ)^2) := by positivity
  have hmul : 2000000000000 < (2000000000000 / (p^2) + 1) * p^2 :=
    (Nat.div_lt_iff_lt_mul hz).mp (Nat.lt_succ_self _)
  have hcast : (2000000000000 : ℝ) <
      ((2000000000000 / (p^2) + 1 : ℕ) : ℝ) * (p:ℝ)^2 := by exact_mod_cast hmul
  unfold weight
  apply (div_le_iff₀ hpr).mpr
  nlinarith [hcast]

private theorem index_sum (s : Finset ℕ) (a b : ℕ)
    (hs : ∀ p ∈ s, p%4=1 ∧ a ≤ p/4 ∧ p/4 < b)
    (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (h : ∀ p ∈ s, weight p ≤ f (p/4)) :
    (∑ p ∈ s, weight p) ≤ ∑ k ∈ Finset.Ico a b, f k := by
  have hinj : Set.InjOn (fun p : ℕ => p/4) (s : Set ℕ) := by
    intro p hp q hq hh
    change p/4 = q/4 at hh
    have h₁ := p_index (hs p hp).1
    have h₂ := p_index (hs q hq).1
    omega
  have hsub : s.image (fun p : ℕ => p/4) ⊆ Finset.Ico a b := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Ico.mpr (hs p hp).2
  calc
    _ ≤ ∑ p ∈ s, f (p/4) := Finset.sum_le_sum h
    _ = ∑ k ∈ s.image (fun p : ℕ => p/4), f k := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hf k)

private noncomputable def envelope (k : ℕ) : ℝ := 1/(8*(k:ℝ)-6)

private theorem envelope_step {k : ℕ} (hk : 5000 ≤ k) :
    weight (4*k+1) ≤ envelope k - envelope (k+1) := by
  have hk' : (5000:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : 0 < 8*(k:ℝ)-6 := by linarith
  have h₂ : 0 < 8*(k:ℝ)+2 := by linarith
  have h₃ : 0 < (4*(k:ℝ)+1)^2 := by positivity
  have hstep : envelope k-envelope (k+1) = 8/((8*(k:ℝ)-6)*(8*(k:ℝ)+2)) := by
    unfold envelope
    push_cast
    rw [show 8*((k:ℝ)+1)-6 = 8*(k:ℝ)+2 by ring]
    field_simp [h₁.ne', h₂.ne']
    ring
  rw [hstep]
  unfold weight
  push_cast
  exact (div_le_div_iff₀ h₃ (mul_pos h₁ h₂)).mpr (by nlinarith)

private theorem envelope_sum (B : ℕ) (hB : 5000 ≤ B) :
    (∑ k ∈ Finset.Ico 5000 B, weight (4*k+1)) ≤ 1/39994 := by
  have htel (n : ℕ) (hn : 5000 ≤ n) :
      (∑ k ∈ Finset.Ico 5000 n, (envelope k-envelope (k+1))) = envelope 5000-envelope n := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn, ih]
      ring
  calc
    _ ≤ ∑ k ∈ Finset.Ico 5000 B, (envelope k-envelope (k+1)) :=
      Finset.sum_le_sum (fun k hk => envelope_step (Finset.mem_Ico.mp hk).1)
    _ = envelope 5000-envelope B := htel B hB
    _ ≤ _ := by
      have hn' : (5000:ℝ) ≤ B := by exact_mod_cast hB
      have hE : 0 ≤ envelope B := by unfold envelope; exact div_nonneg (by norm_num) (by linarith)
      have hc : envelope 5000 = (1:ℝ)/39994 := by norm_num [envelope]
      rw [← hc]
      exact sub_le_self _ hE

private theorem tail_sum (X : ℕ) (hX : 20000 ≤ X) :
    (∑ p ∈ (indices X).filter (fun p => 200 < p), weight p) ≤
      717637429/1000000000000 + 1/39994 := by
  let T := (indices X).filter (fun p => 200 < p)
  have hf (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p%4=1 ∧ 200<p ∧ p≤X := by
    obtain ⟨h, hlarge⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr, hprime, hm⟩ := Finset.mem_filter.mp h
    exact ⟨hprime, hm, hlarge, (Finset.mem_Icc.mp hr).2⟩
  have hA : (∑ p ∈ T.filter (fun p => p≤20000), weight p) ≤
      717637429/1000000000000 := by
    calc
      _ ≤ ∑ k ∈ Finset.Ico 50 5000, (score k:ℝ)/1000000000000 := by
        apply index_sum
        · intro p hp
          obtain ⟨h, hpN⟩ := Finset.mem_filter.mp hp
          obtain ⟨hprime, hmod, hlo, hhi⟩ := hf p h
          have he := p_index hmod
          exact ⟨hmod, by omega, by omega⟩
        · intro k
          positivity
        · intro p hp
          obtain ⟨hprime, hmod, hlo, _⟩ := hf p (Finset.mem_filter.mp hp).1
          exact scaled_score hprime hlo hmod
      _ = _ := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← Nat.cast_sum, score_tail0]
        norm_num
  have hB : (∑ p ∈ T.filter (fun p => ¬p≤20000), weight p) ≤ 1/39994 := by
    refine (index_sum _ 5000 (X+1) ?_ (fun k => weight (4*k+1)) (fun k => weight_nonneg _) ?_).trans
      (envelope_sum (X+1) (by omega))
    · intro p hp
      obtain ⟨h, hpN⟩ := Finset.mem_filter.mp hp
      obtain ⟨hprime, hmod, hlo, hhi⟩ := hf p h
      have he := p_index hmod
      exact ⟨hmod, by omega, by omega⟩
    · intro p hp
      rw [← p_index (hf p (Finset.mem_filter.mp hp).1).2.1]
  change (∑ p ∈ T, weight p) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not T (fun p => p≤20000)]
  exact add_le_add hA hB

private theorem partial_bound (X : ℕ) (hX : 20000 ≤ X) : (894822:ℝ)/1000000 ≤ partialProduct X := by
  have hpre : (indices X).filter (fun p => p≤200) = indices 200 := by
    ext p
    simp only [indices, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hlo,hhi⟩,hp⟩,hc⟩
      exact ⟨⟨hlo,hc⟩,hp⟩
    · rintro ⟨⟨hlo,hhi⟩,hp⟩
      exact ⟨⟨⟨hlo,by omega⟩,hp⟩,hhi⟩
  have hprod : partialProduct X = partialProduct 200 *
      ∏ p ∈ (indices X).filter (fun p => 200 < p), (1-weight p) := by
    unfold partialProduct
    rw [← Finset.prod_filter_mul_prod_filter_not (indices X) (fun p => p≤200), hpre]
    simp only [not_le]
  rw [hprod, prefix_exact]
  refine le_trans (b := (5580917285364363330810367205587753413897588984321729344430417881787119/6232265423962054149084626842066179012022925531402493818129171029117825 : ℝ)*(1-(717637429/1000000000000+1/39994))) (by norm_num) ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (sub_le_sub_left (tail_sum X hX) 1).trans
    (prod_lower _ fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)

theorem target_bound : B24SqfreePolyEstN2Plus1Bound (894822 / 1000000) := by
  have hb (n : ℕ) : (894822:ℝ)/1000000 ≤ partialProduct n := by
    exact (partial_bound (max n 20000) (le_max_right _ _)).trans (partial_anti (le_max_left _ _))
  have hl : BddBelow (Set.range partialProduct) := by
    refine ⟨(894822:ℝ)/1000000, ?_⟩
    rintro y ⟨n,hy⟩
    rw [← hy]
    exact hb n
  refine ⟨⨅ n, partialProduct n, tendsto_atTop_ciInf partial_anti hl, ?_⟩
  exact le_ciInf hb

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
