import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Classical

namespace SharpBounds

/-- Finite-Horizon Zagier Markov Counting Ratio #{m ≤ 10,000 Markov} / (log 30,000)² ≤ C (`|{1 <= m <= 10000 : exists a <= b <= m, a^2 + b^2 + m^2 = 3*a*b*m}| / (log 30000)^2 <= C  (21 / (log 30000)^2 = 0.197601...)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 1 10000).filter (fun m => ∃ a ∈ Finset.Icc 1 m, ∃ b ∈ Finset.Icc a m, a ^ 2 + b ^ 2 + m ^ 2 = 3 * a * b * m)).card : ℕ) : ℝ) ≤ C * (Real.log 30000) ^ 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem markov_count : (((Finset.Icc 1 10000).filter (fun c =>
      ∃ a ∈ Finset.Icc 1 c, ∃ b ∈ Finset.Icc a c, a^2+b^2+c^2=3*a*b*c)).card : ℕ) = 21 := by
  have descend (a b c : ℤ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : 1 < c)
      (h : a^2+b^2+c^2=3*a*b*c) :
      let r := 3*a*b-c
      b < c ∧ 0 < r ∧ r ≤ b ∧ a^2+b^2+r^2=3*a*b*r := by
    let r := 3*a*b-c
    have hb : 0 < b := by omega
    have ha0 : 0 < a := by omega
    have hc0 : 0 < c := by omega
    have hbc' : b < c := by
      by_contra! he
      have eq : c = b := by omega
      subst c
      have haB : a^2 ≤ b^2 := pow_le_pow_left₀ ha0.le hab 2
      by_cases h1 : a = 1
      · subst a
        nlinarith only [h,hc,show 1 < b^2 from pow_lt_pow_left₀ hc (by decide) (by decide)]
      · have hmul : 0 ≤ (3*a-3)*b^2 := mul_nonneg (by omega) (sq_nonneg b)
        have hn : 0 < (3*a-3)*b^2 := mul_pos (by omega) (sq_pos_of_pos hb)
        nlinarith only [h,haB,hn]
    have hr : c*r = a^2+b^2 := by dsimp only [r]; nlinarith only [h]
    have hr0 : 0 < r := by
      by_contra! hn
      have hcr := mul_nonpos_of_nonneg_of_nonpos hc0.le hn
      nlinarith only [hr,hcr,sq_pos_of_pos ha0,sq_nonneg b]
    have hF : (b-c)*(b-r) = a^2+2*b^2-3*a*b^2 := by dsimp only [r]; nlinarith only [h]
    have hR : r ≤ b := by
      by_contra! hn
      have hpos := mul_pos_of_neg_of_neg (sub_neg.mpr hbc') (sub_neg.mpr hn)
      have hAB : a^2 ≤ b^2 := pow_le_pow_left₀ ha0.le hab 2
      have hm : 0 ≤ (3*a-3)*b^2 := mul_nonneg (by omega) (sq_nonneg b)
      nlinarith only [hF,hpos,hAB,hm]
    refine ⟨hbc',hr0,hR,?_⟩
    calc
      a^2+b^2+r^2 = c*r+r^2 := by rw [hr]
      _ = 3*a*b*r := by dsimp only [r]; ring
  have nd (a b c : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : 1 < c)
      (h : a^2+b^2+c^2=3*a*b*c) :
      let r := 3*a*b-c
      b < c ∧ 0 < r ∧ r ≤ b ∧ a^2+b^2+r^2=3*a*b*r := by
    obtain ⟨hbc',hr0,hrb,hr⟩ := descend a b c (by exact_mod_cast ha)
      (by exact_mod_cast hab) (by exact_mod_cast hbc) (by exact_mod_cast hc) (by exact_mod_cast h)
    have hLE : c ≤ 3*a*b := by
      exact_mod_cast (show (c:ℤ) ≤ 3*(a:ℤ)*b by omega)
    have hEq : ((3*a*b-c:ℕ):ℤ) = 3*(a:ℤ)*b-c := by
      rw [Int.natCast_sub hLE]
      push_cast <;> rfl
    change 0 < 3*(a:ℤ)*(b:ℤ)-c at hr0
    change 3*(a:ℤ)*(b:ℤ)-c ≤ b at hrb
    change (a:ℤ)^2+(b:ℤ)^2+(3*(a:ℤ)*(b:ℤ)-c)^2=3*(a:ℤ)*(b:ℤ)*(3*(a:ℤ)*(b:ℤ)-c) at hr
    rw [← hEq] at hr0 hrb hr
    exact ⟨by exact_mod_cast hbc',by exact_mod_cast hr0,by exact_mod_cast hrb,by exact_mod_cast hr⟩
  let L : Finset (ℕ × ℕ × ℕ) := {(1,1,1), (1,1,2), (1,2,5), (1,5,13), (2,5,29), (1,13,34), (1,34,89), (2,29,169), (5,13,194), (1,89,233), (5,29,433), (1,233,610), (2,169,985), (13,34,1325), (1,610,1597), (5,194,2897), (1,1597,4181), (2,985,5741), (5,433,6466), (13,194,7561), (34,89,9077)}
  have move1 (t : ℕ × ℕ × ℕ) (ht : t ∈ L) :
      3*t.2.1*t.2.2-t.1 ≤ 10000 → (t.2.1,t.2.2,3*t.2.1*t.2.2-t.1) ∈ L := by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have move2 (t : ℕ × ℕ × ℕ) (ht : t ∈ L) :
      3*t.1*t.2.2-t.2.1 ≤ 10000 → (t.1,t.2.2,3*t.1*t.2.2-t.2.1) ∈ L := by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have full (c : ℕ) : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ c → c ≤ 10000 →
      a^2+b^2+c^2=3*a*b*c → (a,b,c) ∈ L := by
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro a b ha hab hbc hmax he
      by_cases hc : 1 < c
      · obtain ⟨hb,hr0,hrb,hr⟩ := nd a b c ha hab hbc hc he
        let r := 3*a*b-c
        change 0 < r at hr0
        change r ≤ b at hrb
        change a^2+b^2+r^2=3*a*b*r at hr
        have hcalc : 3*a*b-r = c := by dsimp only [r] at *; omega
        by_cases hra : r ≤ a
        · have hEq : r^2+a^2+b^2=3*r*a*b := by
            calc
              _ = a^2+b^2+r^2 := by ring
              _ = 3*a*b*r := hr
              _ = _ := by ring
          have hp := ih b hb r a (by omega) hra hab (by omega) hEq
          have hx := move1 (r,a,b) hp
          simpa only [hcalc] using hx (by change 3*a*b-r ≤ 10000; omega)
        · have hEq : a^2+r^2+b^2=3*a*r*b := by
            calc
              _ = a^2+b^2+r^2 := by ring
              _ = 3*a*b*r := hr
              _ = _ := by ring
          have hp := ih b hb a r ha (by omega) hrb (by omega) hEq
          have hx := move2 (a,r,b) hp
          simpa only [hcalc] using hx (by change 3*a*b-r ≤ 10000; omega)
      · have h1 : a = 1 := by omega
        have h2 : b = 1 := by omega
        have h3 : c = 1 := by omega
        subst a
        subst b
        subst c
        decide
  let T : Finset ℕ := {1, 2, 5, 13, 29, 34, 89, 169, 194, 233, 433, 610, 985, 1325, 1597, 2897, 4181, 5741, 6466, 7561, 9077}
  have hProj (u : ℕ × ℕ × ℕ) (hu : u ∈ L) : u.2.2 ∈ T := by
    simp only [L,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hCard : (((Finset.Icc 1 10000).filter (fun c =>
      ∃ a ∈ Finset.Icc 1 c, ∃ b ∈ Finset.Icc a c, a^2+b^2+c^2=3*a*b*c)).card : ℕ) = 21 := by
    have hSet : (Finset.Icc 1 10000).filter (fun c =>
        ∃ a ∈ Finset.Icc 1 c, ∃ b ∈ Finset.Icc a c, a^2+b^2+c^2=3*a*b*c) = T := by
      ext c
      constructor
      · intro hc
        obtain ⟨hc, a, ha, b, hb, h⟩ := Finset.mem_filter.mp hc
        obtain ⟨_,hmax⟩ := Finset.mem_Icc.mp hc
        obtain ⟨ha,hac⟩ := Finset.mem_Icc.mp ha
        obtain ⟨hab,hbc⟩ := Finset.mem_Icc.mp hb
        exact hProj (a,b,c) (full c a b ha hab hbc hmax h)
      · intro hc
        simp only [T,Finset.mem_insert,Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],1,by norm_num [Finset.mem_Icc],1,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],1,by norm_num [Finset.mem_Icc],1,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],1,by norm_num [Finset.mem_Icc],2,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],1,by norm_num [Finset.mem_Icc],5,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],2,by norm_num [Finset.mem_Icc],5,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],1,by norm_num [Finset.mem_Icc],13,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],1,by norm_num [Finset.mem_Icc],34,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],2,by norm_num [Finset.mem_Icc],29,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],5,by norm_num [Finset.mem_Icc],13,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],1,by norm_num [Finset.mem_Icc],89,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],5,by norm_num [Finset.mem_Icc],29,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],1,by norm_num [Finset.mem_Icc],233,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],2,by norm_num [Finset.mem_Icc],169,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],13,by norm_num [Finset.mem_Icc],34,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],1,by norm_num [Finset.mem_Icc],610,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],5,by norm_num [Finset.mem_Icc],194,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],1,by norm_num [Finset.mem_Icc],1597,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],2,by norm_num [Finset.mem_Icc],985,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],5,by norm_num [Finset.mem_Icc],433,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],13,by norm_num [Finset.mem_Icc],194,by norm_num [Finset.mem_Icc],by norm_num⟩
        · exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],34,by norm_num [Finset.mem_Icc],89,by norm_num [Finset.mem_Icc],by norm_num⟩
    rw [hSet]
    decide
  exact hCard

private def logPartial (x : ℚ) (n : ℕ) : ℚ :=
  2 * ∑ i ∈ Finset.range n, x^(2*i+1) / (2*i+1 : ℕ)

private def logRemainder (x : ℚ) (n : ℕ) : ℚ :=
  2 * x^(2*n+1) / (1-x^2)

private theorem log_bounds (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (logPartial x n : ℝ) ≤ Real.log ((1+x)/(1-x) : ℝ) ∧
      Real.log ((1+x)/(1-x) : ℝ) ≤ ((logPartial x n + logRemainder x n : ℚ) : ℝ) := by
  have h0 : (0 : ℝ) ≤ x := by exact_mod_cast hx0
  have h1 : (x : ℝ) < 1 := by exact_mod_cast hx1
  have hL := Real.sum_range_le_log_div h0 h1 n
  have hU := Real.log_div_le_sum_range_add h0 h1 n
  unfold logPartial logRemainder
  push_cast
  constructor
  · linarith only [hL]
  · rw [mul_div_assoc]
    linarith only [hU]

private theorem log30000_bounds :
    (10308952660644292427467/1000000000000000000000 : ℝ) ≤ Real.log 30000 ∧ Real.log 30000 ≤ (10308952660644292427468/1000000000000000000000 : ℝ) := by
  obtain ⟨h2L,h2U⟩ := log_bounds (1/3) (by norm_num) (by norm_num) 27
  obtain ⟨hmL,hmU⟩ := log_bounds (851/2899) (by norm_num) (by norm_num) 27
  rw [show ((1 + ((1/3 : ℚ) : ℝ)) / (1 - ((1/3 : ℚ) : ℝ))) = 2 by norm_num] at h2L h2U
  rw [show ((1 + ((851/2899 : ℚ) : ℝ)) / (1 - ((851/2899 : ℚ) : ℝ))) = 30000/16384 by norm_num] at hmL hmU
  have hl : (10308952660644292427467/1000000000000000000000 : ℚ) ≤ 14 * logPartial (1/3) 27 + logPartial (851/2899) 27 := by
    decide +kernel
  have hu : 14 * (logPartial (1/3) 27 + logRemainder (1/3) 27) +
      (logPartial (851/2899) 27 + logRemainder (851/2899) 27) ≤ (10308952660644292427468/1000000000000000000000 : ℚ) := by
    decide +kernel
  have hl' := (Rat.cast_le (K := ℝ)).2 hl
  have hu' := (Rat.cast_le (K := ℝ)).2 hu
  push_cast at hl' hu'
  simp only [Rat.cast_add] at h2U hmU
  have hm : Real.log (30000/16384 : ℝ) = Real.log 30000 - 14 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (16384 : ℝ) = 2^14 by norm_num,
      Real.log_pow]
    norm_num
  rw [hm] at hmL hmU
  constructor <;> linarith only [h2L,h2U,hmL,hmU,hl',hu']

theorem target_bound : target_pred (49400371255602708281/250000000000000000000) := by
  unfold target_pred
  rw [markov_count]
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10308952660644292427467/1000000000000000000000) log30000_bounds.1 2
  calc
    (↑(21 : ℕ) : ℝ) ≤ (49400371255602708281/250000000000000000000 : ℝ) * (10308952660644292427467/1000000000000000000000)^2 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
