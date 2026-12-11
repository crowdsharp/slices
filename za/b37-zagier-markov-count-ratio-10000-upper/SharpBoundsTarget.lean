module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/za/b37-zagier-markov-count-ratio-10000-upper/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Finite-Horizon Zagier Markov Counting Ratio #{m ≤ 10,000 Markov} / (log 30,000)² ≤ C (`|{1 <= m <= 10000 : exists a <= b <= m, a^2 + b^2 + m^2 = 3*a*b*m}| / (log 30000)^2 <= C  (21 / (log 30000)^2 = 0.197601...)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 1 10000).filter (fun m => ∃ a ∈ Finset.Icc 1 m, ∃ b ∈ Finset.Icc a m, a ^ 2 + b ^ 2 + m ^ 2 = 3 * a * b * m)).card : ℕ) : ℝ) ≤ C * (Real.log 30000) ^ 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (11 / 50) := by
  unfold target_pred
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
  rw [hCard]
  have hlog : 10 ≤ Real.log 30000 := by
    have hlo := Real.log_le_log (by positivity : 0 < (2:ℝ)^10*3^3)
      (by norm_num : (2:ℝ)^10*3^3 ≤ 30000)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlo
    norm_num at hlo
    linarith only [hlo, Real.log_two_gt_d9, Real.log_three_gt_d9]
  norm_num
  nlinarith only [hlog, sq_nonneg (Real.log 30000 - 10)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
