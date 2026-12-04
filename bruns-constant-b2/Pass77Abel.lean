import TwinBrunSieve.TwinPrimeIntervals
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace TwinBrunSieve.Certificate77
open MeasureTheory Set
noncomputable def pairIndicator (n : ℕ) : ℝ := if n.Prime ∧ (n+2).Prime then 1 else 0
noncomputable def brunPrefix (x : ℝ) : ℝ :=
  ∑ p ∈ twinPrimeInterval 0 x, (1/(p:ℝ) + 1/((p:ℝ)+2))

theorem indicator_count {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, pairIndicator n = (twinPrimeCount x : ℝ) := by
  classical
  have he : (Finset.Icc 0 ⌊x⌋₊).filter (fun n : ℕ => n.Prime ∧ (n+2).Prime) =
      twinPrimeInterval 0 x := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and, mem_twinPrimeInterval,
      zero_add, Nat.le_floor_iff hx]
    constructor
    · rintro ⟨hu,hp,hq⟩
      exact ⟨hp,hq,by exact_mod_cast hp.pos,hu⟩
    · tauto
  rw [twinPrimeCount, ← he, Finset.card_filter]
  simp [pairIndicator]

theorem doubled_reciprocal_abel {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (2/(n:ℝ))*pairIndicator n) =
      (2/b)*(twinPrimeCount b : ℝ) - (2/a)*(twinPrimeCount a : ℝ) +
      ∫ t in a..b, (2/t^2)*(twinPrimeCount t : ℝ) := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun u : ℝ => 2/u) (-(2/t^2)) t := by
    convert (hasDerivAt_const t (2:ℝ)).div (hasDerivAt_id t) (ha.trans_le ht.1).ne' using 1 <;> simp only [id_eq] <;> ring
  have hc : ContinuousOn (deriv (fun u : ℝ => 2/u)) (Icc a b) := by
    apply (show ContinuousOn (fun t : ℝ => -(2/t^2)) (Icc a b) from
      (continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero _ (ha.trans_le ht.1).ne')).neg).congr
    exact fun t ht => (hd t ht).deriv
  have he := sum_mul_eq_sub_sub_integral_mul pairIndicator ha.le hab
    (fun t ht => (hd t ht).differentiableAt) hc.integrableOn_Icc
  rw [indicator_count ha.le,indicator_count (ha.le.trans hab)] at he
  rw [he,intervalIntegral.integral_of_le hab, ← sub_neg_eq_add, ← integral_neg]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp only
  rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,indicator_count (ha.le.trans ht.1.le)]
  ring

theorem prefix_tail_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    brunPrefix b ≤ brunPrefix a + (2/b)*(twinPrimeCount b : ℝ) - (2/a)*(twinPrimeCount a : ℝ) +
      ∫ t in a..b, (2/t^2)*(twinPrimeCount t : ℝ) := by
  classical
  have hs : twinPrimeInterval 0 a ⊆ twinPrimeInterval 0 b := by
    intro p hp
    rcases mem_twinPrimeInterval.mp hp with ⟨h1,h2,h3,h4⟩
    exact mem_twinPrimeInterval.mpr ⟨h1,h2,h3,by linarith⟩
  have he : (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun n : ℕ => n.Prime ∧ (n+2).Prime) =
      twinPrimeInterval 0 b \ twinPrimeInterval 0 a := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Ioc,Finset.mem_sdiff,mem_twinPrimeInterval,
      zero_add,Nat.le_floor_iff (ha.le.trans hab),Nat.floor_lt ha.le]
    constructor
    · rintro ⟨⟨hl,hr⟩,hp,hq⟩
      exact ⟨⟨hp,hq,ha.trans hl,hr⟩,fun h => not_le_of_gt hl h.2.2.2⟩
    · rintro ⟨⟨hp,hq,h0,hu⟩,hn⟩
      exact ⟨⟨lt_of_not_ge (fun h => hn ⟨hp,hq,h0,h⟩),hu⟩,hp,hq⟩
  have h := Finset.sum_sdiff hs (f:=fun p : ℕ => (1/(p:ℝ) + 1/((p:ℝ)+2)))
  have ht : (∑ p ∈ twinPrimeInterval 0 b \ twinPrimeInterval 0 a, (1/(p:ℝ) + 1/((p:ℝ)+2))) ≤
      ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (2/(n:ℝ))*pairIndicator n := by
    rw [← he, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro n hn
    unfold pairIndicator
    split_ifs with hp
    · have hp0 : 0 < (n:ℝ) := by exact_mod_cast hp.1.pos
      have hh := one_div_le_one_div_of_le hp0 (show (n:ℝ) ≤ (n:ℝ)+2 by linarith)
      rw [mul_one, show 2/(n:ℝ) = 1/(n:ℝ)+1/(n:ℝ) by ring]
      exact add_le_add_left hh _
    · simp
  rw [doubled_reciprocal_abel ha hab] at ht
  unfold brunPrefix
  linarith only [ht,h]
end TwinBrunSieve.Certificate77
