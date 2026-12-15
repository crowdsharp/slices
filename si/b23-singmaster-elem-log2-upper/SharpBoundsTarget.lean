import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.IntervalCases

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for every `t ≥ 2`, the number of `(n, k)` with `n.choose k = t`
    is at most `C * log₂ t + 2` (elementary bound: `C = 2`). -/
def B23SingmasterElemLog2UpperBound (C : ℝ) : Prop :=
  ∀ t : ℕ, 2 ≤ t →
    (((Finset.Icc 0 t ×ˢ Finset.Icc 0 t).filter (fun p => Nat.choose p.1 p.2 = t)).card : ℝ) ≤
      C * (Real.log (t : ℝ) / Real.log 2) + 2

private theorem row_strict {k n m : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hnm : n < m) :
    Nat.choose n k < Nat.choose m k := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hstep : Nat.choose n (a+1) < Nat.choose (n+1) (a+1) := by
    rw [Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    have hp := Nat.choose_pos (show a ≤ n by omega)
    omega
  exact hstep.trans_le (Nat.choose_le_choose _ (by omega))

private theorem central_lower (k : ℕ) :
    19 ^ k ≤ 5 ^ k * Nat.centralBinom (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hsmall : k < 8
    · interval_cases k <;> decide
    · have hratio : (k + 2) * 19 ≤ 5 * (2 * (2 * (k + 1) + 1)) := by omega
      apply Nat.le_of_mul_le_mul_left _ (show 0 < k + 2 by omega)
      calc
        _ = ((k + 2) * 19) * 19 ^ k := by rw [pow_succ]; ring
        _ ≤ ((k + 2) * 19) * (5 ^ k * Nat.centralBinom (k + 1)) :=
          Nat.mul_le_mul_left _ ih
        _ ≤ (5 * (2 * (2 * (k + 1) + 1))) * (5 ^ k * Nat.centralBinom (k + 1)) :=
          Nat.mul_le_mul_right _ hratio
        _ = 5 ^ (k + 1) * ((2 * (2 * (k + 1) + 1)) * Nat.centralBinom (k + 1)) := by
          rw [pow_succ]
          ring
        _ = (k + 2) * (5 ^ (k + 1) * Nat.centralBinom (k + 2)) := by
          rw [← Nat.succ_mul_centralBinom_succ (k + 1)]
          ring

private theorem log_base_compare :
    2 * Real.log 2 ≤ (26 / 25 : ℝ) * Real.log (19 / 5 : ℝ) := by
  have hsplit : Real.log (19 / 5 : ℝ) = Real.log 2 + Real.log (19 / 10 : ℝ) := by
    rw [show (19 / 5 : ℝ) = 2 * (19 / 10) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  have hl := Real.sum_range_le_log_div (by norm_num : (0 : ℝ) ≤ 9 / 29)
    (by norm_num : (9 / 29 : ℝ) < 1) 4
  rw [show (1 + (9 / 29 : ℝ)) / (1 - 9 / 29) = 19 / 10 by norm_num] at hl
  norm_num [Finset.sum_range_succ] at hl
  rw [hsplit]
  linarith only [hl, Real.log_two_lt_d9]

theorem target_bound : B23SingmasterElemLog2UpperBound (26 / 25 : ℝ) := by
  intro t ht
  let S := (Finset.Icc 0 t ×ˢ Finset.Icc 0 t).filter (fun p => Nat.choose p.1 p.2 = t)
  let encode : ℕ × ℕ → ℕ × Bool := fun p =>
    (min p.2 (p.1-p.2), decide (2*p.2 ≤ p.1))
  have htR : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have hd : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 < Real.log (19 / 5 : ℝ) := Real.log_pos (by norm_num)
  let L := Real.log (t : ℝ) / Real.log (19 / 5 : ℝ)
  have hL : 0 ≤ L := div_nonneg (Real.log_nonneg htR) hB.le
  let T := Finset.Icc 1 (⌊L⌋₊ + 1) ×ˢ (Finset.univ : Finset Bool)
  have member (p : ℕ × ℕ) (hp : p ∈ S) :
      0 < (encode p).1 ∧ 2*(encode p).1 ≤ p.1 ∧ Nat.choose p.1 (encode p).1 = t := by
    have he := (Finset.mem_filter.mp (show p ∈ S from hp)).2
    have hk : p.2 ≤ p.1 := by
      by_contra! hb
      rw [Nat.choose_eq_zero_of_lt hb] at he
      omega
    have hn : p.2 ≠ 0 := by intro h; rw [h, Nat.choose_zero_right] at he; omega
    have hne : p.2 ≠ p.1 := by intro h; rw [h, Nat.choose_self] at he; omega
    by_cases hs : 2*p.2 ≤ p.1
    · have hm : p.2 ≤ p.1-p.2 := by omega
      simpa only [encode, min_eq_left hm] using And.intro (Nat.pos_of_ne_zero hn) (And.intro hs he)
    · have hm : p.1-p.2 ≤ p.2 := by omega
      simp only [encode, min_eq_right hm]
      exact ⟨by omega, by omega, (Nat.choose_symm hk).trans he⟩
  have hmap : Set.MapsTo encode (S : Set _) (T : Set _) := by
    intro p hp
    let k := (encode p).1
    obtain ⟨hk, hside, hchoose⟩ := member p hp
    change 0 < k at hk
    change 2 * k ≤ p.1 at hside
    change Nat.choose p.1 k = t at hchoose
    have hcb : Nat.centralBinom k ≤ t :=
      (Nat.choose_le_choose k hside).trans_eq hchoose
    have hshift : k - 1 + 1 = k := by omega
    have hnat : 19 ^ (k - 1) ≤ 5 ^ (k - 1) * Nat.centralBinom k := by
      simpa only [hshift] using central_lower (k - 1)
    have hreal : (19 : ℝ) ^ (k - 1) ≤ (5 : ℝ) ^ (k - 1) * (Nat.centralBinom k : ℝ) := by
      exact_mod_cast hnat
    have hpow : (19 / 5 : ℝ) ^ (k - 1) ≤ (t : ℝ) := by
      rw [div_pow]
      apply (div_le_iff₀ (by positivity : 0 < (5 : ℝ) ^ (k - 1))).2
      rw [mul_comm]
      apply hreal.trans
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcb) (by positivity)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hfloor : k - 1 ≤ ⌊L⌋₊ :=
      Nat.le_floor ((le_div_iff₀ hB).2 hlog)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hk, by change k ≤ ⌊L⌋₊ + 1; omega⟩, Finset.mem_univ _⟩
  have hinj : (S : Set _).InjOn encode := by
    rintro ⟨n,k⟩ ha ⟨m,l⟩ hb he
    have hleft := congrArg Prod.fst he
    have hright := congrArg Prod.snd he
    rcases member (n,k) ha with ⟨hpos,hside,hcoeff⟩
    rcases member (m,l) hb with ⟨hpos',hside',hcoeff'⟩
    change Nat.choose n (encode (n,k)).1 = t at hcoeff
    change Nat.choose m (encode (m,l)).1 = t at hcoeff'
    have hn : n=m := by
      rcases lt_trichotomy n m with hn | hn | hn
      · have h := row_strict hpos (show (encode (n,k)).1 ≤ n by omega) hn
        rw [hleft, hcoeff'] at h
        rw [hleft] at hcoeff
        omega
      · exact hn
      · have h := row_strict hpos
          (show (encode (n,k)).1 ≤ m by rw [hleft]; omega) hn
        rw [hcoeff, hleft] at h
        omega
    subst m
    have horient : (2*k ≤ n) ↔ (2*l ≤ n) := decide_eq_decide.mp hright
    refine Prod.ext ?_ ?_
    · rfl
    change k=l
    by_cases hk : 2*k ≤ n
    · have hl := horient.mp hk
      simpa only [encode, min_eq_left (show k ≤ n-k by omega),
        min_eq_left (show l ≤ n-l by omega)] using hleft
    · have hl : ¬ 2*l ≤ n := fun h => hk (horient.mpr h)
      have hn₀ : k ≤ n := by
        by_contra! h
        simp [encode, show n-k=0 by omega] at hpos
      have hn₁ : l ≤ n := by
        by_contra! h
        simp [encode, show n-l=0 by omega] at hpos'
      have hc : n-k = n-l := by
        simpa only [encode, min_eq_right (show n-k ≤ k by omega),
          min_eq_right (show n-l ≤ l by omega)] using hleft
      omega
  have hc : S.card ≤ 2 * (⌊L⌋₊ + 1) := by
    have h := Finset.card_le_card_of_injOn encode hmap hinj
    simpa [T, Finset.card_product, Nat.card_Icc, Nat.mul_comm] using h
  have hreal : (S.card : ℝ) ≤ 2 * ((⌊L⌋₊ : ℝ) + 1) := by exact_mod_cast hc
  have hf := Nat.floor_le hL
  have hcoef : (2 : ℝ) / Real.log (19 / 5 : ℝ) ≤ (26 / 25 : ℝ) / Real.log 2 :=
    (div_le_div_iff₀ hB hd).2 log_base_compare
  have hscale := mul_le_mul_of_nonneg_right hcoef (Real.log_nonneg htR)
  change (S.card : ℝ) ≤ _
  calc
    _ ≤ 2 * (L + 1) := by linarith
    _ = (2 / Real.log (19 / 5 : ℝ)) * Real.log (t : ℝ) + 2 := by
      dsimp [L]
      ring
    _ ≤ _ := by convert add_le_add_right hscale 2 using 1 <;> ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
