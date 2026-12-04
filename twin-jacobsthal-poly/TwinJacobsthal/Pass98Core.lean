import TwinJacobsthal.Pass97Signed
import TwinJacobsthal.Pass96VFastSteps

open scoped BigOperators
open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP
namespace TwinJacobsthal.Pass98Core
noncomputable section

private def bits (n : ℕ) : ℕ :=
  if n < 8 then 3 else if n < 16 then 4 else if n < 32 then 5 else if n < 64 then 6 else if n < 128 then 7 else if n < 256 then 8 else if n < 512 then 9 else if n < 1024 then 10 else n.log2+1

private theorem bits_bound (p : ℕ) : p ≤ 2 ^ bits p := by
  unfold bits
  split_ifs <;> first | exact Nat.lt_log2_self.le | norm_num <;> omega

private def tab : ℕ → ℚ
  | 0 => 0
  | n+1 => tab n + if 5 ≤ n ∧ n.Prime then (2:ℚ)*(bits n)/n else 0

private def budget : ℕ → ℕ
  | 0 => 0
  | n+1 => budget n + if 5 ≤ n ∧ n.Prime then 20000*bits n/n+1 else 0

private theorem tab_upper (n : ℕ) : tab n ≤ (budget n : ℚ)/10000 := by
  induction n with
  | zero => norm_num [tab,budget]
  | succ n ih =>
    rw [tab,budget]
    split_ifs with hp
    · have hn : 0<n := by omega
      let m := 20000*bits n
      have h : m ≤ (m/n+1)*n := by
        have h1 := Nat.div_add_mod m n
        have h2 := Nat.mod_lt m hn
        nlinarith
      have h' : (20000:ℚ)*(bits n) ≤ ((m/n+1:ℕ):ℚ)*n := by exact_mod_cast h
      have hn' : (0:ℚ)<n := by exact_mod_cast hn
      have hh : 2*(bits n:ℚ)/n ≤ ((m/n+1:ℕ):ℚ)/10000 := by
        apply (div_le_iff₀ hn').mpr
        linarith only [h']
      dsimp [m] at hh
      rw [Nat.cast_add]
      linarith only [ih,hh]
    · simpa using ih

private theorem tab_eq (n : ℕ) : tab n = ∑ p ∈ roughPrimes n, (2:ℚ)*(bits p)/p := by
  simp only [roughPrimes,Finset.sum_filter]
  induction n with
  | zero => simp [tab]
  | succ n ih => rw [tab, Finset.sum_range_succ, ih]

private theorem mass_cell {a b q k : ℕ} (ha : 32 ≤ a) (hl : a ≤ q) (hu : q ≤ b)
    (hk : 2^k ≤ a)
    (hc : tab b ≤
      (2-20/((a:ℚ)-7))*k) :
    (∑ p ∈ roughPrimes q, 2*Real.log p/p) ≤ (2-20/((q:ℝ)-7))*Real.log q := by
  have haR : (32:ℝ) ≤ a := by exact_mod_cast ha
  have hqR : (a:ℝ) ≤ q := by exact_mod_cast hl
  have hsub : roughPrimes q ⊆ roughPrimes b := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_roughPrimes.mp hp
    exact mem_roughPrimes.mpr ⟨lt_of_lt_of_le h hu,h'⟩
  have hmass : (∑ p ∈ roughPrimes b, (2:ℝ)*(bits p)/p) ≤
      (2-20/((a:ℝ)-7))*k := by
    rw [tab_eq] at hc
    have h := (Rat.cast_le (K:=ℝ)).mpr hc
    push_cast at h
    simpa only [Nat.cast_add,Nat.cast_one] using h
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : (∑ p ∈ roughPrimes q, 2*Real.log p/p) ≤
      (∑ p ∈ roughPrimes b, (2:ℝ)*(bits p)/p)*Real.log 2 := by
    rw [Finset.sum_mul]
    apply le_trans (Finset.sum_le_sum (g:=fun p : ℕ => 2*(bits p)/p*Real.log 2) _)
    · apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p _ _
      positivity
    · intro p hp
      have h5 := (mem_roughPrimes.mp hp).2.1
      have hpos : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
      have hpow : (p:ℝ) ≤ (2:ℝ)^(bits p) := by exact_mod_cast (bits_bound p)
      have hh := Real.log_le_log hpos hpow
      rw [Real.log_pow] at hh
      have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2/(p:ℝ) by positivity)
      convert h using 1 <;> ring
  have hlpow : (2:ℝ)^k ≤ q := by exact_mod_cast hk.trans hl
  have hL := Real.log_le_log (by positivity) hlpow
  rw [Real.log_pow] at hL
  have hd : 20/((q:ℝ)-7) ≤ 20/((a:ℝ)-7) := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hfac : 0 ≤ 2-20/((a:ℝ)-7) := sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith))
  calc
    _ ≤ _ := hbound
    _ ≤ ((2-20/((a:ℝ)-7))*k)*Real.log 2 := mul_le_mul_of_nonneg_right hmass hlog.le
    _ = _ := mul_assoc _ _ _
    _ ≤ (2-20/((a:ℝ)-7))*Real.log q := mul_le_mul_of_nonneg_left hL hfac
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by linarith))

set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def localBudget (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => localBudget a k + if Pass96.eligible (a+k) then 20000*bits (a+k)/(a+k)+1 else 0

private theorem budget_add (a k : ℕ) : budget (a+k) = budget a + localBudget a k := by
  induction k with
  | zero => simp [localBudget]
  | succ k ih =>
    rw [Nat.add_succ,budget,ih,localBudget,Nat.add_assoc]
    simp only [Pass96.eligible_iff,and_comm]

private theorem budget41 : budget 41 = 59414 := by
  have step : localBudget 0 41 = 59414 := by decide +kernel
  have e := budget_add 0 41
  rw [step, show budget 0 = 0 by rfl] at e
  exact e

private theorem budget59 : budget 59 = 69951 := by
  have step : localBudget 41 18 = 10537 := by decide +kernel
  have e := budget_add 41 18
  rw [step, budget41] at e
  exact e

private theorem budget79 : budget 79 = 79933 := by
  have step : localBudget 59 20 = 9982 := by decide +kernel
  have e := budget_add 59 20
  rw [step, budget59] at e
  exact e

private theorem budget127 : budget 127 = 92991 := by
  have step : localBudget 79 48 = 13058 := by decide +kernel
  have e := budget_add 79 48
  rw [step, budget79] at e
  exact e

private theorem budget173 : budget 173 = 102731 := by
  have step : localBudget 127 46 = 9740 := by decide +kernel
  have e := budget_add 127 46
  rw [step, budget127] at e
  exact e

private theorem budget221 : budget 221 = 109479 := by
  have step : localBudget 173 48 = 6748 := by decide +kernel
  have e := budget_add 173 48
  rw [step, budget173] at e
  exact e

private theorem budget269 : budget 269 = 115646 := by
  have step : localBudget 221 48 = 6167 := by decide +kernel
  have e := budget_add 221 48
  rw [step, budget221] at e
  exact e

private theorem budget317 : budget 317 = 121266 := by
  have step : localBudget 269 48 = 5620 := by decide +kernel
  have e := budget_add 269 48
  rw [step, budget269] at e
  exact e

private theorem budget365 : budget 365 = 124960 := by
  have step : localBudget 317 48 = 3694 := by decide +kernel
  have e := budget_add 317 48
  rw [step, budget317] at e
  exact e

private theorem budget413 : budget 413 = 128686 := by
  have step : localBudget 365 48 = 3726 := by decide +kernel
  have e := budget_add 365 48
  rw [step, budget365] at e
  exact e

private theorem budget457 : budget 457 = 131597 := by
  have step : localBudget 413 44 = 2911 := by decide +kernel
  have e := budget_add 413 44
  rw [step, budget413] at e
  exact e

private theorem budget505 : budget 505 = 134989 := by
  have step : localBudget 457 48 = 3392 := by decide +kernel
  have e := budget_add 457 48
  rw [step, budget457] at e
  exact e

private theorem budget553 : budget 553 = 136846 := by
  have step : localBudget 505 48 = 1857 := by decide +kernel
  have e := budget_add 505 48
  rw [step, budget505] at e
  exact e

private theorem budget601 : budget 601 = 139625 := by
  have step : localBudget 553 48 = 2779 := by decide +kernel
  have e := budget_add 553 48
  rw [step, budget553] at e
  exact e

private theorem budget649 : budget 649 = 142516 := by
  have step : localBudget 601 48 = 2891 := by decide +kernel
  have e := budget_add 601 48
  rw [step, budget601] at e
  exact e

private theorem budget697 : budget 697 = 144607 := by
  have step : localBudget 649 48 = 2091 := by decide +kernel
  have e := budget_add 649 48
  rw [step, budget649] at e
  exact e

private theorem budget745 : budget 745 = 146545 := by
  have step : localBudget 697 48 = 1938 := by decide +kernel
  have e := budget_add 697 48
  rw [step, budget697] at e
  exact e

private theorem budget793 : budget 793 = 148115 := by
  have step : localBudget 745 48 = 1570 := by decide +kernel
  have e := budget_add 745 48
  rw [step, budget745] at e
  exact e

private theorem budget841 : budget 841 = 150072 := by
  have step : localBudget 793 48 = 1957 := by decide +kernel
  have e := budget_add 793 48
  rw [step, budget793] at e
  exact e

private theorem budget889 : budget 889 = 151916 := by
  have step : localBudget 841 48 = 1844 := by decide +kernel
  have e := budget_add 841 48
  rw [step, budget841] at e
  exact e

private theorem budget937 : budget 937 = 152791 := by
  have step : localBudget 889 48 = 875 := by decide +kernel
  have e := budget_add 889 48
  rw [step, budget889] at e
  exact e

private theorem budget985 : budget 985 = 154462 := by
  have step : localBudget 937 48 = 1671 := by decide +kernel
  have e := budget_add 937 48
  rw [step, budget937] at e
  exact e

private theorem budget1024 : budget 1024 = 155655 := by
  have step : localBudget 985 39 = 1193 := by decide +kernel
  have e := budget_add 985 39
  rw [step, budget985] at e
  exact e

theorem small_mass {q : ℕ} (hq : 32 ≤ q) (hsmall : q ≤ 1024) :
    (∑ p ∈ roughPrimes q, 2*Real.log p/p) ≤ (2-20/((q:ℝ)-7))*Real.log q := by
  by_cases h41 : q ≤ 41
  · exact mass_cell (a:=32) (b:=41) (k:=5) (by decide) (by omega) (by omega) (by decide) ((tab_upper _).trans (by rw [budget41]; decide +kernel))
  by_cases h59 : q ≤ 59
  · exact mass_cell (a:=42) (b:=59) (k:=5) (by decide) (by omega) (by omega) (by decide) ((tab_upper _).trans (by rw [budget59]; decide +kernel))
  by_cases h79 : q ≤ 79
  · exact mass_cell (a:=60) (b:=79) (k:=5) (by decide) (by omega) (by omega) (by decide) ((tab_upper _).trans (by rw [budget79]; decide +kernel))
  by_cases h173 : q ≤ 173
  · exact mass_cell (a:=80) (b:=173) (k:=6) (by decide) (by omega) (by omega) (by decide) ((tab_upper _).trans (by rw [budget173]; decide +kernel))
  by_cases h457 : q ≤ 457
  · exact mass_cell (a:=174) (b:=457) (k:=7) (by decide) (by omega) (by omega) (by decide) ((tab_upper _).trans (by rw [budget457]; decide +kernel))
  exact mass_cell (a:=458) (b:=1024) (k:=8) (by decide) (by omega) (by omega) (by decide) ((tab_upper _).trans (by rw [budget1024]; decide +kernel))

theorem signed_lower {q : ℕ} {X : ℝ} (hq : 32 ≤ q)
    (hlo : 1 ≤ X) (hhi : X ≤ 5) :
    let W := (q:ℝ)^X
    let B := roughPrimes (⌊W⌋₊+1) \ roughPrimes q
    1-2/X ≤ LogDP.sieveDensity (roughPrimes q) *
      ∑ D ∈ B.powerset.filter (fun D => D.card < 5),
        (-1 : ℝ)^D.card*(∏ p ∈ D, jWeight p)*J0Inclusive (W/(primeProduct D : ℝ)) := by
  by_cases hlarge : 1024 ≤ q
  · exact Pass97.signed_lower hlarge hlo hhi
  dsimp only
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hW : (q:ℝ) ≤ (q:ℝ)^X := by
    simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by linarith : (1:ℝ) ≤ X)
  have hcut : (q:ℝ)^X ≤ (q:ℝ)^5 := by
    simpa only [← Real.rpow_natCast] using (Real.rpow_le_rpow_of_exponent_le hq1 hhi)

  have hq0 : (0:ℝ)<q := by linarith
  have hX : 0<X := by linarith
  have hlog : 0 < Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hprod := mul_pos hX hlog
  have hqR : (32:ℝ) ≤ q := by exact_mod_cast hq
  have hd : 0 < (q:ℝ)-7 := by linarith
  have he := (abs_le.mp (Pass97.rough_overlap (by omega : 8 ≤ q) hW hcut)).2
  have hm := (Pass96.normalizedJ_log_tail (roughPrimes q)
    (fun p hp => by have := (mem_roughPrimes.mp hp).2.1; omega)
    _ (Real.rpow_pos_of_pos hq0 X)).trans (small_mass hq (by omega))
  rw [Real.log_rpow hq0] at hm
  have hh := mul_le_mul_of_nonneg_right he hprod.le
  have hc : (4/((q:ℝ)-7))*(X*Real.log q) ≤ (20/((q:ℝ)-7))*Real.log q := by
    have hh := mul_le_mul_of_nonneg_left hhi (show 0 ≤ 4/((q:ℝ)-7) by positivity)
    have hl := mul_le_mul_of_nonneg_right hh hlog.le
    convert hl using 1 <;> ring
  apply le_of_mul_le_mul_right _ hprod
  have hx : 2/X*(X*Real.log q) = 2*Real.log q := by field_simp; ring
  linarith only [hm,hh,hc,hx]

end
end TwinJacobsthal.Pass98Core
