import TwinJacobsthal.Pass134FineTail
import TwinJacobsthal.Pass132TopAnchor
import TwinJacobsthal.Pass129SeedBudgets

namespace TwinJacobsthal.Pass134
open Pass124 Pass128 Pass129 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 3000000

theorem real_selberg_dyadic {z x u v : ℝ} (hz : Real.exp 6000 ≤ z) (hu : 0 ≤ u)
    (hv : u ≤ v) (hmargin : u < 6000*(v-u)) (hx : z^v ≤ x)
    {bits : ℕ} (hb : 0 < bits) (hbits : 63/4+(bits:ℝ)*(694/1000) ≤ (32/11)*u) :
    (1/(selbergG2 (strictSievePrimes z) x:ℝ))/sieveV z ≤ 1/(1-1/(2^bits)) := by
  have hq := hz.trans (Nat.le_ceil z)
  have hq1 : 1 < (⌈z⌉₊:ℝ) := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hs := Pass131.ceiling_power_margin hz hu (sub_nonneg.mpr hv) hmargin
  rw [show u+(v-u)=v by ring] at hs
  have hb' : (1/(2^bits):ℝ)<1 := by
    apply (div_lt_one (by positivity)).mpr
    exact one_lt_pow₀ (by norm_num) hb.ne'
  have h := strict_seed_from_arithmetic hq1 hu (hs.trans_le hx) hb' (fine_dyadic_tail hq hu bits hbits)
  rwa [strict_primes_ceiling,sieveV_ceiling] at h

theorem real_seed_dyadic {z level u v : ℝ} (hz : Real.exp 6000 ≤ z) (hu : 0 < u)
    (hv : u ≤ v) (hmargin : u < 6000*(v-u)) (hl : z^(2*v) ≤ level)
    {bits : ℕ} (hb : 0 < bits) (hbits : 63/4+(bits:ℝ)*(694/1000) ≤ (32/11)*u) :
    ((strictSeed z level).upper.main:ℝ)/sieveV z ≤ 1/(1-1/(2^bits)) := by
  have hz1 : 1 < z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hz0 : 0 ≤ z := by linarith
  have hs : z^v ≤ Real.sqrt level := by
    apply (Real.le_sqrt (Real.rpow_nonneg hz0 _) ((Real.rpow_nonneg hz0 _).trans hl)).mpr
    rw [← Real.rpow_natCast,← Real.rpow_mul hz0,show v*(2:ℕ)=2*v by push_cast; ring]
    exact hl
  have hx : 1 < Real.sqrt level := (Real.one_lt_rpow hz1 (hu.trans_le hv)).trans_le hs
  have hf : (strictSeed z level).upper.main =
      1/selbergG2 (strictSievePrimes z) (Real.sqrt level) := by
    unfold strictSeed
    simp only [reindex,seed_upper_formula,Finset.sort_toFinset,if_pos hx]
  rw [hf]
  push_cast
  exact real_selberg_dyadic hz hu.le hv hmargin hs hb hbits

theorem upper_anchor_main {z level : ℝ} (hz : Real.exp 6000 ≤ z)
    (hl : z^(2911/125:ℝ) ≤ level) :
    ((strictSeed z level).upper.main:ℝ)/sieveV z ≤ 1+15000/(10^12) := by
  have h := real_seed_dyadic hz (by norm_num : (0:ℝ)<291/25)
    (by norm_num : (291/25:ℝ)≤2911/250) (by norm_num)
    (by convert hl using 2 <;> norm_num) (bits:=26) (by decide) (by norm_num)
  exact h.trans (by norm_num)

theorem high_child_main {z level : ℝ} (hz : Real.exp 6000 ≤ z) (hl : z^(29:ℝ) ≤ level) :
    ((strictSeed z level).upper.main:ℝ)/sieveV z ≤ 1+4/(10^12) := by
  have h := real_seed_dyadic hz (by norm_num : (0:ℝ)<1449/100)
    (by norm_num : (1449/100:ℝ)≤29/2) (by norm_num)
    (by convert hl using 2 <;> norm_num) (bits:=38) (by decide) (by norm_num)
  exact h.trans (by norm_num)

theorem upper_anchor_scaled {z level : ℝ} (hz : Real.exp 6000 ≤ z)
    (hl : z^(2911/125:ℝ) ≤ level) :
    scaledMain D z (strictSeed z level).upper.weights ≤ upper 23855 := by
  unfold scaledMain
  rw [strictSeed_upper_exact,Pass132.high_upper_anchor_example.2]
  exact (mul_le_mul_of_nonneg_left (upper_anchor_main hz hl) (Nat.cast_nonneg D)).trans
    (by norm_num [D])

theorem upper_anchor_grid {z : ℝ} (hz : Real.exp 6000 ≤ z) :
    scaledMain D z (strictSeed z (z^((23855:ℝ)/1024))).upper.weights ≤ upper 23855 := by
  apply upper_anchor_scaled hz
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (6000:ℝ)])
  norm_num

theorem selected_main_le_seed (cap : BudgetCap) (n : ℕ) (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) {z : ℝ} (hs : ps.toFinset = strictSievePrimes z) (level : ℝ) :
    scaledMain D z (iterate cap n ps hn h5 level).upper.weights ≤
      scaledMain D z (strictSeed z level).upper.weights := by
  have hm := iterate_upper_main_antitone cap ps hn h5 level (Nat.zero_le n)
  change (iterate cap n ps hn h5 level).upper.main ≤ (seed ps hn h5 level).upper.main at hm
  rw [seed_main_same_support ps hn h5 hs level] at hm
  have hw := (iterate cap n ps hn h5 level).upper.main_bound
  simp only [if_pos rfl,hs] at hw
  unfold scaledMain
  rw [strictSeed_upper_exact]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg D)
  apply div_le_div_of_nonneg_right _ (sieveV_pos z).le
  exact_mod_cast hw.trans hm

theorem upper_anchor_selected_grid (cap : BudgetCap) (n : ℕ) (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) {z : ℝ} (hs : ps.toFinset = strictSievePrimes z) (hz : Real.exp 6000 ≤ z) :
    scaledMain D z (iterate cap n ps hn h5 (z^((23855:ℝ)/1024))).upper.weights ≤ upper 23855 :=
  (selected_main_le_seed cap n ps hn h5 hs _).trans (upper_anchor_grid hz)

end
end TwinJacobsthal.Pass134
