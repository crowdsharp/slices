import Subcubic.GreavesLogProof
import Subcubic.PrimeVariationAbel
import Subcubic.Wheel210ReciprocalCorrection

/-! Prime estimates used by the unit-factor quotient sieve. The two-sided
cumulative estimate is an explicit analytic hypothesis, not an axiom. -/
namespace Subcubic
namespace Wheel210
open Oppermann
open scoped BigOperators

/-- A two-sided cumulative estimate gives the required interval error. -/
theorem reciprocal_interval_of_prefix {z V C : ℝ} (hz : 1 < z) (hV : 0 ≤ V)
    (hprefix : ∀ t : ℝ, z ≤ t →
      |VariationAbel.primeReciprocalPrefix t - Real.log (Real.log t) - C| ≤
        V / (2 * (Real.log t)^3))
    {a b : ℝ} (hza : z ≤ a) (hab : a < b) :
    (∑ p ∈ primeWindow a b, 1/(p : ℝ)) ≤
      Real.log (Real.log b) - Real.log (Real.log a) + V/(Real.log a)^3 := by
  have ha := hz.trans_le hza
  have hea := hprefix a hza
  have heb := VariationAbel.prime_prefix_uniform_error ha hV hab.le
    (hprefix b (hza.trans hab.le))
  rw [← VariationAbel.primeReciprocalPrefix_sub (by linarith : 0 ≤ a) hab.le]
  have h1 := (abs_le.mp hea).1
  have h2 := (abs_le.mp heb).2
  have he : 2 * (V / (2 * (Real.log a)^3)) = V/(Real.log a)^3 := by ring
  linarith

noncomputable def unitLogWeight (W c t : ℝ) : ℝ := Real.log W - Real.log t + c

noncomputable def unitLogPrimeBudget (W z c V : ℝ) : ℝ :=
  (Real.log W+c)*(Real.log (Real.log W)-Real.log (Real.log z)) -
    Real.log W+Real.log z + V/(Real.log z)^3*unitLogWeight W c z

theorem unitLogWeight_pos {W c t : ℝ} (ht : 0 < t) (htW : t ≤ W) (hc : 0 < c) :
    0 < unitLogWeight W c t := by
  have := Real.log_le_log ht htW
  unfold unitLogWeight
  linarith

theorem unitLogWeight_integral {W z : ℝ} (hz : 1 < z) (hzW : z ≤ W) (c : ℝ) :
    (∫ t in z..W, unitLogWeight W c t/(t*Real.log t)) =
      (Real.log W+c)*(Real.log (Real.log W)-Real.log (Real.log z)) -
        Real.log W+Real.log z := by
  have ht (t : ℝ) (h : t ∈ Set.Icc z W) : 1 < t := hz.trans_le h.1
  have hcLog : ContinuousOn Real.log (Set.Icc z W) :=
    fun t h => (Real.continuousAt_log (by linarith [ht t h] : t ≠ 0)).continuousWithinAt
  have hc : ContinuousOn (fun t => unitLogWeight W c t/(t*Real.log t)) (Set.Icc z W) :=
    ((continuousOn_const.sub hcLog).add continuousOn_const).div
      (continuousOn_id.mul hcLog) (fun t h => mul_ne_zero (by linarith [ht t h])
        (Real.log_pos (ht t h)).ne')
  have hd : ∀ t ∈ Set.uIcc z W, HasDerivAt
      (fun t => (Real.log W+c)*Real.log (Real.log t)-Real.log t)
      (unitLogWeight W c t/(t*Real.log t)) t := by
    intro t h
    rw [Set.uIcc_of_le hzW] at h
    have ht0 : t ≠ 0 := by linarith [ht t h]
    have hL := (Real.log_pos (ht t h)).ne'
    convert ((hasDerivAt_logLog (ht t h)).const_mul (Real.log W+c)).sub
      (Real.hasDerivAt_log ht0) using 1
    unfold unitLogWeight logDensity
    field_simp
    <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hzW)]
  ring

theorem unit_log_prime_half_open {z W c V : ℝ}
    (hz : 1 < z) (hzW : z < W) (hc : 0 < c) (hV : 0 ≤ V)
    (hprime : ∀ a b : ℝ, z ≤ a → a < b →
      (∑ p ∈ primeWindow a b, 1/(p : ℝ)) ≤
        Real.log (Real.log b)-Real.log (Real.log a)+V/(Real.log a)^3) :
    (∑ p ∈ primeWindow z W, unitLogWeight W c p/p) ≤ unitLogPrimeBudget W z c V := by
  have h := greaves_log_input z W (V/(Real.log z)^3) (unitLogWeight W c)
    (fun t => -t⁻¹) hz hzW (div_nonneg hV (pow_nonneg (Real.log_pos hz).le 3)) (by
      intro a b hza hab _
      have he : V/(Real.log a)^3 ≤ V/(Real.log z)^3 :=
        div_le_div_of_nonneg_left hV (pow_pos (Real.log_pos hz) 3)
          (pow_le_pow_left₀ (Real.log_pos hz).le (Real.log_le_log (by linarith) hza) 3)
      exact (hprime a b hza hab).trans (add_le_add_left he _))
    (fun t ht => unitLogWeight_pos (by linarith [ht.1]) ht.2 hc) (by
      intro t ht u hu htu
      have := Real.log_le_log (by linarith [ht.1] : 0 < t) htu
      unfold unitLogWeight
      linarith) (by
      intro t ht
      exact
        ((Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0)).const_sub (Real.log W)).add_const c)
    ((continuousOn_id.inv₀ (fun t ht => by change t ≠ 0; linarith [ht.1])).neg)
  simp only [logDensity, one_div_mul_eq_div, mul_one_div] at h
  rw [unitLogWeight_integral hz hzW.le] at h
  exact h

theorem unitLogPrimeBudget_continuousAt {W : ℝ} (hW : 1 < W) (z c V : ℝ) :
    ContinuousAt (fun Y => unitLogPrimeBudget Y z c V) W := by
  have hc : ContinuousAt Real.log W := Real.continuousAt_log (by linarith)
  have hcc := hc.log (Real.log_pos hW).ne'
  exact (((((hc.add continuousAt_const).mul (hcc.sub continuousAt_const)).sub hc).add
    continuousAt_const).add (continuousAt_const.mul ((hc.sub continuousAt_const).add continuousAt_const)))

/-- Includes a prime exactly at the upper endpoint, by a right limit. -/
theorem unit_log_prime_closed {z W c V : ℝ}
    (hz : 1 < z) (hzW : z ≤ W) (hc : 0 < c) (hV : 0 ≤ V)
    (hprime : ∀ a b : ℝ, z ≤ a → a < b →
      (∑ p ∈ primeWindow a b, 1/(p : ℝ)) ≤
        Real.log (Real.log b)-Real.log (Real.log a)+V/(Real.log a)^3) :
    (∑ p ∈ largePrimes W z, unitLogWeight W c p/p) ≤ unitLogPrimeBudget W z c V := by
  have hW0 : 0 ≤ W := by linarith
  have hb : ∀ Y, W < Y →
      (∑ p ∈ largePrimes W z, unitLogWeight W c p/p) ≤ unitLogPrimeBudget Y z c V := by
    intro Y hWY
    have hsub : largePrimes W z ⊆ primeWindow z Y := by
      intro p hp
      obtain ⟨hpp,hpz,hpW⟩ := (mem_largePrimes hW0).mp hp
      exact mem_primeWindow.mpr ⟨hpp,hpz,hpW.trans_lt hWY⟩
    apply le_trans _ (unit_log_prime_half_open hz (hzW.trans_lt hWY) hc hV hprime)
    calc
      _ ≤ ∑ p ∈ largePrimes W z, unitLogWeight Y c p/p := by
        apply Finset.sum_le_sum
        intro p hp
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
        have := Real.log_le_log (by linarith : 0 < W) hWY.le
        unfold unitLogWeight
        linarith
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro p hp _
        have hh := mem_primeWindow.mp hp
        exact div_nonneg (unitLogWeight_pos (by exact_mod_cast hh.1.pos) hh.2.2.le hc).le
          (Nat.cast_nonneg p)
  have htend := (unitLogPrimeBudget_continuousAt (by linarith : 1 < W) z c V).tendsto.mono_left
    (show nhdsWithin W (Set.Ioi W) ≤ nhds W from nhdsWithin_le_nhds)
  exact ge_of_tendsto (x := nhdsWithin W (Set.Ioi W)) htend
    (Filter.eventually_of_mem self_mem_nhdsWithin hb)

theorem reciprocal_prime_closed {z W V : ℝ} (hz : 1 < z) (hzW : z ≤ W)
    (hprime : ∀ b : ℝ, z < b → (∑ p ∈ primeWindow z b, 1/(p : ℝ)) ≤
      Real.log (Real.log b)-Real.log (Real.log z)+V/(Real.log z)^3) :
    (∑ p ∈ largePrimes W z, 1/(p : ℝ)) ≤
      Real.log (Real.log W)-Real.log (Real.log z)+V/(Real.log z)^3 := by
  have hb : ∀ Y, W < Y → (∑ p ∈ largePrimes W z, 1/(p : ℝ)) ≤
      Real.log (Real.log Y)-Real.log (Real.log z)+V/(Real.log z)^3 := by
    intro Y hWY
    apply le_trans _ (hprime Y (hzW.trans_lt hWY))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hpp,hpz,hpW⟩ := (mem_largePrimes (by linarith : 0 ≤ W)).mp hp
      exact mem_primeWindow.mpr ⟨hpp,hpz,hpW.trans_lt hWY⟩
    · intro p _ _
      positivity
  have hc : ContinuousAt (fun Y => Real.log (Real.log Y)-Real.log (Real.log z)+
      V/(Real.log z)^3) W :=
    (((Real.continuousAt_log (by linarith : W ≠ 0)).log
      (Real.log_pos (hz.trans_le hzW)).ne').sub continuousAt_const).add continuousAt_const
  exact ge_of_tendsto (x := nhdsWithin W (Set.Ioi W))
    (hc.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem self_mem_nhdsWithin hb)

theorem loglog_difference_le {a W : ℝ} (ha : 1 < a) (haW : a ≤ W) :
    Real.log (Real.log W)-Real.log (Real.log a) ≤
      (Real.log W-Real.log a)/Real.log a := by
  have hla := Real.log_pos ha
  have hlW := Real.log_pos (ha.trans_le haW)
  have h := Real.log_le_sub_one_of_pos (div_pos hlW hla)
  rw [Real.log_div hlW.ne' hla.ne'] at h
  convert h using 1 <;> field_simp <;> ring

/-- The exceptional short tail is contained in [max(z,W/200),W]. -/
theorem split_tail_reciprocal_bound {z W V : ℝ}
    (hz : 1 < z) (hzW : z ≤ W)
    (hprime : ∀ a b : ℝ, z ≤ a → a < b →
      (∑ p ∈ primeWindow a b, 1/(p : ℝ)) ≤
        Real.log (Real.log b)-Real.log (Real.log a)+V/(Real.log a)^3) :
    (∑ p ∈ (largePrimes W z).filter (fun p : ℕ => W/200 < (p : ℝ)), 1/(p : ℝ)) ≤
      Real.log 200/Real.log (max z (W/200)) + V/(Real.log (max z (W/200)))^3 := by
  classical
  let a := max z (W/200)
  have hza : z ≤ a := le_max_left _ _
  have ha : 1 < a := hz.trans_le hza
  have haW : a ≤ W := max_le hzW (by linarith : W/200 ≤ W)
  have hsub : (largePrimes W z).filter (fun p : ℕ => W/200 < (p : ℝ)) ⊆ largePrimes W a := by
    intro p hp
    obtain ⟨hm, ht⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp,hpz,hpW⟩ := (mem_largePrimes (by linarith : 0 ≤ W)).mp hm
    exact (mem_largePrimes (by linarith : 0 ≤ W)).mpr ⟨hpp,max_le hpz ht.le,hpW⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun p : ℕ => 1/(p : ℝ)) (by intros; positivity)
  have hp := reciprocal_prime_closed ha haW (fun b hab => hprime a b hza hab)
  have hlog : Real.log W-Real.log a ≤ Real.log 200 := by
    have hquot : W/a ≤ 200 := (div_le_iff₀ (by linarith : 0 < a)).mpr
      (by have := le_max_right z (W/200); dsimp [a]; linarith)
    have h := Real.log_le_log (div_pos (by linarith : 0 < W) (by linarith : 0 < a)) hquot
    rwa [Real.log_div (by linarith : W ≠ 0) (by linarith : a ≠ 0)] at h
  exact hs.trans (hp.trans (add_le_add_right
    ((loglog_difference_le ha haW).trans
      (div_le_div_of_nonneg_right hlog (Real.log_pos ha).le)) _))

end Wheel210
end Subcubic
