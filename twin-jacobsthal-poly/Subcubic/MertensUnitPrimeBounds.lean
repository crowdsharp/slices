import Subcubic.MertensReciprocalBounds
import Subcubic.Wheel210UnitPrimeBounds

/-! Constant-error prime estimates for the E0=1 wheel route. These use the
existing partial-Mertens interface rather than a shrinking or two-sided input. -/
namespace Subcubic
namespace Wheel210
open Oppermann
open scoped BigOperators

noncomputable def mertensUnitLogBudget (W z c ε : ℝ) : ℝ :=
  (Real.log W+c)*(Real.log (Real.log W)-Real.log (Real.log z)) -
    Real.log W+Real.log z+ε*unitLogWeight W c z

theorem mertens_unit_log_prime_half_open {ε W z c : ℝ}
    (hmertens : PartialMertensInput 100000 ε) (hε : 0 ≤ ε)
    (hz : 100000 ≤ z) (hzW : z < W) (hc : 0 < c) :
    (∑ p ∈ primeWindow z W, unitLogWeight W c p/p) ≤ mertensUnitLogBudget W z c ε := by
  have h := mertens_nonnegative_weighted_prime_bound hmertens hε hz
    (by linarith : 3 ≤ z) hzW
    (fun t ht => (unitLogWeight_pos (by linarith [ht.1]) ht.2 hc).le) (by
      intro t ht u hu htu
      have := Real.log_le_log (by linarith [ht.1] : 0 < t) htu
      unfold unitLogWeight
      linarith) (by
      intro t ht
      exact
        ((Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0)).const_sub (Real.log W)).add_const c)
    ((continuousOn_id.inv₀ (fun t ht => by change t ≠ 0; linarith [ht.1])).neg)
  rw [unitLogWeight_integral (by linarith : 1 < z) hzW.le] at h
  exact h

theorem mertensUnitLogBudget_continuousAt {W : ℝ} (hW : 1 < W) (z c ε : ℝ) :
    ContinuousAt (fun Y => mertensUnitLogBudget Y z c ε) W := by
  have hc : ContinuousAt Real.log W := Real.continuousAt_log (by linarith)
  have hcc := hc.log (Real.log_pos hW).ne'
  exact (((((hc.add continuousAt_const).mul (hcc.sub continuousAt_const)).sub hc).add
    continuousAt_const).add (continuousAt_const.mul ((hc.sub continuousAt_const).add continuousAt_const)))

theorem mertens_unit_log_prime_closed {ε W z c : ℝ}
    (hmertens : PartialMertensInput 100000 ε) (hε : 0 ≤ ε)
    (hz : 100000 ≤ z) (hzW : z ≤ W) (hc : 0 < c) :
    (∑ p ∈ largePrimes W z, unitLogWeight W c p/p) ≤ mertensUnitLogBudget W z c ε := by
  have hW0 : 0 ≤ W := by linarith
  have hb : ∀ Y, W < Y →
      (∑ p ∈ largePrimes W z, unitLogWeight W c p/p) ≤ mertensUnitLogBudget Y z c ε := by
    intro Y hWY
    have hsub : largePrimes W z ⊆ primeWindow z Y := by
      intro p hp
      obtain ⟨hpp,hpz,hpW⟩ := (mem_largePrimes hW0).mp hp
      exact mem_primeWindow.mpr ⟨hpp,hpz,hpW.trans_lt hWY⟩
    apply le_trans _ (mertens_unit_log_prime_half_open hmertens hε hz (hzW.trans_lt hWY) hc)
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
  have htend := (mertensUnitLogBudget_continuousAt (by linarith : 1 < W) z c ε).tendsto.mono_left
    (show nhdsWithin W (Set.Ioi W) ≤ nhds W from nhdsWithin_le_nhds)
  exact ge_of_tendsto (x := nhdsWithin W (Set.Ioi W)) htend
    (Filter.eventually_of_mem self_mem_nhdsWithin hb)

theorem mertens_reciprocal_prime_closed {ε W a : ℝ}
    (hmertens : PartialMertensInput 100000 ε) (hε : 0 ≤ ε)
    (ha : 100000 ≤ a) (haW : a ≤ W) :
    (∑ p ∈ largePrimes W a, 1/(p : ℝ)) ≤
      Real.log (Real.log W)-Real.log (Real.log a)+ε := by
  have ha1 : 1 < a := by linarith
  have he : ε*(Real.log a)^3/(Real.log a)^3 = ε :=
    mul_div_cancel_right₀ ε (pow_ne_zero _ (Real.log_pos ha1).ne')
  have h := reciprocal_prime_closed (V := ε*(Real.log a)^3) ha1 haW (by
    intro b hab
    rw [he]
    exact (mertens_reciprocal_prime_sum hmertens hε (ha.trans hab.le) (by linarith) hab).le)
  rwa [he] at h

theorem mertens_split_tail_reciprocal_bound {ε W z : ℝ}
    (hmertens : PartialMertensInput 100000 ε) (hε : 0 ≤ ε)
    (hz : 100000 ≤ z) (hzW : z ≤ W) :
    (∑ p ∈ (largePrimes W z).filter (fun p : ℕ => W/200 < (p : ℝ)), 1/(p : ℝ)) ≤
      Real.log 200/Real.log (max z (W/200))+ε := by
  classical
  let a := max z (W/200)
  have hza : z ≤ a := le_max_left _ _
  have ha : 1 < a := by linarith
  have haW : a ≤ W := max_le hzW (by linarith : W/200 ≤ W)
  have hsub : (largePrimes W z).filter (fun p : ℕ => W/200 < (p : ℝ)) ⊆ largePrimes W a := by
    intro p hp
    obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp,hpz,hpW⟩ := (mem_largePrimes (by linarith : 0 ≤ W)).mp hm
    exact (mem_largePrimes (by linarith : 0 ≤ W)).mpr ⟨hpp,max_le hpz ht.le,hpW⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun p : ℕ => 1/(p : ℝ)) (by intros; positivity)
  have hp := mertens_reciprocal_prime_closed hmertens hε (hz.trans hza) haW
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
