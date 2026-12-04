import Subcubic.WindowFirstErrorBounds

/-! Complete F-weighted Regimes I and II, including the boundary split
and uniform transfer to each row's lower X endpoint. -/
namespace Subcubic
open Oppermann Set
open scoped BigOperators

theorem primeWindow_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    primeWindow a c = primeWindow a b ∪ primeWindow b c := by
  ext p
  simp only [Finset.mem_union,mem_primeWindow]
  constructor
  · rintro ⟨hp,ha,hc⟩
    rcases lt_or_ge (p:ℝ) b with hb|hb
    · exact Or.inl ⟨hp,ha,hb⟩
    · exact Or.inr ⟨hp,hb,hc⟩
  · rintro (⟨hp,ha,hb⟩|⟨hp,hb,hc⟩)
    · exact ⟨hp,ha,hb.trans_le hbc⟩
    · exact ⟨hp,hab.trans hb,hc⟩

theorem primeWindow_split_disjoint (a b c : ℝ) :
    Disjoint (primeWindow a b) (primeWindow b c) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact (not_lt_of_ge (mem_primeWindow.mp hq).2.1) (mem_primeWindow.mp hp).2.2

noncomputable def tableLinearPrimeBound (i : Fin 10) (X : ℝ) : ℝ :=
  tableFirstIntegralUpper i+tableFirstErrorCoefficient i/(Real.log X)^3+
    2*rationalBlockBound X (tableWindow i).τ (tableWindow i).k₂ (tableWindow i).b₃ (tableWindow i).bSp

theorem tableWindow_linear_prime_main (i : Fin 10)
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {γ X : ℝ} {F f : ℝ → ℝ} (hform : PublishedExtendedSieveForms γ F f)
    (hX : (tableWindow i).N ≤ X) :
    (∑ p ∈ windowLinearPrimes (tableWindow i) X,
      logWeight (X^(tableWindow i).bEnd) p*
        F (Real.log (X^(tableWindow i).τ/p)/Real.log (X^(tableWindow i).b₀))/p) <
      (Real.exp γ/(tableWindow i).k₁)*tableLinearPrimeBound i X := by
  have hw := tableWindow_admissible i
  have hx := window_base_gt_one hw hX
  dsimp only [windowLinearPrimes]
  rw [primeWindow_split (Real.rpow_le_rpow_of_exponent_le hx.le hw.first_lt_three.le)
    (Real.rpow_le_rpow_of_exponent_le hx.le hw.three_lt_split.le),
    Finset.sum_union (primeWindow_split_disjoint _ _ _)]
  have h := add_lt_add_of_lt_of_le
    (tableWindow_first_prime_main_certified i hgreaves hprime hform hX)
    (tableWindow_regimeII_prime_main i hgreaves hprime hform hX)
  convert h using 1
  dsimp [tableLinearPrimeBound]
  ring

theorem rationalBlockBound_antitone {X Y A k a b : ℝ}
    (hX : 1 < X) (hXY : X ≤ Y) (hk : 0 < k) (ha : 0 < a)
    (hak : a ≤ 1/k) (hA : 1/k < A) :
    rationalBlockBound Y A k a b ≤ rationalBlockBound X A k a b := by
  have hc : 0 ≤ (1-k*a)/(A-a) := by
    simpa only [betaWeight,mul_one] using betaWeight_nonneg hk (by norm_num : (0:ℝ)<1) hA hak
  have hlog := Real.log_le_log (by linarith : 0 < X) hXY
  have hpow := pow_le_pow_left₀ (mul_pos ha (Real.log_pos hX)).le
    (mul_le_mul_of_nonneg_left hlog ha.le) 3
  have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤5)
    (pow_pos (mul_pos ha (Real.log_pos hX)) 3) hpow
  exact add_le_add_left (mul_le_mul_of_nonneg_right he hc) _

theorem tableLinearPrimeBound_antitone (i : Fin 10) {X Y : ℝ}
    (hX : (tableWindow i).N ≤ X) (hXY : X ≤ Y) :
    tableLinearPrimeBound i Y ≤ tableLinearPrimeBound i X := by
  have hw := tableWindow_admissible i
  have hx := window_base_gt_one hw hX
  have hlog := Real.log_le_log (by linarith : 0<X) hXY
  have he := div_le_div_of_nonneg_left (tableFirstErrorCoefficient_positive i).le
    (pow_pos (Real.log_pos hx) 3) (pow_le_pow_left₀ (Real.log_pos hx).le hlog 3)
  have hr := rationalBlockBound_antitone (b := (tableWindow i).bSp) hx hXY hw.k₂_pos
    (window_boundaries_positive hw).2.1 (hw.three_lt_split.trans hw.split_lt_end).le hw.end_lt_tau
  exact add_le_add (add_le_add_left he _) (mul_le_mul_of_nonneg_left hr (by norm_num))

theorem tableWindow_linear_prime_main_uniform (i : Fin 10)
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {γ X : ℝ} {F f : ℝ → ℝ} (hform : PublishedExtendedSieveForms γ F f)
    (hX : (tableWindow i).N ≤ X) :
    (∑ p ∈ windowLinearPrimes (tableWindow i) X,
      logWeight (X^(tableWindow i).bEnd) p*
        F (Real.log (X^(tableWindow i).τ/p)/Real.log (X^(tableWindow i).b₀))/p) <
      (Real.exp γ/(tableWindow i).k₁)*tableLinearPrimeBound i (tableWindow i).N :=
  (tableWindow_linear_prime_main i hgreaves hprime hform hX).trans_le
    (mul_le_mul_of_nonneg_left (tableLinearPrimeBound_antitone i le_rfl hX)
      (div_pos (Real.exp_pos γ) (tableWindow_admissible i).k₁_pos).le)

end Subcubic
