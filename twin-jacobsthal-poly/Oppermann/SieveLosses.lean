import Oppermann.LowerSieveApplication
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Sharp squarefree remainder and prime-square loss bounds from explicit
published inputs. The prime-square interface preserves the source endpoints. -/
namespace Oppermann
open scoped BigOperators

noncomputable def squarefreeUpTo (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (Nat.floor x)).filter Squarefree

/-- Upper consequence of Ramare's Lemma 4.6, for x>=10. -/
def SquarefreeCountInput : Prop := ∀ x : ℝ, 10 ≤ x →
  ((squarefreeUpTo x).card : ℝ) ≤ 6/Real.pi^2*x + (1/2)*Real.sqrt x

/-- Integer-endpoint form of Glasby--Praeger--Unger, Lemma 7.
The source interval is (a,b], not [a,b). -/
def PrimeSquareIntervalInput : Prop := ∀ a b : ℕ, 12 ≤ a → a ≤ b →
  (∑ p ∈ primeWindow ((a+1 : ℕ) : ℝ) ((b+1 : ℕ) : ℝ), 1/(p : ℝ)^2) ≤
    (222/100 : ℝ)/((a : ℝ)*Real.log a) - (161/100 : ℝ)/((b : ℝ)*Real.log b)

/-- Finite strict-cutoff consequence of the published prime-counting upper bound. -/
def PrimeCountingInput : Prop := ∀ y : ℝ, 1 < y →
  ((primeWindow 0 y).card : ℝ) < y/Real.log y*(1+3/(2*Real.log y))

theorem prime_finset_product_squarefree {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have hpp := hT p (Finset.mem_insert_self p T)
    have hTs : ∀ q ∈ T, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hpp (hTs q hq)).mpr (by intro he; subst q; exact hp hq)
    rw [Finset.prod_insert hp]
    exact (Nat.squarefree_mul hcop).mpr ⟨hpp.prime.squarefree, ih hTs⟩

theorem sieveProduct_squarefree (u : ℝ) : Squarefree (sieveProduct u) := by
  exact prime_finset_product_squarefree (fun _ hp => (mem_primeWindow.mp hp).1)

theorem remainderDivisors_subset_squarefreeUpTo {u L : ℝ} :
    remainderDivisors u L ⊆ squarefreeUpTo L := by
  classical
  intro d hd
  have hpos := (remainderDivisors_positive_below hd).1
  obtain ⟨hdv,hdL⟩ := mem_remainderDivisors.mp hd
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨hpos, Nat.le_floor hdL.le⟩, ?_⟩
  exact Squarefree.squarefree_of_dvd hdv (sieveProduct_squarefree u)

theorem basicRemainder_squarefree_bound (hsq : SquarefreeCountInput)
    {A : Finset ℕ} (hA : ConsecutivePositive A) {u L : ℝ} (hL : 10 ≤ L) :
    (∑ d ∈ remainderDivisors u L, |basicRemainder A d|) ≤
      6/Real.pi^2*L + (1/2)*Real.sqrt L := by
  calc
    _ ≤ ∑ _d ∈ remainderDivisors u L, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact (consecutive_divisibility_error hA (remainderDivisors_positive_below hd).1).le
    _ = ((remainderDivisors u L).card : ℝ) := by simp
    _ ≤ (squarefreeUpTo L).card := by
      exact_mod_cast Finset.card_le_card remainderDivisors_subset_squarefreeUpTo
    _ ≤ _ := hsq L hL

/-- Correct real-cutoff consequence of the cited prime-square lemma. The
one-unit shift handles both integer and noninteger lower endpoints. -/
theorem prime_square_window_bound (hprime : PrimeSquareIntervalInput)
    {z y : ℝ} (hz : 13 ≤ z) :
    (∑ p ∈ primeWindow z y, 1/(p : ℝ)^2) ≤ (222/100 : ℝ)/((z-1)*Real.log (z-1)) := by
  let a := Nat.ceil z - 1
  let b := max a (Nat.ceil y)
  have hceil : 13 ≤ Nat.ceil z := by
    have h : (13 : ℝ) ≤ Nat.ceil z := hz.trans (Nat.le_ceil z)
    exact_mod_cast h
  have ha : 12 ≤ a := by dsimp [a]; omega
  have hab : a ≤ b := le_max_left _ _
  have hb : 12 ≤ b := ha.trans hab
  have haR : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hza : z-1 ≤ (a : ℝ) := by
    have hcast : (a : ℝ) = (Nat.ceil z : ℝ)-1 := by
      dsimp [a]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    linarith [Nat.le_ceil z]
  have hsub : primeWindow z y ⊆ primeWindow ((a+1 : ℕ) : ℝ) ((b+1 : ℕ) : ℝ) := by
    intro p hp
    obtain ⟨hpp,hzp,hpy⟩ := mem_primeWindow.mp hp
    have hcp : Nat.ceil z ≤ p := Nat.ceil_le.mpr hzp
    have hpc : p < Nat.ceil y := Nat.lt_ceil.mpr hpy
    have hpb : p < b+1 := by have := le_max_right a (Nat.ceil y); omega
    apply mem_primeWindow.mpr
    refine ⟨hpp, ?_, by exact_mod_cast hpb⟩
    exact_mod_cast (show a+1 ≤ p by dsimp [a]; omega)
  have hsum : (∑ p ∈ primeWindow z y, 1/(p : ℝ)^2) ≤
      ∑ p ∈ primeWindow ((a+1 : ℕ) : ℝ) ((b+1 : ℕ) : ℝ), 1/(p : ℝ)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have htail : 0 ≤ (161/100 : ℝ)/((b : ℝ)*Real.log b) := by
    have := Real.log_pos hbR
    positivity
  have hlog := Real.log_le_log (by linarith : 0 < z-1) hza
  have hden : (z-1)*Real.log (z-1) ≤ (a : ℝ)*Real.log a :=
    mul_le_mul hza hlog (Real.log_pos (by linarith : 1 < z-1)).le (by linarith)
  have hbound := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 222/100)
    (mul_pos (by linarith : 0 < z-1) (Real.log_pos (by linarith))) hden
  have hsource := hprime a b ha hab
  linarith

theorem prime_window_count_bound (hpi : PrimeCountingInput) {z y : ℝ} (hy : 1 < y) :
    ((primeWindow z y).card : ℝ) < y/Real.log y*(1+3/(2*Real.log y)) := by
  have hsub : primeWindow z y ⊆ primeWindow 0 y := by
    intro p hp
    obtain ⟨hpp,_,hpy⟩ := mem_primeWindow.mp hp
    exact mem_primeWindow.mpr ⟨hpp,Nat.cast_nonneg _,hpy⟩
  have hc : ((primeWindow z y).card : ℝ) ≤ (primeWindow 0 y).card := by
    exact_mod_cast Finset.card_le_card hsub
  exact hc.trans_lt (hpi y hy)

theorem square_loss_from_published_bounds (hprime : PrimeSquareIntervalInput) (hpi : PrimeCountingInput)
    {A : Finset ℕ} (hA : ConsecutivePositive A) {H z y : ℝ}
    (hcard : (A.card : ℝ) ≤ H) (hz : 13 ≤ z) (hy : 1 < y) :
    (∑ p ∈ primeWindow z y, ((divisibleSet A (p^2)).card : ℝ)) <
      H*((222/100 : ℝ)/((z-1)*Real.log (z-1))) + y/Real.log y*(1+3/(2*Real.log y)) := by
  have hV0 : 0 ≤ (222/100 : ℝ)/((z-1)*Real.log (z-1)) := by
    have hzm : 0 < z-1 := by linarith
    have := Real.log_pos (by linarith : 1 < z-1)
    positivity
  have hs := mul_le_mul_of_nonneg_left (prime_square_window_bound (y := y) hprime hz)
    (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card)
  have hc := mul_le_mul_of_nonneg_right hcard hV0
  have hb := consecutive_prime_square_loss_bound (z := z) (y := y) hA
  have hp := prime_window_count_bound (z := z) hpi hy
  linarith

theorem log_sub_one_lower {z : ℝ} (hz : 1 < z) :
    Real.log z-1/(z-1) ≤ Real.log (z-1) := by
  have hz0 : 0 < z := by linarith
  have hzm : 0 < z-1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hz0 hzm)
  rw [Real.log_div hz0.ne' hzm.ne'] at h
  have he : z/(z-1)-1 = 1/(z-1) := by field_simp
  rw [he] at h
  linarith

/-- Uniform normalization of the corrected denominator used in Window 1. -/
theorem shifted_prime_square_normalization {z z₀ l₀ : ℝ}
    (hz₀ : 2 < z₀) (hzz : z₀ ≤ z) (hl₀ : 0 < l₀) (hl : l₀ ≤ Real.log z)
    (hprod : 1 < (z₀-1)*l₀) :
    Real.log z/((z-1)*Real.log (z-1)) ≤
      1/((z₀-1)*(1-1/((z₀-1)*l₀))) := by
  have hz1 : 1 < z := by linarith
  have hz0m : 0 < z₀-1 := by linarith
  have hzm : 0 < z-1 := by linarith
  have hlogm := Real.log_pos (by linarith : 1 < z-1)
  have hd : 0 < (z₀-1)*l₀ := mul_pos hz0m hl₀
  have hf : 0 < 1-1/((z₀-1)*l₀) := sub_pos.mpr ((div_lt_one hd).mpr hprod)
  have hfrac1 : 1/(z-1) ≤ 1/(z₀-1) :=
    div_le_div_of_nonneg_left (by norm_num) hz0m (by linarith)
  have hfrac2 : 1/(z₀-1) ≤ Real.log z/((z₀-1)*l₀) := by
    apply (le_div_iff₀ hd).mpr
    have he : 1/(z₀-1)*((z₀-1)*l₀) = l₀ := by field_simp
    rw [he]
    exact hl
  have hlog := log_sub_one_lower hz1
  have hcontrol : (1-1/((z₀-1)*l₀))*Real.log z ≤ Real.log (z-1) := by
    simp only [div_eq_mul_inv] at hfrac1 hfrac2 hlog ⊢
    nlinarith [hfrac1.trans hfrac2]
  have hm := mul_le_mul_of_nonneg_left hcontrol hz0m.le
  have hlarge : (z₀-1)*Real.log (z-1) ≤ (z-1)*Real.log (z-1) :=
    mul_le_mul_of_nonneg_right (by linarith) hlogm.le
  apply (div_le_div_iff₀ (mul_pos hzm hlogm) (mul_pos hz0m hf)).mpr
  nlinarith

end Oppermann
