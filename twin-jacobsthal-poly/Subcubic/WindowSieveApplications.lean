import Subcubic.WindowPowerCertificates
import Subcubic.SelbergGlobalLowerBound

/-! The actual Table 9 sieve applications with every cutoff and kernel-sign
obligation discharged. Only named published analytic inputs remain here;
strict positivity of the resulting weighted expression is still to prove. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

theorem published_extended_upper_positive {γ : ℝ} {F f : ℝ → ℝ}
    (hform : PublishedExtendedSieveForms γ F f) {u : ℝ}
    (hu : 1 ≤ u) (hu5 : u ≤ 5) : 0 < F u := by
  by_cases hu3 : u ≤ 3
  · rw [hform.upper_initial u (by linarith) hu3]
    exact div_pos (mul_pos (by norm_num) (Real.exp_pos γ)) (by linarith)
  · rw [hform.upper_extended u (by linarith) hu5]
    exact mul_pos (mul_pos (by norm_num) (Real.exp_pos γ))
      (extendedSieveF_pos (by linarith))

theorem window_linear_kernel_positive {w : SieveWindow} (hw : WindowAdmissible w)
    {γ ε : ℝ} {F f C₁ : ℝ → ℝ} (hform : PublishedExtendedSieveForms γ F f)
    (hε : 0 ≤ ε) (hC : 0 ≤ C₁ ε) {X p : ℝ}
    (hX : w.N ≤ X) (hp : X^w.b₀ ≤ p) (hps : p < X^w.bSp) :
    0 < F (Real.log (X^w.τ/p)/Real.log (X^w.b₀))+
      ε*C₁ ε*Real.exp 2*sieveH (Real.log (X^w.τ/p)/Real.log (X^w.b₀)) := by
  have hb := window_linear_ratio_bounds hw hX hp hps
  have hf := published_extended_upper_positive hform
    (u := Real.log (X^w.τ/p)/Real.log (X^w.b₀)) (by linarith [hb.1])
    (by linarith [hb.2,hw.s_upper])
  have hh := sieveH_pos (by linarith [hb.1] : 0 < Real.log (X^w.τ/p)/Real.log (X^w.b₀))
  exact add_pos_of_pos_of_nonneg hf (by positivity)

theorem tableWindow_linear_lower (i : Fin 10) {f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hpartial : PartialMertensInput 100000 (7/25000))
    {x : ℝ} (hx : 1 ≤ x) (hX : (tableWindow i).N ≤ x^(tableWindow i).β) :
    ((powerOddInterval (tableWindow i).β x).card : ℝ)*
      (2*sieveDensity ((x^(tableWindow i).β)^(tableWindow i).b₀))*
      (f (tableWindow i).s-(7/25000)*C₂ (7/25000)*Real.exp 2*sieveH (tableWindow i).s)-
      ((4/9 : ℝ)*(x^(tableWindow i).β)^(tableWindow i).τ+8/9) <
      (siftedSet (powerOddInterval (tableWindow i).β x)
        ((x^(tableWindow i).β)^(tableWindow i).b₀)).card := by
  have hw := tableWindow_admissible i
  have hl := tableWindow_lower_level i hX
  have h := powerOddInterval_linear_lower hlower hx hw.beta_lower hw.beta_upper
    (hw.base_large.trans hX) hpartial (by norm_num)
    (tableWindow_z_uniform i hX).le hl.1 (by norm_num) (by norm_num)
  rwa [hl.2] at h

theorem tableWindow_mixed_upper (i : Fin 10) {γ : ℝ} {F f C₁ : ℝ → ℝ}
    (hupper : PublishedPrimeSetUpperInput F C₁)
    (hform : PublishedExtendedSieveForms γ F f)
    (hpartial : PartialMertensInput 100000 (7/25000)) (hC : 0 ≤ C₁ (7/25000))
    {x : ℝ} (hx : 1 ≤ x) (hX : (tableWindow i).N ≤ x^(tableWindow i).β) :
    (∑ p ∈ primeWindow ((x^(tableWindow i).β)^(tableWindow i).b₀)
        ((x^(tableWindow i).β)^(tableWindow i).bEnd),
      logWeight ((x^(tableWindow i).β)^(tableWindow i).bEnd) p*
        (siftedSet (divisibleSet (powerOddInterval (tableWindow i).β x) p)
          ((x^(tableWindow i).β)^(tableWindow i).b₀)).card) ≤
      oddLinearWeightedBound F C₁ (7/25000) ((x^(tableWindow i).β)^(tableWindow i).b₀)
        ((x^(tableWindow i).β)^(tableWindow i).τ) (powerOddInterval (tableWindow i).β x).card
        (windowLinearPrimes (tableWindow i) (x^(tableWindow i).β))
        (logWeight ((x^(tableWindow i).β)^(tableWindow i).bEnd))+
      oddSelbergWeightedBound (powerOddInterval (tableWindow i).β x).card
        (windowSelbergPrimes (tableWindow i) (x^(tableWindow i).β))
        (logWeight ((x^(tableWindow i).β)^(tableWindow i).bEnd))
        (fun p => Real.sqrt ((x^(tableWindow i).β)^(tableWindow i).τ/p)) := by
  let w := tableWindow i
  let X := x^w.β
  have hw : WindowAdmissible w := tableWindow_admissible i
  have hN : w.N ≤ X := hX
  have hxp : 0 < X := by linarith [window_base_gt_one hw hN]
  have hlevel : ∀ p ∈ windowLinearPrimes w X, X^w.b₀ ≤ X^w.τ/p := by
    intro p hp
    obtain ⟨_,hp,hps⟩ := mem_primeWindow.mp hp
    exact window_linear_level hw hN hp hps
  have hkernel : ∀ p ∈ windowLinearPrimes w X,
      0 ≤ F (Real.log (X^w.τ/p)/Real.log (X^w.b₀))+
        (7/25000)*C₁ (7/25000)*Real.exp 2*sieveH (Real.log (X^w.τ/p)/Real.log (X^w.b₀)) := by
    intro p hp
    obtain ⟨_,hp,hps⟩ := mem_primeWindow.mp hp
    exact (window_linear_kernel_positive hw hform (by norm_num) hC hN hp hps).le
  have hW : ∀ p ∈ primeWindow (X^w.b₀) (X^w.bEnd) \ windowLinearPrimes w X,
      9 ≤ Real.sqrt (X^w.τ/p) ∧ Real.sqrt (X^w.τ/p) < X^w.b₀ := by
    rw [window_selberg_primes_eq_sdiff hw hN]
    intro p hp
    obtain ⟨_,hps,hpy⟩ := mem_primeWindow.mp hp
    have hpp := (Real.rpow_pos_of_pos hxp w.bSp).trans_le hps
    have hf : (9 : ℝ) ≤ tableSelbergFloor i := by exact_mod_cast tableSelbergFloor_ge_nine i
    exact ⟨hf.trans (tableWindow_selberg_cutoff_lower i hN hpp hpy).le,
      window_selberg_cutoff_lt_z hw hN hps⟩
  have h := powerOddInterval_mixed_upper hupper hx hw.beta_lower hw.beta_upper
    (hw.base_large.trans hN) (window_linear_primes_subset hw hN)
    (Real.one_lt_rpow (window_base_gt_one hw hN) (window_boundaries_positive hw).2.2.2.1)
    hpartial (by norm_num) (tableWindow_z_uniform i hN).le hlevel (by norm_num) (by norm_num)
    hkernel hW
  rw [window_selberg_primes_eq_sdiff hw hN] at h
  exact h

noncomputable def tableSelbergConstant (i : Fin 10) : ℝ :=
  if i.val = 9 then 303/400 else 287/400

theorem tableSelbergConstant_positive (i : Fin 10) : 0 < tableSelbergConstant i := by
  unfold tableSelbergConstant
  split_ifs <;> norm_num

theorem tableWindow_selberg_denominator (i : Fin 10) {X p : ℝ}
    (hX : (tableWindow i).N ≤ X) (hp : 0 < p) (hpy : p < X^(tableWindow i).bEnd) :
    Real.log (X^(tableWindow i).τ/p)/4+tableSelbergConstant i <
      oddSelbergDenominator (Real.sqrt (X^(tableWindow i).τ/p)) := by
  have hl := (tableWindow_reduced_floor i).trans
    (window_reduced_level_lower (tableWindow_admissible i) hX hp hpy)
  by_cases hi : i.val = 9
  · simp only [tableSelbergFloor,tableSelbergConstant,if_pos hi] at hl ⊢
    have hh := selberg_sqrt_lower_303 (by norm_num at hl; linarith : (361 : ℝ) ≤ X^(tableWindow i).τ/p)
    linarith only [hh]
  · simp only [tableSelbergFloor,tableSelbergConstant,if_neg hi] at hl ⊢
    have hh := selberg_sqrt_lower_287 (by norm_num at hl; linarith : (81 : ℝ) ≤ X^(tableWindow i).τ/p)
    linarith only [hh]

theorem tableWindow_selberg_denominator_normalized (i : Fin 10) {X p : ℝ}
    (hX : (tableWindow i).N ≤ X) (hp : 0 < p) (hpy : p < X^(tableWindow i).bEnd) :
    ((tableWindow i).τ*Real.log X-Real.log p)/4+tableSelbergConstant i <
      oddSelbergDenominator (Real.sqrt (X^(tableWindow i).τ/p)) := by
  have hxp : 0 < X := by linarith [window_base_gt_one (tableWindow_admissible i) hX]
  simpa only [Real.log_div (Real.rpow_pos_of_pos hxp _).ne' hp.ne',Real.log_rpow hxp]
    using tableWindow_selberg_denominator i hX hp hpy

end Subcubic
