import Pass107.EndpointEquivalence
import Pass106.Anchor
import Subcubic.RankinEndpointLogs

namespace Subcubic.Pass109
open Oppermann

/-- Only primes below the finite cutoff T occur in these three inequalities. -/
structure FiniteProducts (Z ε T B : ℝ) : Prop where
  prefixBound : ∀ p : ℕ, p.Prime → 3 ≤ p → (p:ℝ) < T → sieveDensity p * Real.log p ≤ B
  start : ∀ p : ℕ, p.Prime → 3 ≤ p → (p:ℝ) < Z →
    partialMertensProduct p Z < (1+ε)*Real.log Z / Real.log p
  jumps : ∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → Z ≤ (q:ℝ) → (q:ℝ) < T →
    partialMertensProduct p (q+1:ℕ) ≤ (1+ε)*Real.log q / Real.log p

private theorem prefix_real {B u : ℝ} (hu : 3 ≤ u)
    (hb : ∀ p : ℕ, p.Prime → 3 ≤ p → sieveDensity p*Real.log p ≤ B) :
    sieveDensity u*Real.log u ≤ B := by
  classical
  have hex : ∃ p : ℕ, u ≤ (p:ℝ) ∧ p.Prime := by
    obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes ⌈u⌉₊
    exact ⟨p,(Nat.le_ceil _).trans (Nat.cast_le.mpr hp),h⟩
  let p := Nat.find hex
  have hp : u ≤ (p:ℝ) ∧ p.Prime := Nat.find_spec hex
  have heq : primeWindow 0 u = primeWindow 0 p := by
    ext a
    simp only [mem_primeWindow]
    constructor
    · rintro ⟨ha,hl,hr⟩
      exact ⟨ha,hl,hr.trans_le hp.1⟩
    · rintro ⟨ha,hl,hr⟩
      refine ⟨ha,hl,?_⟩
      by_contra! hau
      exact (Nat.find_min hex (show a < p by exact_mod_cast hr)) ⟨hau,ha⟩
  have hd : sieveDensity u = sieveDensity p := by unfold sieveDensity; rw [heq]
  rw [hd]
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hp.1) (sieveDensity_pos _).le).trans
    (hb p hp.2 (by exact_mod_cast hu.trans hp.1))

theorem partial_of_finite_products {Z ε T L γ : ℝ} (hT : 285 ≤ T)
    (hL : 0 < L) (hlT : L ≤ Real.log T) (he : 0 ≤ ε)
    (hmargin : 1+1/(2*L^2) ≤ (1+ε)*(1-1/(2*L^2)))
    (hU : MertensUpperInput γ) (hD : MertensLowerInput γ)
    (hf : FiniteProducts Z ε T (Real.exp (-γ)*(1+1/(2*L^2)))) :
    PartialMertensInput Z ε := by
  let e := Real.exp (-γ)
  have he0 : 0 < e := Real.exp_pos _
  have corr {t : ℝ} (ht : T ≤ t) : 1/(2*(Real.log t)^2) ≤ 1/(2*L^2) := by
    have hlog := hlT.trans (Real.log_le_log (by linarith : 0 < T) ht)
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_le_pow_left₀ hL.le hlog 2])
  have prefixBound (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) : sieveDensity p * Real.log p ≤ e*(1+1/(2*L^2)) := by
    by_cases ht : (p:ℝ) < T
    · exact hf.prefixBound p hp hp3 ht
    have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
    have h := mul_lt_mul_of_pos_right (hU p hp1) (Real.log_pos hp1)
    unfold mertensCorrection at h
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ (Real.log_pos hp1).ne'] at h
    exact h.le.trans (mul_le_mul_of_nonneg_left (by linarith only [corr (le_of_not_gt ht)]) he0.le)
  have tail : PartialMertensInput T ε := by
    intro z u hz hu huz
    have hz1 : 1 < z := by linarith
    have hlz := Real.log_pos hz1
    have hlu := Real.log_pos (show 1 < u by linarith)
    have hlo := mul_lt_mul_of_pos_right (hD z (hT.trans hz)) hlz
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hlz.ne'] at hlo
    have hsmall := mul_le_mul_of_nonneg_left (show 1-1/(2*L^2) ≤ 1-1/(2*(Real.log z)^2) by linarith only [corr hz]) he0.le
    have hbound := (mul_le_mul_of_nonneg_left hmargin he0.le).trans_lt
      (show e*((1+ε)*(1-1/(2*L^2))) < (1+ε)*(sieveDensity z*Real.log z) by
        calc
          _ = (1+ε)*(e*(1-1/(2*L^2))) := by ring
          _ < _ := mul_lt_mul_of_pos_left (hsmall.trans_lt hlo) (by linarith))
    have h := (prefix_real hu prefixBound).trans_lt hbound
    apply (lt_div_iff₀ hlu).mpr
    apply (mul_lt_mul_left (sieveDensity_pos z)).mp
    rw [← mul_assoc,Pass106.density_cancel (by linarith) huz.le]
    linarith only [h]
  apply Pass107.partial_of_prime_endpoints he
  refine ⟨hf.start,?_⟩
  intro p q hp hq hp3 hpq hz
  by_cases ht : (q:ℝ) < T
  · exact hf.jumps p q hp hq hp3 hpq hz ht
  · exact (Pass107.prime_endpoints_of_partial tail).2 p q hp hq hp3 hpq (le_of_not_gt ht)

theorem partial_7080_of_finite {γ : ℝ} (hu : MertensUpperInput γ) (hl : MertensLowerInput γ)
    (hf : FiniteProducts 7080 (113/100000) (10^13) (Real.exp (-γ)*(1+1/(2*(299/10)^2)))) :
    PartialMertensInput 7080 (113/100000) := by
  apply partial_of_finite_products (L:=299/10) (by norm_num) (by norm_num) _ (by norm_num)
    (by norm_num) hu hl hf
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [rankin_log_ten_bounds.1]

theorem partial_100000_of_finite {γ : ℝ} (hu : MertensUpperInput γ) (hl : MertensLowerInput γ)
    (hf : FiniteProducts 100000 (7/25000) (10^26) (Real.exp (-γ)*(1+1/(2*(299/5)^2)))) :
    PartialMertensInput 100000 (7/25000) := by
  apply partial_of_finite_products (L:=299/5) (by norm_num) (by norm_num) _ (by norm_num)
    (by norm_num) hu hl hf
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [rankin_log_ten_bounds.1]

end Subcubic.Pass109
