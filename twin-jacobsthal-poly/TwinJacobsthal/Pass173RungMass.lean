import TwinJacobsthal.Pass173Chebyshev
import TwinJacobsthal.Pass173RungFloor

namespace TwinJacobsthal.Pass173
open scoped BigOperators
noncomputable section

/-- The exact upper endpoint for a prime that contributes on grid index d. -/
noncomputable def rungCut (N d : ℕ) : ℝ := 64*(N:ℝ)/d

/-- Summing one grid indicator over primes gives the Chebyshev mass of
its rounded cutoff. -/
theorem rung_indicator_sum {N d : ℕ} (hd : 64 ≤ d) :
    (∑ p ∈ (N+1).primesBelow, (if d ≤ ⌊64*((N:ℝ)/p)⌋₊ then (1:ℝ) else 0)*Real.log p) =
      Pass100.primeLogBefore (⌊rungCut N d⌋₊+1) := by
  let P := (N+1).primesBelow
  let r := rungCut N d
  have hdR : (0:ℝ) < d := by exact_mod_cast (show 0<d by omega)
  have hr : 0 ≤ r := by dsimp [r,rungCut]; positivity
  have hrN : r ≤ N := by
    apply (div_le_iff₀ hdR).mpr
    have h : (64:ℝ) ≤ d := by exact_mod_cast hd
    simpa only [mul_comm (d:ℝ)] using mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) N)
  have hset : P.filter (fun p : ℕ => d ≤ ⌊64*((N:ℝ)/p)⌋₊) = (⌊r⌋₊+1).primesBelow := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesBelow,Nat.lt_succ_iff]
    have hiff (hp : p.Prime) : d ≤ ⌊64*((N:ℝ)/p)⌋₊ ↔ p ≤ ⌊r⌋₊ := by
      have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
      rw [Nat.le_floor_iff (by positivity : 0 ≤ 64*((N:ℝ)/p)),Nat.le_floor_iff hr]
      change (d:ℝ) ≤ 64*((N:ℝ)/p) ↔ (p:ℝ) ≤ 64*(N:ℝ)/d
      rw [← mul_div_assoc,le_div_iff₀ hpR,le_div_iff₀ hdR,mul_comm (d:ℝ)]
    constructor
    · rintro ⟨⟨_,hp⟩,h⟩
      exact ⟨(hiff hp).mp h,hp⟩
    · rintro ⟨h,hp⟩
      have hN : ⌊r⌋₊ ≤ N := by exact_mod_cast (Nat.floor_le hr).trans hrN
      exact ⟨⟨h.trans hN,hp⟩,(hiff hp).mpr h⟩
  simp only [ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_filter]
  change (∑ p ∈ P.filter _,Real.log p) = _
  rw [hset,Pass100.primeLogBefore]

/-- The two Chebyshev slopes apply on all 3,073 real grid endpoints. -/
theorem rung_mass_enclosure {N d : ℕ} (hN : 812 ≤ Real.log (N:ℝ))
    (hd : 64 ≤ d) (hd' : d ≤ 49*64) :
    (393713/400000:ℝ)*rungCut N d-1 ≤ Pass100.primeLogBefore (⌊rungCut N d⌋₊+1) ∧
      Pass100.primeLogBefore (⌊rungCut N d⌋₊+1) ≤ (10157143/10000000:ℝ)*rungCut N d := by
  let r := rungCut N d
  let m := ⌊r⌋₊
  have hNlarge := large_N (show 800 ≤ Real.log (N:ℝ) by linarith only [hN])
  have hNR : (32768000000:ℝ) ≤ N := by exact_mod_cast hNlarge
  have hdpos : (0:ℝ) < d := by exact_mod_cast (show 0<d by omega)
  have hdR : (d:ℝ) ≤ 3136 := by exact_mod_cast (show d ≤ 3136 by omega)
  have hr : 0 ≤ r := by dsimp [r,rungCut]; positivity
  have hrlo : (N:ℝ)/49 ≤ r := by
    apply (le_div_iff₀ hdpos).mpr
    have hl := mul_le_mul_of_nonneg_left hdR (show (0:ℝ) ≤ N/49 by positivity)
    linarith only [hl]
  have hfloor₁ : r < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hfloor₂ : (m:ℝ) ≤ r := Nat.floor_le hr
  have hmN : (N:ℝ)/50 ≤ m := by linarith only [hrlo,hfloor₁,hNR]
  have hl := Real.log_le_log (by positivity : (0:ℝ)<(N:ℝ)/50) hmN
  rw [Real.log_div (by positivity : (N:ℝ) ≠ 0) (by norm_num)] at hl
  have h50 := Real.log_le_log (by norm_num : (0:ℝ)<50) (by norm_num : (50:ℝ)≤2^6)
  rw [Real.log_pow] at h50
  norm_num only [Nat.cast_ofNat] at h50
  have hm : 800 ≤ Real.log (m:ℝ) := by linarith only [hl,h50,hN,Real.log_two_lt_d9]
  obtain ⟨hlo,hhi⟩ := chebyshev_enclosure hm
  change (393713/400000:ℝ)*r-1 ≤ Pass100.primeLogBefore (m+1) ∧ _
  constructor
  · linarith only [hlo,hfloor₁]
  · exact hhi.trans (mul_le_mul_of_nonneg_left hfloor₂ (by norm_num))

end
end TwinJacobsthal.Pass173
