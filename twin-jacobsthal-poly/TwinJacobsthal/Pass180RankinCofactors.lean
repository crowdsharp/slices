import TwinJacobsthal.Pass180SmoothCount
import TwinJacobsthal.Pass179RankinLength
import Mathlib.Data.Nat.GCD.Basic

namespace TwinJacobsthal.Pass180

/-- Both integers pass the primes in the inclusive middle range from y to x.
The strict cutoff in smoothNumbers uses the complementary range below y. -/
def ClearsMiddlePrimes (u y x : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → y ≤ p → p ≤ x → ¬ p ∣ u

theorem unique_rankin_large_factor {u y x : ℕ} (hu : 0 < u) (htop : u < x*x)
    (hclear : ClearsMiddlePrimes u y x) (hrough : u ∉ y.smoothNumbers) :
    ∃! q : ℕ, q.Prime ∧ x < q ∧ q ∣ u := by
  have hbad : ∃ q : ℕ, q.Prime ∧ q ∣ u ∧ y ≤ q := by
    by_contra! h
    apply hrough
    exact Nat.mem_smoothNumbers'.mpr fun p hp hd => h p hp hd
  obtain ⟨q, hq, hd, hy⟩ := hbad
  have hxq : x < q := lt_of_not_ge (fun h => hclear q hq hy h hd)
  refine ⟨q, ⟨hq,hxq,hd⟩, ?_⟩
  intro p hp
  by_contra hneq
  have hdiv := hp.1.dvd_mul_of_dvd_ne hneq hq hp.2.2 hd
  have hpq : x*x ≤ p*q := Nat.mul_le_mul hp.2.1.le hxq.le
  exact (not_le_of_gt htop) (hpq.trans (Nat.le_of_dvd hu hdiv))

structure RankinCofactorPair (u U x : ℕ) where
  q₁ : ℕ
  q₂ : ℕ
  g : ℕ
  a₁ : ℕ
  a₂ : ℕ
  prime₁ : q₁.Prime
  prime₂ : q₂.Prime
  cutoff₁ : x < q₁
  cutoff₂ : x < q₂
  gcd_cases : g = 1 ∨ g = 2
  coprime : a₁.Coprime a₂
  factor₁ : u = g*a₁*q₁
  factor₂ : u+2 = g*a₂*q₂
  size₁ : g*a₁ ≤ (U+2)/(x+1)
  size₂ : g*a₂ ≤ (U+2)/(x+1)
  equation : a₁*q₁ + 2/g = a₂*q₂

/-- The part of the Rankin count with two rough members has coprime normalized
cofactors. Each of the original cofactors is bounded by (U+2)/(x+1). -/
theorem rankin_smooth_or_cofactors {u U y x : ℕ} (hu : 0 < u) (hU : u ≤ U)
    (hx : U+2 < x*x) (h₁ : ClearsMiddlePrimes u y x) (h₂ : ClearsMiddlePrimes (u+2) y x) :
    u ∈ smoothTwinMembers U y ∨ Nonempty (RankinCofactorPair u U x) := by
  classical
  by_cases h : u ∈ y.smoothNumbers ∨ u+2 ∈ y.smoothNumbers
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu, hU⟩, h⟩)
  have hnot := not_or.mp h
  obtain ⟨q₁, ⟨hp₁, hq₁, hd₁⟩, _⟩ := unique_rankin_large_factor hu (by omega) h₁ hnot.1
  obtain ⟨q₂, ⟨hp₂, hq₂, hd₂⟩, _⟩ := unique_rankin_large_factor (by omega) (by omega) h₂ hnot.2
  obtain ⟨m₁, hm₁⟩ := hd₁
  obtain ⟨m₂, hm₂⟩ := hd₂
  let g := Nat.gcd m₁ m₂
  have hg₁ : g ∣ m₁ := Nat.gcd_dvd_left ..
  have hg₂ : g ∣ m₂ := Nat.gcd_dvd_right ..
  have hg₀ : 0 < g := by
    apply Nat.gcd_pos_of_pos_left
    by_contra! hm
    simp [Nat.eq_zero_of_le_zero hm] at hm₁
    omega
  have hgU : g ∣ u := hm₁ ▸ dvd_mul_of_dvd_right hg₁ _
  have hgV : g ∣ u+2 := hm₂ ▸ dvd_mul_of_dvd_right hg₂ _
  have hg2 : g ∣ 2 := by simpa using Nat.dvd_sub hgV hgU
  let a₁ := m₁/g
  let a₂ := m₂/g
  have ha₁ : g*a₁ = m₁ := Nat.mul_div_cancel' hg₁
  have ha₂ : g*a₂ = m₂ := Nat.mul_div_cancel' hg₂
  have hf₁ : u = g*a₁*q₁ := by rw [ha₁, mul_comm, ← hm₁]
  have hf₂ : u+2 = g*a₂*q₂ := by rw [ha₂, mul_comm, ← hm₂]
  have hb₁ : g*a₁ ≤ (U+2)/(x+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    exact (Nat.mul_le_mul_left (g*a₁) (by omega : x+1 ≤ q₁)).trans (by rw [← hf₁]; omega)
  have hb₂ : g*a₂ ≤ (U+2)/(x+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    exact (Nat.mul_le_mul_left (g*a₂) (by omega : x+1 ≤ q₂)).trans (by rw [← hf₂]; omega)
  have heq : a₁*q₁+2/g = a₂*q₂ := by
    apply Nat.eq_of_mul_eq_mul_left hg₀
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← hf₁, ← hf₂, Nat.mul_div_cancel' hg2]
  exact Or.inr ⟨⟨q₁,q₂,g,a₁,a₂,hp₁,hp₂,hq₁,hq₂,(Nat.dvd_prime Nat.prime_two).mp hg2,
    Nat.coprime_div_gcd_div_gcd hg₀,hf₁,hf₂,hb₁,hb₂,heq⟩⟩

theorem rankin_length_lt_square {x : ℕ} (hx : 16 ≤ Real.log (x : ℝ)) :
    Pass179.rankinLength x+2 < x*x := by
  let L := Real.log (x : ℝ)
  have hL : 16 ≤ L := hx
  have hx₀ : 0 < (x : ℝ) := by
    by_contra! h
    have hxz : (x : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    norm_num [L, hxz] at hL
  have hlog : 1 ≤ Real.log L := (Real.le_log_iff_exp_le (by linarith only [hL])).mpr
    (Real.exp_one_lt_d9.le.trans (by linarith only [hL]))
  have hlog₂ : 0 ≤ Real.log (Real.log L) := Real.log_nonneg hlog
  have hlog₂U : Real.log (Real.log L) ≤ Real.log L :=
    Real.log_le_self (by linarith only [hlog])
  have hfrac : (Real.log (Real.log L))^2 ≤ (Real.log L)^4 := by
    refine (pow_le_pow_left₀ hlog₂ hlog₂U 2).trans ?_
    have hh : 1 ≤ (Real.log L)^2 := by
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog 2
    rw [show (Real.log L)^4 = ((Real.log L)^2)^2 by ring, pow_two ((Real.log L)^2)]
    exact le_mul_of_one_le_right (sq_nonneg _) hh
  have hlen : Pass179.rankinLengthReal x ≤ (x : ℝ)*L^3 := by
    change (124/10^6 : ℝ)*(x : ℝ)*L^3*(Real.log (Real.log L))^2/(Real.log L)^4 ≤ _
    apply (div_le_iff₀ (pow_pos (by linarith only [hlog]) _)).mpr
    calc
      _ ≤ 1*(x : ℝ)*L^3*(Real.log L)^4 := by
        gcongr <;> linarith only [hL]
      _ = _ := by ring
  have hround : (Pass179.rankinLength x : ℝ) ≤ (x : ℝ)*L^3 := by
    refine (Nat.floor_le ?_).trans hlen
    unfold Pass179.rankinLengthReal
    have hL₀ : 0 ≤ L := by linarith only [hL]
    change (0:ℝ) ≤ (124/10^6 : ℝ)*(x : ℝ)*L^3*(Real.log (Real.log L))^2/(Real.log L)^4
    positivity
  have hExp : L^5/120 ≤ (x : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x := L) (by linarith only [hL]) 6
    rw [Real.exp_log hx₀] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    have hL₀ : 0 ≤ L := by linarith only [hL]
    linarith only [h, show 0 ≤ L^3/6 by positivity, show 0 ≤ L^4/24 by positivity, sq_nonneg L, hL₀]
  have hLL : 240 ≤ L^2 := by nlinarith only [sq_nonneg (L-16),hL]
  have hcube : 2*L^3 ≤ (x : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hLL (show 0 ≤ L^3 by positivity)
    nlinarith only [hh,hExp]
  have hlarge : 2 < (x : ℝ)*L^3 := by
    have hx₁ : (1 : ℝ) ≤ x := by exact_mod_cast (Nat.cast_pos.mp hx₀)
    have hl₁ : (16:ℝ)^3 ≤ L^3 := pow_le_pow_left₀ (by norm_num) hL 3
    have hp := le_mul_of_one_le_left (show 0 ≤ L^3 by positivity) hx₁
    linarith only [hp,hl₁]
  have hsq := mul_le_mul_of_nonneg_left hcube hx₀.le
  have hR : ((Pass179.rankinLength x : ℕ):ℝ)+2 < (x : ℝ)*(x : ℝ) := by
    linarith only [hround,hlarge,hsq]
  exact_mod_cast hR

theorem rankin_length_smooth_or_cofactors {u y x : ℕ} (hu : 0 < u)
    (hU : u ≤ Pass179.rankinLength x) (hx : 16 ≤ Real.log (x : ℝ))
    (h₁ : ClearsMiddlePrimes u y x) (h₂ : ClearsMiddlePrimes (u+2) y x) :
    u ∈ smoothTwinMembers (Pass179.rankinLength x) y ∨
      Nonempty (RankinCofactorPair u (Pass179.rankinLength x) x) :=
  rankin_smooth_or_cofactors hu hU (rankin_length_lt_square hx) h₁ h₂

end TwinJacobsthal.Pass180
