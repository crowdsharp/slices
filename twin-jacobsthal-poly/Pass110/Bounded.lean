import Pass110.Shared

namespace Subcubic.Pass110
open Oppermann

/-- For finite anchor tests the upper endpoint is the threshold itself.
For later prime jumps include both endpoint primes in the product. -/
def BoundedEndpoints (Z ε R : ℝ) : Prop :=
  (∀ p : ℕ, p.Prime → 3 ≤ p → (p:ℝ) < Z →
    partialMertensProduct p Z < (1+ε)*Real.log Z / Real.log p) ∧
  (∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p ≤ q → Z ≤ (q:ℝ) → (q:ℝ) < R →
    partialMertensProduct p (q+1:ℕ) ≤ (1+ε)*Real.log q / Real.log p)

private theorem bounded_ratio_mono {ε u z p t : ℝ} (he : 0≤ε) (hu : 3≤u)
    (hp : u≤p) (ht : p≤t) (hz : t≤z) :
    (1+ε)*Real.log t / Real.log p ≤ (1+ε)*Real.log z / Real.log u := by
  have hlog := Real.log_pos (show 1<u by linarith)
  have hleft := Real.log_le_log (by linarith : 0<u) hp
  have hright := Real.log_le_log (by linarith : 0<t) hz
  have hlogt := Real.log_nonneg (show 1 ≤ t by linarith)
  exact (div_le_div_of_nonneg_left (mul_nonneg (by linarith) (by linarith)) hlog hleft).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hright (by linarith)) hlog.le)

/-- Certifying discrete consecutive-product extrema suffices at every real endpoint. -/
theorem partial_on_interval {Z ε R : ℝ} (he : 0≤ε)
    (hb : BoundedEndpoints Z ε R) {z u : ℝ} (hz : Z ≤ z) (hr : z ≤ R) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+ε)*Real.log z / Real.log u := by
  classical
  let S := primeWindow u z
  by_cases h : S.Nonempty
  · let p := S.min' h
    let q := S.max' h
    have hpm : p ∈ S := Finset.min'_mem _ _
    have hqm : q ∈ S := Finset.max'_mem _ _
    obtain ⟨hp,hup,hpz⟩ := mem_primeWindow.mp hpm
    obtain ⟨hq,_,hqz⟩ := mem_primeWindow.mp hqm
    have hp3 : 3≤p := by exact_mod_cast (hu.trans hup)
    have hpq : p≤q := Finset.min'_le _ _ hqm
    have hlogp := Real.log_pos (show 1<(p:ℝ) by linarith)
    by_cases hc : (q:ℝ)<Z
    · have hset : S = primeWindow p Z := by
        ext a
        constructor
        · intro ha
          have ham := mem_primeWindow.mp ha
          have hpa : p ≤ a := Finset.min'_le _ _ ha
          have haq : a ≤ q := Finset.le_max' _ _ ha
          exact mem_primeWindow.mpr ⟨ham.1,by exact_mod_cast hpa,
            (show (a:ℝ)≤q by exact_mod_cast haq).trans_lt hc⟩
        · intro ha
          obtain ⟨hprime,hpa,haz⟩ := mem_primeWindow.mp ha
          exact mem_primeWindow.mpr ⟨hprime,hup.trans hpa,haz.trans_le hz⟩
      have hpZ : (p:ℝ)<Z := (show (p:ℝ)≤q by exact_mod_cast hpq).trans_lt hc
      have hprod : partialMertensProduct u z = partialMertensProduct p Z := by
        unfold partialMertensProduct
        rw [show primeWindow u z = _ from hset]
      rw [hprod]
      exact (hb.1 p hp hp3 hpZ).trans_le (bounded_ratio_mono he hu hup hpZ.le hz)
    · have hset : S = primeWindow p (q+1:ℕ) := by
        ext a
        constructor
        · intro ha
          have hpa : p ≤ a := Finset.min'_le _ _ ha
          have haq : a < q+1 := Nat.lt_succ_of_le (Finset.le_max' _ _ ha)
          exact mem_primeWindow.mpr ⟨(mem_primeWindow.mp ha).1,by exact_mod_cast hpa,by exact_mod_cast haq⟩
        · intro ha
          obtain ⟨hap,hpa,hbound⟩ := mem_primeWindow.mp ha
          have haq : a < q+1 := by exact_mod_cast hbound
          exact mem_primeWindow.mpr ⟨hap,hup.trans hpa,
            (show (a:ℝ)≤q by exact_mod_cast Nat.le_of_lt_succ haq).trans_lt hqz⟩
      have hprod : partialMertensProduct u z = partialMertensProduct p (q+1:ℕ) := by
        unfold partialMertensProduct
        rw [show primeWindow u z = _ from hset]
      rw [hprod]
      have h1 := hb.2 p q hp hq hp3 hpq (le_of_not_gt hc) (hqz.trans_le hr)
      have h2  := bounded_ratio_mono he hu hup (show (p:ℝ)≤q by exact_mod_cast hpq) (le_refl _)
      have hlog := Real.log_lt_log (show 0<(q:ℝ) by exact_mod_cast hq.pos) hqz
      exact (h1.trans h2).trans_lt (div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left hlog (by linarith)) (Real.log_pos (by linarith)))
  · have hS : primeWindow u z = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [partialMertensProduct,hS,Finset.prod_empty]
    have hl := Real.log_lt_log (show 0<u by linarith) huz
    have hu1 := Real.log_pos (show 1<u by linarith)
    apply (lt_div_iff₀ hu1).mpr
    nlinarith only [hl,hu1,mul_nonneg he (le_of_lt (hu1.trans hl))]

theorem partial_interval_109480 {z u : ℝ} (hz : 7080 ≤ z) (hr : z ≤ 109480) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+113/100000)*Real.log z / Real.log u := by
  apply partial_on_interval (by norm_num : (0:ℝ) ≤ 113/100000) _ hz hr hu huz
  constructor
  · intro p hp hp3 h; exact start_7080 hp hp3 (by exact_mod_cast h)
  · intro p q hp hq hp3 hpq hl hh
    exact jumps_109480 hp hq hp3 hpq (by exact_mod_cast hl) (by exact_mod_cast hh)

end Subcubic.Pass110
