import Pass107.PrimeEndpoints

namespace Subcubic.Pass107
open Oppermann Filter Set
open scoped Topology

theorem prime_endpoints_of_partial {Z ε : ℝ} (h : PartialMertensInput Z ε) :
    PrimeEndpointBounds Z ε := by
  constructor
  · intro p _ hp hpZ
    exact h Z p le_rfl (by exact_mod_cast hp) hpZ
  · intro p q _ hq hp hpq hz
    have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hc : ContinuousAt (fun t : ℝ => (1+ε)*Real.log t / Real.log p) q :=
      (continuousAt_const.mul (Real.continuousAt_log hq0)).div_const _
    apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi (q:ℝ)))
    filter_upwards [Ioo_mem_nhdsGT (show (q:ℝ)<q+1 by linarith)] with t ht
    have hpt := (show (p:ℝ) ≤ q by exact_mod_cast hpq).trans_lt ht.1
    have hset : primeWindow p (q+1:ℕ) = primeWindow p t := by
      ext a
      simp only [mem_primeWindow]
      constructor
      · rintro ⟨ha, hl, hu⟩
        have hau : a < q+1 := by exact_mod_cast hu
        exact ⟨ha,hl,(show (a:ℝ) ≤ q by exact_mod_cast Nat.le_of_lt_succ hau).trans_lt ht.1⟩
      · rintro ⟨ha, hl, hu⟩
        exact ⟨ha,hl,by simpa only [Nat.cast_add,Nat.cast_one] using hu.trans ht.2⟩
    have heq : partialMertensProduct p (q+1:ℕ) = partialMertensProduct p t := by
      unfold partialMertensProduct
      rw [hset]
    rw [heq]
    exact (h t p (hz.trans ht.1.le) (by exact_mod_cast hp) hpt).le

theorem partial_iff_prime_endpoints {Z ε : ℝ} (he : 0 ≤ ε) :
    PartialMertensInput Z ε ↔ PrimeEndpointBounds Z ε :=
  ⟨prime_endpoints_of_partial, partial_of_prime_endpoints he⟩

end Subcubic.Pass107
