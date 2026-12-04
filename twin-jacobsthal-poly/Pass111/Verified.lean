import Pass111.Start100000
import Pass111.Fine100000
import Pass110.Bounded

namespace Subcubic.Pass111
open Oppermann Pass110

theorem fine_jump_product {R : ℕ} {s : Ledger} (h : FineValid R s) (hok : s.ok = true)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p ≤ q)
    (hz : 100000 ≤ q) (hr : q < R) :
    partialMertensProduct p (q+1:ℕ) ≤ (1+7/25000)*Real.log q / Real.log p := by
  have hm := h.jumps hok q hq hz hr p hp hp3 hpq
  apply (le_div_iff₀ (Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast hp.one_lt))).mpr
  apply (mul_le_mul_left (sieveDensity_pos _)).mp
  rw [← mul_assoc,Pass106.density_cancel (Nat.cast_nonneg _) (by exact_mod_cast (by omega : p ≤ q+1))]
  linarith only [hm]

theorem partial_interval_100000 {R : ℕ} {s : Ledger} (h : FineValid R s) (hok : s.ok = true)
    {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ R) (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u := by
  apply partial_on_interval (by norm_num : (0:ℝ) ≤ 7/25000) _ hz hr hu huz
  constructor
  · intro p hp hp3 hl; exact start_100000 hp hp3 (by exact_mod_cast hl)
  · intro p q hp hq hp3 hpq hl hh
    exact fine_jump_product h hok hp hq hp3 hpq (by exact_mod_cast hl) (by exact_mod_cast hh)

theorem subcubic_interval_109480 {z u : ℝ} (hz : 100000 ≤ z) (hr : z ≤ 109480)
    (hu : 3 ≤ u) (huz : u < z) :
    partialMertensProduct u z < (1+7/25000)*Real.log z / Real.log u :=
  partial_interval_100000 (fineBand100000 fine_initial) rfl hz (by exact_mod_cast hr) hu huz

/-- The same relative allowance may now start at the end of the certified band. -/
theorem tail_after_109480 (ht : PartialMertensInput 109480 (7/25000)) :
    PartialMertensInput 100000 (7/25000) := by
  intro z u hz hu huz
  by_cases hr : z ≤ 109480
  · exact subcubic_interval_109480 hz hr hu huz
  · exact ht z u (le_of_not_ge hr) hu huz

end Subcubic.Pass111
