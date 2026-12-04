import Pass110.InitialLedger
import Pass109.Final
namespace Subcubic.Pass110
open Oppermann

theorem checked_jump_product {R : ℕ} {s : Ledger} (h : LedgerValid R s) (hok : s.ok = true)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p ≤ q)
    (hz : 7080 ≤ q) (hr : q < R) :
    partialMertensProduct p (q+1:ℕ) ≤ (1+113/100000)*Real.log q / Real.log p := by
  have hm := h.jumps hok q hq hz hr p hp hp3 hpq
  apply (le_div_iff₀ (Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast hp.one_lt))).mpr
  apply (mul_le_mul_left (sieveDensity_pos _)).mp
  rw [← mul_assoc,Pass106.density_cancel (Nat.cast_nonneg _) (by exact_mod_cast (by omega : p ≤ q+1))]
  linarith only [hm]

theorem partial_7080_of_stronger_tail {R : ℕ} {s : Ledger} {T ε : ℝ}
    (h : LedgerValid R s) (hok : s.ok = true) (hTR : T ≤ R) (hε : ε ≤ 113/100000)
    (ht : PartialMertensInput T ε) : PartialMertensInput 7080 (113/100000) := by
  apply Pass107.partial_of_prime_endpoints (by norm_num)
  constructor
  · intro p hp h3 hz
    exact start_7080 hp h3 (by exact_mod_cast hz)
  · intro p q hp hq h3 hpq hz
    by_cases hr : q < R
    · exact checked_jump_product h hok hp hq h3 hpq (by exact_mod_cast hz) hr
    have htail := (Pass107.prime_endpoints_of_partial ht).2 p q hp hq h3 hpq
      (hTR.trans (Nat.cast_le.mpr (le_of_not_gt hr)))
    apply htail.trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (Real.log_nonneg (by exact_mod_cast hq.one_lt.le))) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))

theorem all_finite_7080 {s : Ledger} (h : LedgerValid 20000000 s) (hok : s.ok = true)
    (last : 1000000*s.peak ≤ 1000069*(s.dlo*s.llo)) : Pass109.Finite7080 := by
  constructor
  · intro p hp h3 hpr
    have hpeak := h.prefixBound p hp h3 (by exact_mod_cast hpr)
    apply hpeak.trans
    have hn := productVal_mono last
    rw [show productVal (1000000*s.peak) = 1000000*productVal s.peak by unfold productVal; push_cast; ring,
        show productVal (1000069*(s.dlo*s.llo)) = 1000069*(val s.dlo*val s.llo)
          by rw [← val_mul]; unfold productVal; push_cast; ring] at hn
    have hh := mul_le_mul h.dlo h.llo (by unfold val; positivity) (sieveDensity_pos _).le
    norm_num only [Nat.cast_ofNat] at hh
    linarith only [hn,hh]
  · intro p hp h3 hz; exact start_7080 hp h3 (by exact_mod_cast hz)
  · intro p q hp hq h3 hpq hz hr
    exact checked_jump_product h hok hp hq h3 hpq (by exact_mod_cast hz) (by exact_mod_cast hr)

end Subcubic.Pass110
