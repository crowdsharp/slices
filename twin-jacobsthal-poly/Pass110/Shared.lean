import Pass110.Consequences
import Pass110.J7080
import Pass110.J11176
import Pass110.J27560
import Pass110.J43944
import Pass110.J60328
import Pass110.J76712
import Pass110.J93096
namespace Subcubic.Pass110
open Oppermann
theorem ledger109480 : LedgerValid 109480 ⟨48374366454787771,48374367054616537,11603497116012301602,11603497201572915576,561396804770185759408257417671476768,true⟩ := by
  have h := initialLedger
  have h := jumpBand7080 h
  have h := jumpBand11176 h
  have h := jumpBand27560 h
  have h := jumpBand43944 h
  have h := jumpBand60328 h
  have h := jumpBand76712 h
  have h := jumpBand93096 h
  exact h

theorem shared_partial (h : PartialMertensInput 100000 (7/25000)) :
    PartialMertensInput 7080 (113/100000) :=
  partial_7080_of_stronger_tail ledger109480 rfl (by norm_num) (by norm_num) h

theorem jumps_109480 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hpq : p ≤ q)
    (hz : 7080 ≤ q) (hr : q < 109480) :
    partialMertensProduct p (q+1:ℕ) ≤ (1+113/100000)*Real.log q / Real.log p :=
  checked_jump_product ledger109480 rfl hp hq hp3 hpq hz hr

end Subcubic.Pass110
