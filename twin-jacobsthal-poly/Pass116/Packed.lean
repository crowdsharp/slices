import Pass116.Raw
import Pass111.PackedBand

namespace Subcubic.Pass116
open Pass110 Pass111 Oppermann

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

private theorem divisors_eq : Mask115.divisors = trialPrimes := by decide +kernel

private theorem composite_eq (a w : ℕ) (ps : List ℕ) :
    Mask115.composite a w ps = compositeWord a w ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [Mask115.composite,compositeWord,ih]; rfl

private theorem pair_eq (a word : ℕ) (s : ℕ × ℕ) (w : ℕ) :
    Raw116.pair a word s w = densityPair a word s w := by
  induction w with
  | zero => rfl
  | succ k ih => simp only [Raw116.pair,densityPair,ih]

theorem rectangle_step {a w : ℕ} {s t : Ledger}
    (hd : Raw116.endpoint a w s.dlo s.dhi = (t.dlo,t.dhi))
    (ha : 100000 ≤ a) (hb : a+w ≤ 20000000)
    (h : FineValid a s) (hok : s.ok = true)
    (hl : (t.llo:ℚ)/precision ≤ lowerLog (a+w)) (hu : upperLog (a+w) ≤ (t.lhi:ℚ)/precision)
    (hp : s.peak ≤ t.peak) (hq : s.dhi*t.lhi ≤ t.peak)
    (hm : 25000*t.peak ≤ 25007*(t.dlo*s.llo)) : FineValid (a+w) t := by
  rw [Raw116.endpoint,divisors_eq,composite_eq,pair_eq] at hd
  exact packed_band ha hb h hok rfl hd hl hu hp hq hm

end Subcubic.Pass116
