import Pass111.Rectangle
import Pass111.WordDensity
import Pass110.LogBounds
namespace Subcubic.Pass111
open Pass110 Oppermann

/-- A numerical certificate for a rectangle. All tests use exact natural or rational arithmetic. -/
theorem packed_band {a w word : ℕ} {s t : Ledger} (ha : 100000 ≤ a) (hw : a+w ≤ 20000000)
    (hs : FineValid a s) (hok : s.ok = true)
    (hword : compositeWord a w trialPrimes % 2^w = word)
    (hpair : densityPair a word (s.dlo,s.dhi) w = (t.dlo,t.dhi))
    (hl : (t.llo:ℚ)/precision ≤ lowerLog (a+w)) (hh : upperLog (a+w) ≤ (t.lhi:ℚ)/precision)
    (hp : s.peak ≤ t.peak) (hq : s.dhi*t.lhi ≤ t.peak)
    (hm : 25000*t.peak ≤ 25007*(t.dlo*s.llo)) : FineValid (a+w) t := by
  have hd := pair_at_end (s:=(s.dlo,s.dhi)) (by omega : 7080 ≤ a) hw (word:=word)
    (fun i hi => by rw [← hword,Nat.testBit_mod_two_pow]; simp [hi]) hs.coarse.dlo hs.coarse.dhi (le_refl w)
  rw [hpair] at hd
  have ht := log_bounds (a+w) (by omega)
  have hlow := (Rat.cast_le (K:=ℝ)).mpr hl
  have hhigh := (Rat.cast_le (K:=ℝ)).mpr hh
  push_cast at hlow hhigh
  apply rectangle ha (Nat.le_add_right _ _) hs hok hd.1 hd.2 (hlow.trans ht.1) (ht.2.trans hhigh) hp hq
  have hnum := productVal_mono hm
  rw [show productVal (25000*t.peak) = 25000*productVal t.peak by unfold productVal; push_cast; ring,
      show productVal (25007*(t.dlo*s.llo)) = 25007*(val t.dlo*val s.llo)
        by rw [← val_mul]; unfold productVal; push_cast; ring] at hnum
  linarith only [hnum]
end Subcubic.Pass111
