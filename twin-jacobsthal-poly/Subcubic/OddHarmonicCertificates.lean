import Subcubic.OddHarmonicTail

/-! Integer downward rounding for exact harmonic lower certificates. -/
namespace Subcubic

def oddScaledBlock (scale start : ℕ) : ℕ → ℕ
  | 0 => 0
  | len+1 => oddScaledBlock scale start len + scale/(2*(start+len)+1)

theorem oddScaledBlock_step {scale start len v w : ℕ}
    (hb : oddScaledBlock scale start len = v)
    (ht : scale/(2*(start+len)+1) = w) :
    oddScaledBlock scale start (len+1) = v+w := by
  rw [oddScaledBlock, hb, ht]

theorem oddScaledBlock_add (scale start a b : ℕ) :
    oddScaledBlock scale start (a+b) =
      oddScaledBlock scale start a + oddScaledBlock scale (start+a) b := by
  induction b with
  | zero => simp [oddScaledBlock]
  | succ b ih =>
    change oddScaledBlock scale start (a+b+1) =
      oddScaledBlock scale start a + oddScaledBlock scale (start+a) (b+1)
    rw [oddScaledBlock, oddScaledBlock, ih]
    simp only [Nat.add_assoc]

theorem oddScaledBlock_join {scale start a b v w : ℕ}
    (ha : oddScaledBlock scale start a = v)
    (hb : oddScaledBlock scale (start+a) b = w) :
    oddScaledBlock scale start (a+b) = v+w := by
  rw [oddScaledBlock_add, ha, hb]

theorem oddScaledBlock_lower (scale start len : ℕ) (hs : 0 < scale) :
    (oddScaledBlock scale start len:ℝ)/(scale:ℝ) ≤
      (oddHarmonic (start+len):ℝ)-(oddHarmonic start:ℝ) := by
  have hsR : (0:ℝ) < scale := by exact_mod_cast hs
  induction len with
  | zero => simp [oddScaledBlock]
  | succ len ih =>
    have hd : (0:ℝ) < (2*(start+len)+1:ℕ) := by positivity
    have ht := (div_le_div_of_nonneg_right
      (Nat.cast_div_le (m := scale) (n := 2*(start+len)+1) :
        ((scale/(2*(start+len)+1):ℕ):ℝ) ≤ (scale:ℝ)/(2*(start+len)+1:ℕ)) hsR.le)
    have he : ((scale:ℝ)/(2*(start+len)+1:ℕ))/(scale:ℝ) =
        1/(2*(start+len)+1:ℕ) := by field_simp <;> ring
    rw [he] at ht
    change (oddScaledBlock scale start (len+1):ℝ)/(scale:ℝ) ≤
      (oddHarmonic (start+len+1):ℝ)-(oddHarmonic start:ℝ)
    rw [oddScaledBlock, Nat.cast_add, add_div, oddHarmonic_succ]
    push_cast
    push_cast at ht
    linarith

theorem oddScaledBlock_zero_lower {scale len v : ℕ} (hs : 0 < scale)
    (hv : oddScaledBlock scale 0 len = v) :
    (v:ℝ)/(scale:ℝ) ≤ (oddHarmonic len:ℝ) := by
  have h := oddScaledBlock_lower scale 0 len hs
  rw [hv] at h
  simpa [oddHarmonic] using h

attribute [irreducible] oddScaledBlock

end Subcubic
