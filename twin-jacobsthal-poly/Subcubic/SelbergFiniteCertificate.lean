import Subcubic.SelbergDenominator
import Subcubic.DyadicLogCertificate

/-! A finite rational certificate implies a bound on a whole real interval.
This is the bridge between kernel-checked integer arithmetic and Lemma 4.5. -/
namespace Subcubic

def SelbergCellCertificate (scale a b k : ℕ) (c : ℚ) : Prop :=
  0 < scale ∧ 0 < b ∧ 2^k ≤ b ∧
    c < 4*((selbergScaledPrefix scale a : ℚ)/scale-dyadicLogUpper k b/2)

instance (scale a b k : ℕ) (c : ℚ) : Decidable (SelbergCellCertificate scale a b k c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem selberg_cell_of_certificate {scale a b k : ℕ} {c : ℚ}
    (hc : SelbergCellCertificate scale a b k c) {W : ℝ}
    (hW : 0 < W) (hlo : (a:ℝ) ≤ W) (hhi : W ≤ b) :
    (c:ℝ) < 4*(oddSelbergDenominator W-Real.log W/2) := by
  rcases hc with ⟨hs,hb,hk,hc⟩
  have hJ := selbergScaledPrefix_lower_real hs hlo
  have hlog := (Real.log_le_log hW hhi).trans
    (dyadicLogUpper_bound (by exact_mod_cast hb : (0:ℚ)<b) k (by exact_mod_cast hk))
  have hcert := (Rat.cast_lt (K := ℝ)).mpr hc
  push_cast at hcert
  linarith

end Subcubic
