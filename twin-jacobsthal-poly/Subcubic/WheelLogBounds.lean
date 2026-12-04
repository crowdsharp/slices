import Subcubic.WheelBlockEndpoints

/-! The three uniform wheel estimates in Lemma 4.5. -/
namespace Subcubic
open scoped BigOperators

theorem wheel_reciprocal_log_lower {W V : ℝ} {B p : ℕ} {R : Finset ℕ}
    (hV : 0 < V) (hWV : V ≤ W) (hB : 0 < B) (hp : 2 ≤ p)
    (hW : 2*(B:ℝ)*p^2 ≤ W)
    (hR : ∀ r ∈ R, 0 < r ∧ r ≤ B ∧ r.Coprime B)
    (hcover : ∀ q : ℕ, q.Prime → q < p → q ∣ B) :
    ((R.card:ℝ)/B) * Real.log ((p:ℝ)*V/(V+2*B*p^2)) ≤
      wheelReciprocalSum W p := by
  have hW0 := hV.trans_le hWV
  have hp0 : 0 < p := by omega
  have hsum := wheel_blocks_lower_bound (lo := wheelBlockLo W B p)
    (hi := wheelBlockHi W B p) (R := R)
    (fun r hr => ⟨(hR r hr).1,(hR r hr).2.1⟩)
    (fun k hk r hr => wheel_block_member hW0.le hB hp0 hk
      ⟨(hR r hr).1,(hR r hr).2.1⟩ (hR r hr).2.2 hcover)
  have hlog := harmonic_block_log_lower (wheel_block_endpoints_order hB hp hW)
  have hratio := (wheel_ratio_mono hV hWV hB hp0).trans
    (wheel_block_ratio_lower hW0 hB hp0)
  have hpos : (0:ℝ) < (p:ℝ)*V/(V+2*B*p^2) := by positivity
  have hl := (Real.log_le_log hpos hratio).trans hlog
  exact (mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ (R.card:ℝ)/B)).trans hsum

theorem wheel_three_log_lower {W : ℝ} (hW : 3721 ≤ W) :
    (1/2:ℝ)*Real.log (11163/3757) ≤ wheelReciprocalSum W 3 := by
  have h := wheel_reciprocal_log_lower (V := 3721) (B := 2) (p := 3)
    (R := {1}) (by norm_num) hW (by omega) (by omega) (by norm_num; linarith)
    (by norm_num <;> decide)
    (by intro q hq hqp; have := hq.two_le; interval_cases q <;> norm_num)
  norm_num at h ⊢
  exact h

theorem wheel_five_log_lower {W : ℝ} (hW : 3721 ≤ W) :
    (1/3:ℝ)*Real.log (18605/4021) ≤ wheelReciprocalSum W 5 := by
  have h := wheel_reciprocal_log_lower (V := 3721) (B := 6) (p := 5)
    (R := {1,5}) (by norm_num) hW (by omega) (by omega) (by norm_num; linarith)
    (by norm_num <;> decide)
    (by intro q hq hqp; have := hq.two_le; interval_cases q <;> norm_num at hq ⊢)
  norm_num at h ⊢
  exact h

theorem wheel_seven_log_lower {W : ℝ} (hW : 3721 ≤ W) :
    (4/15:ℝ)*Real.log (26047/6661) ≤ wheelReciprocalSum W 7 := by
  have h := wheel_reciprocal_log_lower (V := 3721) (B := 30) (p := 7)
    (R := {1,7,11,13,17,19,23,29}) (by norm_num) hW (by omega) (by omega)
    (by norm_num; linarith)
    (by norm_num <;> decide)
    (by intro q hq hqp; have := hq.two_le; interval_cases q <;> norm_num at hq ⊢)
  norm_num at h ⊢
  exact h

end Subcubic
