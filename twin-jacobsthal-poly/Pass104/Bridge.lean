import Pass104.Low
import Pass104.High
import Pass104.Wheel
import Pass104.Deletion
import Pass104.Numeric

namespace Subcubic.Pass104
open Pass95 Pass96 Pass99 Oppermann

private def coefficientOK (j : ℕ) : Prop :=
  (Pass101.family j).density=Numeric.density j ∧ (Pass101.family j).error=Numeric.err j

private instance (j : ℕ) : Decidable (coefficientOK j) := by unfold coefficientOK; infer_instance

private theorem c0 : Numeric.AllRows coefficientOK 0 16 := by
  apply Numeric.of_fin
  decide +kernel

private theorem c16 : Numeric.AllRows coefficientOK 16 32 := by
  apply Numeric.of_fin
  decide +kernel

private theorem c32 : Numeric.AllRows coefficientOK 32 48 := by
  apply Numeric.of_fin
  decide +kernel

private theorem c48 : Numeric.AllRows coefficientOK 48 64 := by
  apply Numeric.of_fin
  decide +kernel

private theorem c64 : Numeric.AllRows coefficientOK 64 80 := by
  apply Numeric.of_fin
  decide +kernel

private theorem c80 : Numeric.AllRows coefficientOK 80 96 := by
  apply Numeric.of_fin
  decide +kernel

private theorem c96 : Numeric.AllRows coefficientOK 96 112 := by
  apply Numeric.of_fin
  decide +kernel

private theorem c112 : Numeric.AllRows coefficientOK 112 128 := by
  apply Numeric.of_fin
  decide +kernel

private theorem c128 : Numeric.AllRows coefficientOK 128 129 := by
  apply Numeric.of_fin
  decide +kernel

private theorem wheel_coefficients (n : Fin 129) : coefficientOK n := by
  exact (show Numeric.AllRows coefficientOK 0 129 from
    Numeric.join (Numeric.join (Numeric.join c0 c16) (Numeric.join c32 c48))
      (Numeric.join (Numeric.join c64 c80) (Numeric.join c96 (Numeric.join c112 c128))))
    n (Nat.zero_le _) n.isLt

/-- A separate table may be chosen for each closed subinterval. Its potential
charges variation only across prime bins at the same value of X. -/
theorem interval_deletion {t : Table} {i : Fin 8} {u : ℚ} {lo up : ℕ}
    (hc : Certified t u) (ha : (t.a:ℝ)=siftExponent i) (hk : (t.k:ℝ)=kTwo i)
    (m : ℕ → Numeric.Mode)
    (hcert : ∀ j : Fin 480, Numeric.Fits t j (lo*23025/10000) (up*23026/10000) (m j))
    (hm : PartialMertensInput 100000 (7/25000)) {x : ℝ} (hx : 1≤x)
    (hi : inWindow i (X x)) (hl : (10:ℝ)^lo≤X x) (hu : X x≤(10:ℝ)^up) :
    weightedDeletion i x ≤ 2*(u:ℝ)*countScale x := by
  let L : ℚ := lo*23025/10000
  let H : ℚ := up*23026/10000
  have h0 : 0<(10:ℝ)^lo := by positivity
  have hL : (L:ℝ)≤Real.log (X x) := by
    have hl' := Real.log_le_log h0 hl
    rw [Real.log_pow] at hl'
    have h := mul_le_mul_of_nonneg_left (by linarith only [rankin_log_ten_bounds.1] :
      23025/10000≤Real.log 10) (Nat.cast_nonneg lo)
    dsimp [L]; push_cast; linarith only [h,hl']
  have hH : Real.log (X x)≤(H:ℝ) := by
    have hu' := Real.log_le_log (h0.trans_le hl) hu
    rw [Real.log_pow] at hu'
    have h := mul_le_mul_of_nonneg_left (by linarith only [rankin_log_ten_bounds.2] :
      Real.log 10≤23026/10000) (Nat.cast_nonneg up)
    dsimp [H]; push_cast; linarith only [h,hu']
  apply deletion_of_cells hc ha hk hm hx hi
  intro j
  have fit : Numeric.Fits t j L H (m j) := hcert j
  cases he : m j with
  | low v =>
    rw [he] at fit
    obtain ⟨i,k,c,r⟩ := v
    exact Low.verified_cell (v := ⟨i,k,c,r⟩) hc ha hx hi hL (Or.inl hH) (by dsimp [H]; positivity) fit
  | high v =>
    rw [he] at fit
    obtain ⟨s,B,k,i⟩ := v
    exact High.verified_cell (v := ⟨s,B,k,i⟩) hc ha hm hx hi hL (Or.inl hH) fit
  | wheel k n =>
    rw [he] at fit
    apply Wheel.certified_bin (k := k) (w := Pass101.family n) hc ha hx hi hL hH
    unfold Pass101.Fits
    rw [(wheel_coefficients n).1,(wheel_coefficients n).2]
    exact fit

end Subcubic.Pass104
