import Goldbach.GridIntegerLogs
import Goldbach.InPlaceCertificates

/-! Prime and cutoff indices are computed from certified integer logarithms.
These certificates discharge the log-bin premises of the bounded-array DP. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
open FixedPoint Logarithm InPlaceDP LogDP ArithmeticSupports

def lowerArray (s : ℤ) (B : ℕ) (ps : List ℕ) : Buffer :=
  run false s (B+1) (factors ps primeHigh (fun _ => 2) (fun p => (p : ℤ)-2))
def upperArray (s : ℤ) (B : ℕ) (ps : List ℕ) : Buffer :=
  run true s (B+1) (factors ps primeLow (fun p => 2*((p : ℤ)+1)) (fun p => (p : ℤ)-2))

theorem lowerArray_size (s : ℤ) (B : ℕ) (ps : List ℕ) : (lowerArray s B ps).size = B+1 :=
  run_size _ _ _ _

theorem upperArray_size (s : ℤ) (B : ℕ) (ps : List ℕ) : (upperArray s B ps).size = B+1 :=
  run_size _ _ _ _

theorem lowerArray_J (s : ℤ) (hs : 0 < s) (B : ℕ) (ps : List ℕ) (hps : ps.Nodup)
    (hp : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    {I : Interval} (hI : Contains (10^15) I (Real.log W)) :
    (prefixSum (lowerArray s B ps) (lowerCut paperGrid B I) : ℝ)/(s : ℝ) ≤ J ps.toFinset W := by
  apply lower_array_J s hs ps hps primeHigh (lowerCut_in_range _ _ _)
    (fun p h => ⟨(hp p h).1,by have := (hp p h).2; omega⟩)
    (delta_pos paperGrid).le (by linarith)
  · intro p h
    exact primeHigh_sound (by have := (hp p h).2; omega)
  · exact lowerCut_sound paperGrid B hI (Real.log_nonneg hW)

theorem upperArray_Q (s : ℤ) (hs : 0 < s) (B : ℕ) (ps : List ℕ) (hps : ps.Nodup)
    (hp : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p) {W : ℝ}
    {I : Interval} (hI : Contains (10^15) I (Real.log W))
    (hcap : Real.log W ≤ delta paperGrid*(B : ℝ)) :
    Q ps.toFinset W ≤ (prefixSum (upperArray s B ps) (upperCut paperGrid B I) : ℝ)/(s : ℝ) := by
  apply upper_array_Q s hs ps hps primeLow (upperCut_in_range _ _ _)
    (fun p h => ⟨(hp p h).1,by have := (hp p h).2; omega⟩) (delta_pos paperGrid)
  · intro p h
    exact primeLow_sound (by have := (hp p h).2; omega)
  · exact upperCut_sound paperGrid B hI hcap

theorem arrays_from_global (s : ℤ) (hs : 0 < s) (ps : List ℕ) (hps : ps.Nodup)
    (hp : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p) {W V : ℝ} (hW : 1 ≤ W) (hWV : W ≤ V)
    {I Imax : Interval} (hI : Contains (10^15) I (Real.log W))
    (hmax : Contains (10^15) Imax (Real.log V)) :
    let B := budget paperGrid Imax
    (prefixSum (lowerArray s B ps) (lowerCut paperGrid B I) : ℝ)/(s : ℝ) ≤ J ps.toFinset W ∧
    Q ps.toFinset W ≤ (prefixSum (upperArray s B ps) (upperCut paperGrid B I) : ℝ)/(s : ℝ) := by
  dsimp only
  refine ⟨lowerArray_J s hs _ ps hps hp hW hI,upperArray_Q s hs _ ps hps hp hI ?_⟩
  exact budget_sound paperGrid hmax (Real.log_le_log (by linarith) hWV)

theorem integer_arrays (s : ℤ) (hs : 0 < s) (ps : List ℕ) (hps : ps.Nodup)
    (hp : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p) {w v : ℕ} (hw : 1 ≤ w) (hwv : w ≤ v) :
    let B := budget paperGrid (lnInteger v)
    (prefixSum (lowerArray s B ps) (lowerCut paperGrid B (lnInteger w)) : ℝ)/(s : ℝ) ≤
      J ps.toFinset (w : ℝ) ∧
    Q ps.toFinset (w : ℝ) ≤
      (prefixSum (upperArray s B ps) (upperCut paperGrid B (lnInteger w)) : ℝ)/(s : ℝ) :=
  arrays_from_global s hs ps hps hp (by exact_mod_cast hw) (by exact_mod_cast hwv)
    (lnInteger_sound (by omega)) (lnInteger_sound (by omega))

end LogGridDP
end Goldbach
