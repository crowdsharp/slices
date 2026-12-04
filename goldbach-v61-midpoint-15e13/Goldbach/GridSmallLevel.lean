import Goldbach.GridArrayCertificates
import Goldbach.J0ContourBridge
import Goldbach.QArithmeticBridge

/-! The source's W<5 shortcut is exact: positive shifts leave bin zero
unchanged, and both arithmetic divisor sums equal one in this range. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
open FixedPoint Logarithm InPlaceDP LogDP ArithmeticSupports

theorem roundedBins_zero (u : Bool) (s : ℤ) (fs : List Factor)
    (hf : ∀ f ∈ fs, 0 < f.shift) : roundedBins u s fs 0 = s := by
  induction fs with
  | nil => cases u <;> simp [roundedBins,lowerBins,upperBins]
  | cons f fs ih =>
    rw [roundedBins_cons,roundedStep_below u f _ (hf f (by simp))]
    exact ih (fun g hg => hf g (by simp [hg]))

theorem run_zero_prefix (u : Bool) (s : ℤ) {n : ℕ} (hn : 0 < n) (fs : List Factor)
    (hf : ∀ f ∈ fs, 0 < f.shift) : prefixSum (run u s n fs) 0 = s := by
  simp only [prefixSum,Nat.zero_add,Finset.range_one,Finset.sum_singleton]
  rw [run_read u s n fs hn]
  exact roundedBins_zero u s fs.reverse (by simpa using hf)

theorem lowerArray_zero (s : ℤ) (B : ℕ) (ps : List ℕ)
    (hp : ∀ p ∈ ps, 5 ≤ p) : prefixSum (lowerArray s B ps) 0 = s := by
  apply run_zero_prefix false s (by omega)
  intro f hf
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hf
  exact primeHigh_pos (hp p hp')

theorem upperArray_zero (s : ℤ) (B : ℕ) (ps : List ℕ)
    (hp : ∀ p ∈ ps, 5 ≤ p) : prefixSum (upperArray s B ps) 0 = s := by
  apply run_zero_prefix true s (by omega)
  intro f hf
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hf
  exact primeLow_pos (hp p hp')

theorem small_level_exact (s : ℤ) (hs : 0 < s) (B : ℕ) (ps : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) (h5 : W < 5) :
    (prefixSum (lowerArray s B ps) 0 : ℝ)/(s : ℝ) = J ps.toFinset W ∧
    Q ps.toFinset W = (prefixSum (upperArray s B ps) 0 : ℝ)/(s : ℝ) := by
  have hP : ∀ p ∈ ps.toFinset, p.Prime ∧ 5 ≤ p := by simpa using hp
  rw [lowerArray_zero s B ps (fun p h => (hp p h).2),
    upperArray_zero s B ps (fun p h => (hp p h).2),
    J_eq_one_of_lt_five hP hW h5,Q_eq_one_of_lt_five hP hW h5,
    div_self (ne_of_gt (by exact_mod_cast hs : (0 : ℝ) < s))]
  exact ⟨rfl,rfl⟩

def sourceLowerCut (B w : ℕ) : ℕ :=
  if 5 ≤ w then lowerCut paperGrid B (lnInteger w) else 0
def sourceUpperCut (B w : ℕ) : ℕ :=
  if 5 ≤ w then upperCut paperGrid B (lnInteger w) else 0

theorem source_cuts_in_range (B w : ℕ) : sourceLowerCut B w < B+1 ∧ sourceUpperCut B w < B+1 := by
  unfold sourceLowerCut sourceUpperCut
  split_ifs
  · exact ⟨lowerCut_in_range _ _ _,upperCut_in_range _ _ _⟩
  · omega

theorem source_arrays_from_global (s : ℤ) (hs : 0 < s) (ps : List ℕ) (hps : ps.Nodup)
    (hp : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p) {w : ℕ} (hw : 1 ≤ w) {V : ℝ} (hwV : (w : ℝ) ≤ V)
    {Imax : Interval} (hmax : Contains (10^15) Imax (Real.log V)) :
    let B := budget paperGrid Imax
    (prefixSum (lowerArray s B ps) (sourceLowerCut B w) : ℝ)/(s : ℝ) ≤ J ps.toFinset (w : ℝ) ∧
    Q ps.toFinset (w : ℝ) ≤ (prefixSum (upperArray s B ps) (sourceUpperCut B w) : ℝ)/(s : ℝ) := by
  dsimp only
  unfold sourceLowerCut sourceUpperCut
  split_ifs with h5
  · exact arrays_from_global s hs ps hps hp (by exact_mod_cast hw) hwV
      (lnInteger_sound (by omega)) hmax
  · have h := small_level_exact s hs (budget paperGrid Imax) ps hp (W := (w : ℝ))
      (by exact_mod_cast hw) (by exact_mod_cast (show w < 5 by omega))
    exact ⟨h.1.le,h.2.le⟩

theorem source_arrays (s : ℤ) (hs : 0 < s) (ps : List ℕ) (hps : ps.Nodup)
    (hp : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p) {w v : ℕ} (hw : 1 ≤ w) (hwv : w ≤ v) :
    let B := budget paperGrid (lnInteger v)
    (prefixSum (lowerArray s B ps) (sourceLowerCut B w) : ℝ)/(s : ℝ) ≤ J ps.toFinset (w : ℝ) ∧
    Q ps.toFinset (w : ℝ) ≤ (prefixSum (upperArray s B ps) (sourceUpperCut B w) : ℝ)/(s : ℝ) := by
  dsimp only
  unfold sourceLowerCut sourceUpperCut
  split_ifs with h5
  · exact integer_arrays s hs ps hps hp hw hwv
  · have h := small_level_exact s hs (budget paperGrid (lnInteger v)) ps hp (W := (w : ℝ))
      (by exact_mod_cast hw) (by exact_mod_cast (show w < 5 by omega))
    exact ⟨h.1.le,h.2.le⟩

end LogGridDP
end Goldbach
