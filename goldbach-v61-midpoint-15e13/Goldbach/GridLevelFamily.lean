import Goldbach.GridSmallLevel
import Mathlib.Data.Real.Sqrt

/-! One allocation controls every integer square-root level q>=5.
Both a purely integer envelope and the source's real square-root envelope
are supported. The enclosing interval remains a certified input. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
open FixedPoint Logarithm InPlaceDP ArithmeticSupports

def level (D S q : ℕ) : ℕ := max 1 (Nat.sqrt (D/(q*S)))
def globalLevel (D S : ℕ) : ℕ := max 25 (Nat.sqrt (D/(5*S)))

theorem level_ge_one (D S q : ℕ) : 1 ≤ level D S q := Nat.le_max_left _ _

theorem globalLevel_ge_twentyfive (D S : ℕ) : 25 ≤ globalLevel D S := Nat.le_max_left _ _

theorem level_le_global (D : ℕ) {S q : ℕ} (hS : 0 < S) (hq : 5 ≤ q) :
    level D S q ≤ globalLevel D S := by
  unfold level globalLevel
  apply max_le
  · exact (by norm_num : 1 ≤ (25 : ℕ)).trans (Nat.le_max_left _ _)
  · apply le_trans _ (Nat.le_max_right _ _)
    apply Nat.sqrt_le_sqrt
    exact Nat.div_le_div_left (Nat.mul_le_mul_right S hq) (by omega)

theorem nat_div_le_real (D : ℕ) {d : ℕ} (hd : 0 < d) :
    (D/d : ℕ) ≤ (D : ℝ)/(d : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
  exact_mod_cast Nat.div_mul_le_self D d

theorem level_le_real_envelope (D : ℕ) {S q : ℕ} (hS : 0 < S) (hq : 5 ≤ q) :
    (level D S q : ℝ) ≤ max 25 (Real.sqrt ((D : ℝ)/(5*(S : ℝ)))) := by
  apply le_trans (by exact_mod_cast level_le_global D hS hq :
    (level D S q : ℝ) ≤ (globalLevel D S : ℝ))
  unfold globalLevel
  rw [Nat.cast_max]
  apply max_le_max (by norm_num)
  apply le_trans Real.nat_sqrt_le_real_sqrt
  apply Real.sqrt_le_sqrt
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    nat_div_le_real D (by omega : 0 < 5*S)

theorem level_family_arrays (s : ℤ) (hs : 0 < s) (ps : List ℕ) (hps : ps.Nodup)
    (hp : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p) (D : ℕ) {S q : ℕ} (hS : 0 < S) (hq : 5 ≤ q) :
    let B := budget paperGrid (lnInteger (globalLevel D S))
    let w := level D S q
    (prefixSum (lowerArray s B ps) (sourceLowerCut B w) : ℝ)/(s : ℝ) ≤ J ps.toFinset (w : ℝ) ∧
    Q ps.toFinset (w : ℝ) ≤ (prefixSum (upperArray s B ps) (sourceUpperCut B w) : ℝ)/(s : ℝ) :=
  source_arrays s hs ps hps hp (level_ge_one D S q) (level_le_global D hS hq)

theorem real_envelope_arrays (s : ℤ) (hs : 0 < s) (ps : List ℕ) (hps : ps.Nodup)
    (hp : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p) (D : ℕ) {S q : ℕ} (hS : 0 < S) (hq : 5 ≤ q)
    {V : ℝ} (hV : max 25 (Real.sqrt ((D : ℝ)/(5*(S : ℝ)))) ≤ V)
    {Imax : Interval} (hmax : Contains (10^15) Imax (Real.log V)) :
    let B := budget paperGrid Imax
    let w := level D S q
    (prefixSum (lowerArray s B ps) (sourceLowerCut B w) : ℝ)/(s : ℝ) ≤ J ps.toFinset (w : ℝ) ∧
    Q ps.toFinset (w : ℝ) ≤ (prefixSum (upperArray s B ps) (sourceUpperCut B w) : ℝ)/(s : ℝ) :=
  source_arrays_from_global s hs ps hps hp (level_ge_one D S q)
    ((level_le_real_envelope D hS hq).trans hV) hmax

end LogGridDP
end Goldbach
