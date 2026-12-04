import Pass111.SievedWord
import Pass110.IntegerStep

namespace Subcubic.Pass111
open Oppermann Pass110

def densityPair (a word : ℕ) (s : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => s
  | k+1 =>
    let b := densityPair a word s k
    let n := a+k
    if word.testBit k then b else (b.1*(n-1)/n,b.2*(n-1)/n+1)

theorem pair_at_end {a w word : ℕ} {s : ℕ × ℕ} (ha : 7080 ≤ a)
    (hw : a+w ≤ 20000000) (hword : ∀ i < w, word.testBit i = (compositeWord a w trialPrimes).testBit i)
    (hlo : val s.1 ≤ sieveDensity a) (hhi : sieveDensity a ≤ val s.2) {k : ℕ} (hk : k ≤ w) :
    val (densityPair a word s k).1 ≤ sieveDensity (a+k : ℕ) ∧
    sieveDensity (a+k : ℕ) ≤ val (densityPair a word s k).2 := by
  induction k with
  | zero => exact ⟨hlo,hhi⟩
  | succ k ih =>
    obtain ⟨hl,hu⟩ := ih (by omega)
    have he := (hword k (by omega)).symm
    have spec := certified_word ha hw (i:=k) (by omega)
    rw [he] at spec
    cases h : word.testBit k with
    | false =>
      have hp := spec.mp h
      have hr : 0 ≤ 1-1/(↑(a+k):ℝ) :=
        sub_nonneg.mpr ((div_le_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_lt.le))
      rw [show a+(k+1) = (a+k)+1 by omega,density_step,if_pos hp]
      simp only [densityPair,h,Bool.false_eq_true,if_false]
      exact ⟨(density_round (a+k) _ (by omega)).1.trans (mul_le_mul_of_nonneg_left hl hr),
        (mul_le_mul_of_nonneg_left hu hr).trans (density_round (a+k) _ (by omega)).2⟩
    | true =>
      have hp : ¬(a+k).Prime := fun hp => by simpa [h] using spec.mpr hp
      rw [show a+(k+1) = (a+k)+1 by omega,density_step,if_neg hp]
      simpa only [densityPair,h,if_true] using And.intro hl hu

end Subcubic.Pass111
