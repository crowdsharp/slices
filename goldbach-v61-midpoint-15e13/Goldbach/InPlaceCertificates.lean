import Goldbach.InPlaceLogDP
import Goldbach.ArithmeticCertificates

/-! Arithmetic certificates from executable bounded arrays. Buffer capacity
and logarithmic projections remain explicit; no out-of-range bin is accepted. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace InPlaceDP
open LogDP ArithmeticSupports

theorem factors_reverse (ps : List ℕ) (k : ℕ → ℕ) (num den : ℕ → ℤ) :
    (factors ps k num den).reverse = factors ps.reverse k num den := by
  simp [factors]

theorem lower_array_divisor (s : ℤ) (hs : 0 < s) (ps : List ℕ) (hps : ps.Nodup)
    (k : ℕ → ℕ) (num den : ℕ → ℤ) {δ W : ℝ} {B n : ℕ} (hcap : B < n)
    (hnd : ∀ p ∈ ps, 0 ≤ num p ∧ 0 < den p)
    (hp : ∀ p ∈ ps, p.Prime) (hδ : 0 ≤ δ) (hW : 0 < W)
    (hk : ∀ p ∈ ps, Real.log (p : ℝ) ≤ δ*(k p : ℝ))
    (hB : δ*(B : ℝ) ≤ Real.log W) :
    (prefixSum (run false s n (factors ps k num den)) B : ℝ)/(s : ℝ) ≤
      divisorSum ps.toFinset (fun p => (num p : ℝ)/(den p : ℝ)) W := by
  rw [run_prefix false s n _ hcap,factors_reverse]
  simpa only [roundedBins,Bool.false_eq_true,if_false,List.toFinset_reverse] using
    lower_divisor_certificate s hs ps.reverse (by simpa using hps) k num den
      (by simpa using hnd) (by simpa using hp) hδ hW (by simpa using hk) hB

theorem upper_array_divisor (s : ℤ) (hs : 0 < s) (ps : List ℕ) (hps : ps.Nodup)
    (k : ℕ → ℕ) (num den : ℕ → ℤ) {δ W : ℝ} {B n : ℕ} (hcap : B < n)
    (hnd : ∀ p ∈ ps, 0 ≤ num p ∧ 0 < den p)
    (hp : ∀ p ∈ ps, p.Prime) (hδ : 0 < δ)
    (hk : ∀ p ∈ ps, δ*(k p : ℝ) ≤ Real.log (p : ℝ))
    (hB : Real.log W ≤ δ*(B : ℝ)) :
    divisorSum ps.toFinset (fun p => (num p : ℝ)/(den p : ℝ)) W ≤
      (prefixSum (run true s n (factors ps k num den)) B : ℝ)/(s : ℝ) := by
  rw [run_prefix true s n _ hcap,factors_reverse]
  simpa only [roundedBins,if_true,List.toFinset_reverse] using
    upper_divisor_certificate s hs ps.reverse (by simpa using hps) k num den
      (by simpa using hnd) (by simpa using hp) hδ (by simpa using hk) hB

theorem lower_array_J (s : ℤ) (hs : 0 < s) (ps : List ℕ) (hps : ps.Nodup)
    (k : ℕ → ℕ) {δ W : ℝ} {B n : ℕ} (hcap : B < n)
    (hp : ∀ p ∈ ps, p.Prime ∧ 2 < p) (hδ : 0 ≤ δ) (hW : 0 < W)
    (hk : ∀ p ∈ ps, Real.log (p : ℝ) ≤ δ*(k p : ℝ))
    (hB : δ*(B : ℝ) ≤ Real.log W) :
    (prefixSum (run false s n (factors ps k (fun _ => 2) (fun p => (p : ℤ)-2))) B : ℝ)/
      (s : ℝ) ≤ J ps.toFinset W := by
  rw [run_prefix false s n _ hcap,factors_reverse]
  simpa only [roundedBins,Bool.false_eq_true,if_false,List.toFinset_reverse] using
    lower_J_certificate s hs ps.reverse (by simpa using hps) k
      (by simpa using hp) hδ hW (by simpa using hk) hB

theorem upper_array_Q (s : ℤ) (hs : 0 < s) (ps : List ℕ) (hps : ps.Nodup)
    (k : ℕ → ℕ) {δ W : ℝ} {B n : ℕ} (hcap : B < n)
    (hp : ∀ p ∈ ps, p.Prime ∧ 2 < p) (hδ : 0 < δ)
    (hk : ∀ p ∈ ps, δ*(k p : ℝ) ≤ Real.log (p : ℝ))
    (hB : Real.log W ≤ δ*(B : ℝ)) :
    Q ps.toFinset W ≤
      (prefixSum (run true s n (factors ps k (fun p => 2*((p : ℤ)+1))
        (fun p => (p : ℤ)-2))) B : ℝ)/(s : ℝ) := by
  rw [run_prefix true s n _ hcap,factors_reverse]
  simpa only [roundedBins,if_true,List.toFinset_reverse] using
    upper_Q_certificate s hs ps.reverse (by simpa using hps) k
      (by simpa using hp) hδ (by simpa using hk) hB

end InPlaceDP
end Goldbach
