import Goldbach.WeightDecay
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

open scoped BigOperators
noncomputable section
namespace Goldbach

/-- Richert's nonnegative logarithmic penalty; cutoff terms vanish automatically. -/
def richert (L : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ m.primeFactors, max 0 (1 - Real.log p / L)

theorem richert_nonneg (L : ℝ) (m : ℕ) : 0 ≤ richert L m := by
  exact Finset.sum_nonneg (fun p _ => le_max_left _ _)

theorem sum_positive_parts_lower {ι : Type*} (S : Finset ι) (t : ι → ℝ) :
    (S.card : ℝ) - (∑ p ∈ S, t p) ≤ ∑ p ∈ S, max 0 (1 - t p) := by
  calc
    (S.card : ℝ) - (∑ p ∈ S, t p) = ∑ p ∈ S, (1 - t p) := by
      rw [Finset.sum_sub_distrib]; simp
    _ ≤ _ := Finset.sum_le_sum (fun p _ => le_max_right _ _)

/-- The logarithmic factor identity requires squarefreeness when distinct factors are used. -/
theorem squarefree_log_factors {m : ℕ} (hm : Squarefree m) :
    (∑ p ∈ m.primeFactors, Real.log p) = Real.log m := by
  rw [← Real.log_prod]
  · have h := Nat.prod_primeFactors_of_squarefree hm
    congr 1
    simpa only [Nat.cast_prod] using congrArg (fun n : ℕ => (n : ℝ)) h
  · intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

/-- Main combinatorial Richert inequality, with Omega correctly counting multiplicity. -/
theorem richert_lower {m : ℕ} (hm : Squarefree m) (L : ℝ) :
    (bigOmega m : ℝ) - Real.log m / L ≤ richert L m := by
  have h := sum_positive_parts_lower m.primeFactors (fun p => Real.log p / L)
  simp_rw [div_eq_mul_inv] at h ⊢
  rw [← Finset.sum_mul, squarefree_log_factors hm] at h
  have hc : m.primeFactors.card = bigOmega m := littleOmega_eq_bigOmega hm
  rwa [hc] at h

theorem richert_single_cap {m r : ℕ} (hm : Squarefree m) (L : ℝ)
    (h : richert L m < ((r : ℝ) + 1) - Real.log m / L) : bigOmega m ≤ r := by
  have hl := richert_lower hm L
  have hc : (bigOmega m : ℝ) < (r : ℝ) + 1 := by linarith
  have hcNat : bigOmega m < r + 1 := by exact_mod_cast hc
  omega

theorem richert_total_cap {a b r : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (L : ℝ) (h : richert L a + richert L b <
      ((r : ℝ) + 1) - (Real.log a + Real.log b) / L) :
    bigOmega (a*b) ≤ r := by
  have hla := richert_lower ha L
  have hlb := richert_lower hb L
  rw [bigOmega_mul ha.ne_zero hb.ne_zero]
  have hc : ((bigOmega a + bigOmega b : ℕ) : ℝ) < (r : ℝ) + 1 := by
    push_cast
    rw [add_div] at h
    linarith
  have hcNat : bigOmega a + bigOmega b < r + 1 := by exact_mod_cast hc
  omega

/-- Separate caps follow from one positive two-sided score. -/
theorem positive_score_caps {a b ra rb : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (L Ca Cb bad : ℝ)
    (hCa : Ca = ((ra : ℝ)+1) - Real.log a / L)
    (hCb : Cb = ((rb : ℝ)+1) - Real.log b / L)
    (hCa_pos : 0 < Ca) (hCb_pos : 0 < Cb) (hbad : 0 ≤ bad)
    (hscore : 0 < 1 - richert L a / Ca - richert L b / Cb - bad) :
    bigOmega a ≤ ra ∧ bigOmega b ≤ rb := by
  have hfa := richert_nonneg L a
  have hfb := richert_nonneg L b
  have hqa : 0 ≤ richert L a / Ca := div_nonneg hfa hCa_pos.le
  have hqb : 0 ≤ richert L b / Cb := div_nonneg hfb hCb_pos.le
  have hla : richert L a < Ca := (div_lt_one hCa_pos).mp (by linarith)
  have hlb : richert L b < Cb := (div_lt_one hCb_pos).mp (by linarith)
  rw [hCa] at hla
  rw [hCb] at hlb
  exact ⟨richert_single_cap ha L hla, richert_single_cap hb L hlb⟩

/-- Deleting bad candidates with an integer penalty at least one is logically sound. -/
theorem positive_score_excludes_bad {x y bad : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < 1-x-y-bad) : bad < 1 := by linarith

end Goldbach
