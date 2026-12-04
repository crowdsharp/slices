import TwinJacobsthal.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic

/-! The finite algebraic monotonicity step in Lemma 3.3(2).
This does not assume or establish the analytic sieve estimates in Section 4.
The divisor expansion and construction of the signed weights remain separate.
-/
namespace TwinJacobsthal
open scoped BigOperators

variable {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- 1 plus the nonempty-subset contributions after division by the sieve density. -/
def normalizedMain (terms : Finset (Finset ι)) (theta : Finset ι → K)
    (odds : ι → K) : K := 1 + ∑ U ∈ terms, theta U * ∏ i ∈ U, odds i

/-- Nonpositive divisor sums reverse the effect of decreasing every local odds. -/
theorem normalizedMain_mono (terms : Finset (Finset ι)) (theta : Finset ι → K)
    (old new : ι → K)
    (ht : ∀ U ∈ terms, theta U ≤ 0)
    (hn : ∀ i, 0 ≤ new i) (hle : ∀ i, new i ≤ old i) :
    normalizedMain terms theta old ≤ normalizedMain terms theta new := by
  unfold normalizedMain
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro U hU
  have hp : (∏ i ∈ U, new i) ≤ ∏ i ∈ U, old i :=
    Finset.prod_le_prod (fun i _ => hn i) (fun i _ => hle i)
  exact mul_le_mul_of_nonpos_left hp (ht U hU)

/-- Moving a prime upward and using at most two classes decreases its density. -/
theorem shifted_density_le {p q nu : K}
    (hp : 0 < p) (hpq : p ≤ q) (hnu : 0 ≤ nu) (hnu2 : nu ≤ 2) :
    0 ≤ nu / q ∧ nu / q ≤ 2 / p := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  refine ⟨div_nonneg hnu (le_of_lt hq), ?_⟩
  calc
    nu / q ≤ 2 / q := div_le_div_of_nonneg_right hnu2 (le_of_lt hq)
    _ ≤ 2 / p := div_le_div_of_nonneg_left (by norm_num) hp hpq

/-- The odds function is increasing on [0,1). -/
theorem odds_mono {a b : K} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    0 ≤ a / (1 - a) ∧ a / (1 - a) ≤ b / (1 - b) := by
  have ha1 : a < 1 := lt_of_le_of_lt hab hb
  refine ⟨div_nonneg ha (by linarith), ?_⟩
  apply (div_le_div_iff₀ (by linarith : 0 < 1 - a) (by linarith : 0 < 1 - b)).mpr
  nlinarith

/-- The product of complementary densities moves in the opposite direction. -/
theorem sieve_density_mono (s : Finset ι) (old new : ι → K)
    (ho : ∀ i ∈ s, old i ≤ 1) (hle : ∀ i ∈ s, new i ≤ old i) :
    (∏ i ∈ s, (1 - old i)) ≤ ∏ i ∈ s, (1 - new i) := by
  apply Finset.prod_le_prod
  · intro i hi; exact sub_nonneg.mpr (ho i hi)
  · intro i hi; exact sub_le_sub_left (hle i hi) 1

/-- Multiplying the improved normalized main term by the improved density
preserves a positive lower main term. -/
theorem positive_main_term_transfer {Vold Vnew Mold Mnew : K}
    (hV : 0 ≤ Vold) (hVV : Vold ≤ Vnew) (hM : 0 ≤ Mold) (hMM : Mold ≤ Mnew) :
    Vold * Mold ≤ Vnew * Mnew := by
  exact mul_le_mul hVV hMM hM (le_trans hV hVV)

end TwinJacobsthal
