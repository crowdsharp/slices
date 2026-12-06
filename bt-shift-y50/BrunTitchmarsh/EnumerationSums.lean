import BrunTitchmarsh.EnumerationSupport
import BrunTitchmarsh.FixedPoint
import BrunTitchmarsh.RealLevelSieve

/-! Exact multiplicative numerators and outward-rounded traversal sums.
The resulting enclosures apply to the original Selberg J and upsilon sums. -/
namespace BrunTitchmarsh
open Finset

def squarefreePsi (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (p + 1)

theorem squarefreePsi_one : squarefreePsi 1 = 1 := by simp [squarefreePsi]

theorem squarefreePsi_mul_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hc : p.Coprime n) : squarefreePsi (p * n) = (p + 1) * squarefreePsi n := by
  have hnot : p ∉ n.primeFactors := fun h =>
    (hp.coprime_iff_not_dvd.mp hc) (Nat.dvd_of_mem_primeFactors h)
  simp only [squarefreePsi, Nat.primeFactors_mul hp.ne_zero hn, hp.primeFactors]
  rw [Finset.prod_union (by simpa using hnot)]
  simp

theorem squarefree_totient_mul_prime {n p : ℕ} (hp : p.Prime) (hc : p.Coprime n) :
    (p * n).totient = (p - 1) * n.totient := by
  rw [Nat.totient_mul hc, Nat.totient_prime hp]

theorem squarefreePsi_div_totient {n : ℕ} (hn : Squarefree n) :
    (squarefreePsi n : ℝ) / n.totient =
      ∏ p ∈ n.primeFactors, ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
  have ht : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hn,
      Nat.div_self (Nat.pos_of_ne_zero hn.ne_zero), one_mul]
  rw [squarefreePsi, ht, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_add, Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]
  norm_num

def enumerationJLower (S W : ℕ) (ps : List ℕ) : ℕ :=
  ((prunedProducts W ps).map (fun n => roundDown S 1 n.totient)).sum

def enumerationUpsilonUpper (S W : ℕ) (ps : List ℕ) : ℕ :=
  ((prunedProducts W ps).map (fun n => roundUp S (squarefreePsi n) n.totient)).sum

theorem enumerationJLower_sound {M W S : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers M W ps) (hsort : ps.Pairwise (· < ·)) (hS : 0 < S) :
    (enumerationJLower S W ps : ℝ) / S ≤ selbergJ (sieveSupport M W) := by
  rw [enumerationJLower, prunedProducts_sum_eq_sieveSupport hc hsort,
    selbergJ_eq_reciprocal_totient (fun n hn => (mem_sieveSupport.mp hn).2.1)]
  simpa only [Nat.cast_one] using
    sum_roundDown_sound (sieveSupport M W) (fun _ => 1) Nat.totient hS (fun n hn =>
      Nat.totient_pos.mpr (Nat.pos_of_ne_zero (sieveSupport_nonzero hn)))

theorem enumerationUpsilonUpper_sound {M W S : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers M W ps) (hsort : ps.Pairwise (· < ·)) (hS : 0 < S) :
    sieveUpsilon (sieveSupport M W) ≤ (enumerationUpsilonUpper S W ps : ℝ) / S := by
  rw [enumerationUpsilonUpper, prunedProducts_sum_eq_sieveSupport hc hsort]
  have h := sum_roundUp_sound (sieveSupport M W) squarefreePsi Nat.totient hS
    (fun n hn => Nat.totient_pos.mpr (Nat.pos_of_ne_zero (sieveSupport_nonzero hn)))
  convert h using 1
  unfold sieveUpsilon
  apply sum_congr rfl
  intro n hn
  exact (squarefreePsi_div_totient (mem_sieveSupport.mp hn).2.1).symm

theorem enumerationJLower_real_cutoff {M W S : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers M W ps) (hsort : ps.Pairwise (· < ·)) (hS : 0 < S) :
    (enumerationJLower S W ps : ℝ) / S ≤ jSum M W := by
  simpa only [jSum, Nat.floor_natCast] using enumerationJLower_sound hc hsort hS

theorem enumerationUpsilonUpper_real_cutoff {M W S : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers M W ps) (hsort : ps.Pairwise (· < ·)) (hS : 0 < S) :
    upsilonSum M W ≤ (enumerationUpsilonUpper S W ps : ℝ) / S := by
  simpa only [upsilonSum, Nat.floor_natCast] using enumerationUpsilonUpper_sound hc hsort hS

/-- A verified integer certificate supplies a real linear envelope for prime counts. -/
theorem primeCounting_from_enumeration {W S J U : ℕ} {ps : List ℕ} {x y : ℝ}
    (hc : PrimeListCovers 210 W ps) (hsort : ps.Pairwise (· < ·))
    (hS : 0 < S) (hJ : 0 < J) (hj : J ≤ enumerationJLower S W ps)
    (hu : enumerationUpsilonUpper S W ps ≤ U)
    (hW : 7 ≤ W) (hx : (W : ℝ) ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ (8 / 35 : ℝ) * S * y / J +
      (106 / 35 : ℝ) * ((U : ℝ) / J)^2 := by
  have hJL : (J : ℝ) / S ≤ jSum 210 W :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hj) (by positivity)).trans
      (enumerationJLower_real_cutoff hc hsort hS)
  have hUU : upsilonSum 210 W ≤ (U : ℝ) / S :=
    (enumerationUpsilonUpper_real_cutoff hc hsort hS).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hu) (by positivity))
  have hnJ : (35 / 8 : ℝ) * ((J : ℝ) / S) ≤ normalizedJ W :=
    mul_le_mul_of_nonneg_left hJL (by norm_num)
  have hnU : normalizedUpsilon W ≤ (35 / 8 : ℝ) * ((U : ℝ) / S) :=
    mul_le_mul_of_nonneg_left hUU (by norm_num)
  have h := primeCounting_analytic_transfer (by exact_mod_cast hW) hx hy
    (by positivity : 0 < (35 / 8 : ℝ) * ((J : ℝ) / S)) hnJ hnU
  convert h using 1
  have hs : (S : ℝ) ≠ 0 := by positivity
  have hj0 : (J : ℝ) ≠ 0 := by positivity
  field_simp <;> ring

end BrunTitchmarsh
