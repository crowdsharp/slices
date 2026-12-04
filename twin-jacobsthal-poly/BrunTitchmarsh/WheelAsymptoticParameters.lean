import BrunTitchmarsh.ProgressionAsymptoticParameters

/-! Generic wheel parameters in the normalization already used for wheel 210.
These definitions and parameter identities do not assert a new counting asymptotic. -/
namespace BrunTitchmarsh
open Finset

noncomputable def wheelAsymptoticB (M : ℕ) : ℝ :=
  wheelRhoReal M * (normalizedUpsilonDensity M)^2

noncomputable def wheelAsymptoticShift (M : ℕ) : ℝ :=
  2*selbergEta M - Real.log (2*wheelAsymptoticB M) - 1

theorem wheelAsymptoticB_pos {M : ℕ} (hM : 0 < M) : 0 < wheelAsymptoticB M :=
  mul_pos (wheelRhoReal_pos hM) (sq_pos_of_pos (normalizedUpsilonDensity_pos hM))

theorem wheelAsymptoticB_210 : wheelAsymptoticB 210 = selbergB210 := by
  rw [wheelAsymptoticB, discrepancyTable_210.2.2]
  simp only [selbergB210, normalizedUpsilonDensity, density_210]

theorem wheelAsymptoticShift_210 : wheelAsymptoticShift 210 = selbergAsymptoticShift210 := by
  rw [wheelAsymptoticShift, wheelAsymptoticB_210]
  rfl

theorem primeFactors_mul_prime_insert {M p : ℕ} (hM : 0 < M) (hp : p.Prime) :
    (M*p).primeFactors = insert p M.primeFactors := by
  rw [Nat.primeFactors_mul hM.ne' hp.ne_zero, hp.primeFactors]
  ext q
  simp only [mem_union, mem_singleton, mem_insert]
  tauto

theorem selbergEta_mul_new_prime {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (hnew : ¬p ∣ M) :
    selbergEta (M*p) = selbergEta M + Real.log p / p := by
  have hn : p ∉ M.primeFactors := fun h => hnew (Nat.dvd_of_mem_primeFactors h)
  rw [selbergEta, primeFactors_mul_prime_insert hM hp, sum_insert hn, selbergEta]
  ring

theorem normalizedUpsilonDensity_mul_new_prime {M p : ℕ} (hM : 0 < M) (hp : p.Prime)
    (hnew : ¬p ∣ M) :
    normalizedUpsilonDensity (M*p) = normalizedUpsilonDensity M / (1+1/(p : ℝ)^2) := by
  have hn : p ∉ M.primeFactors := fun h => hnew (Nat.dvd_of_mem_primeFactors h)
  rw [normalizedUpsilonDensity_eq (Nat.mul_pos hM hp.pos), normalizedUpsilonDensity_eq hM,
    inverseSquareEulerFactor, primeFactors_mul_prime_insert hM hp, prod_insert hn,
    inverseSquareEulerFactor]
  ring

theorem wheelAsymptoticB_mul_new_prime {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (hnew : ¬p ∣ M) :
    wheelAsymptoticB (M*p) = wheelAsymptoticB M *
      (wheelRhoReal (M*p)/wheelRhoReal M) / (1+1/(p : ℝ)^2)^2 := by
  have hr := (wheelRhoReal_pos hM).ne'
  rw [wheelAsymptoticB, normalizedUpsilonDensity_mul_new_prime hM hp hnew, wheelAsymptoticB]
  field_simp
  ring

end BrunTitchmarsh
