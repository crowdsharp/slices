import BrunTitchmarsh.NaturalProgression
import BrunTitchmarsh.OptimalWeights
import BrunTitchmarsh.ProgressionWheel

/-! Single-board progression Selberg bounds, with the distribution estimate discharged. -/
namespace BrunTitchmarsh
open Finset

theorem progression_selberg_bound {k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q) (hQk : Q.Coprime k)
    {D : Finset ℕ} (h1 : 1 ∈ D) (hpos : ∀ d ∈ D, 0 < d)
    (hcop : ∀ d ∈ D, d.Coprime (k*Q)) {w : ℕ → ℝ} (hw : w 1 = 1)
    (a : ℤ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((siftedSet (progressionWheelInterval Q k a x y) D).card : ℝ) ≤
      (density Q*y/k)*selbergEnergy D w + wheelRhoReal Q*(weightL1 D w)^2 := by
  apply finite_selberg_bound h1 hw
  intro d hd e he
  have hlcop : (Nat.lcm d e).Coprime (k*Q) :=
    (Nat.coprime_mul_iff_left.mpr ⟨hcop d hd,hcop e he⟩).of_dvd_left (Nat.lcm_dvd_mul d e)
  have h := (progression_interval_multiple_discrepancy hk hQ
    (Nat.lcm_pos (hpos d hd) (hpos e he)) hQk hlcop a hx hy).le
  convert h using 1
  congr 1
  ring

theorem optimized_progression_selberg_bound {k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q)
    (hQk : Q.Coprime k) {D : Finset ℕ} (hD : DivisorClosed D) (h1 : 1 ∈ D)
    (hsq : ∀ d ∈ D, Squarefree d) (hcop : ∀ d ∈ D, d.Coprime (k*Q))
    (a : ℤ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((siftedSet (progressionWheelInterval Q k a x y) D).card : ℝ) ≤
      (density Q*y/k)/selbergJ D + wheelRhoReal Q*(sieveUpsilon D/selbergJ D)^2 := by
  have h := progression_selberg_bound hk hQ hQk h1
    (fun d hd => Nat.pos_of_ne_zero (hsq d hd).ne_zero) hcop (selbergWeight_one h1 hsq) a hx hy
  rw [selbergWeight_energy hD h1 hsq, selbergWeight_L1 hD h1 hsq] at h
  simpa only [mul_one_div] using h

theorem progression_sieveSupport_bound {k Q W : ℕ} (hk : 0 < k) (hQ : 0 < Q)
    (hQk : Q.Coprime k) (hW : 1 ≤ W) (a : ℤ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((siftedSet (progressionWheelInterval Q k a x y) (sieveSupport (k*Q) W)).card : ℝ) ≤
      (density Q*y/k)/selbergJ (sieveSupport (k*Q) W) +
        wheelRhoReal Q*(sieveUpsilon (sieveSupport (k*Q) W)/selbergJ (sieveSupport (k*Q) W))^2 :=
  optimized_progression_selberg_bound hk hQ hQk (sieveSupport_divisorClosed (k*Q) W)
    (sieveSupport_one hW) (fun _ hd => (mem_sieveSupport.mp hd).2.1)
    (fun _ hd => (mem_sieveSupport.mp hd).2.2) a hx hy

theorem optimized_progressionWheel_bound {k W : ℕ} (hk : 0 < k) (hW : 1 ≤ W)
    (a : ℤ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((siftedSet (progressionWheelInterval (progressionWheel k) k a x y)
      (sieveSupport (progressionModulus k) W)).card : ℝ) ≤
      (density (progressionWheel k)*y/k)/selbergJ (sieveSupport (progressionModulus k) W) +
        wheelRhoReal (progressionWheel k)*
          (sieveUpsilon (sieveSupport (progressionModulus k) W)/
            selbergJ (sieveSupport (progressionModulus k) W))^2 := by
  rw [progressionModulus_eq]
  exact progression_sieveSupport_bound hk (progressionWheel_pos k) (progressionWheel_coprime hk)
    hW a hx hy

end BrunTitchmarsh
