import BrunTitchmarsh.FactorizedWeights
import BrunTitchmarsh.PrimorialSifting

/-! The literal primorial-count form of Lemma 4.1, with the displayed weights. -/
namespace BrunTitchmarsh
open Finset

theorem optimized_wheeled_selberg_bound_sharp {Q : ℕ} (hQ : 0 < Q)
    {D : Finset ℕ} (hD : DivisorClosed D) (h1 : 1 ∈ D)
    (hsq : ∀ d ∈ D, Squarefree d) (hcop : ∀ d ∈ D, d.Coprime Q)
    {α β : ℝ} (hα : 0 ≤ α) (hab : α ≤ β) :
    ((siftedSet (wheelInterval Q α β) D).card : ℝ) ≤
      density Q*(β-α)/selbergJ D + wheelRhoReal Q*(sieveUpsilon D/selbergJ D)^2 := by
  exact optimized_wheeled_selberg_bound_of_error
    (fun _ _ ha hb => (intervalError_sharp_abs_lt_pos hQ ha hb).le) hD h1 hsq hcop hα hab

theorem sharp_wheel_selberg_real {Q : ℕ} (hQ : 0 < Q) {W x y : ℝ}
    (hW : 1 ≤ W) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((siftedSet (wheelInterval Q x (x+y)) (sieveSupport Q ⌊W⌋₊)).card : ℝ) ≤
      density Q*y/jSum Q W + wheelRhoReal Q*(upsilonSum Q W/jSum Q W)^2 := by
  have h := optimized_wheeled_selberg_bound_sharp hQ (sieveSupport_divisorClosed Q _)
    (sieveSupport_one ((Nat.one_le_floor_iff _).mpr hW))
    (fun _ hd => (mem_sieveSupport.mp hd).2.1) (fun _ hd => (mem_sieveSupport.mp hd).2.2)
    hx (by linarith : x ≤ x+y)
  simpa only [add_sub_cancel_left] using h

theorem manuscript_wheeled_selberg {Q : ℕ} (hQ : 0 < Q) {W x y : ℝ}
    (hW : 1 ≤ W) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((integerWheelInterval (primorial ⌊W⌋₊*Q) x (x+y)).card : ℝ) ≤
      density Q*y/jSum Q W + wheelRhoReal Q*
        (∑ d ∈ (Icc 1 ⌊W⌋₊).filter (fun d => d.Coprime Q), |factorizedSelbergWeight Q W d|)^2 := by
  rw [← sifted_wheelInterval_card_integer hx (by linarith : 0 ≤ x+y),
    factorizedSelbergWeight_L1_full Q hW]
  exact sharp_wheel_selberg_real hQ hW hx hy

theorem manuscript_optimized_wheeled_selberg {Q : ℕ} (hQ : 0 < Q) {W x y : ℝ}
    (hW : 1 ≤ W) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((integerWheelInterval (primorial ⌊W⌋₊*Q) x (x+y)).card : ℝ) ≤
      density Q*y/jSum Q W + wheelRhoReal Q*(upsilonSum Q W/jSum Q W)^2 := by
  rw [← factorizedSelbergWeight_L1_full Q hW]
  exact manuscript_wheeled_selberg hQ hW hx hy

/-- The displayed weight formula, normalization, exact DIT identity, and
primorial-count inequality, all with their distribution hypotheses discharged. -/
theorem manuscript_selberg_and_DIT {Q : ℕ} (hQ : 0 < Q) {W x y : ℝ}
    (hW : 1 ≤ W) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∀ d : ℕ, (d : ℝ) ≤ W → d.Coprime Q →
      factorizedSelbergWeight Q W d = (ArithmeticFunction.moebius d : ℝ)*d /
        ((d.totient : ℝ)*jSum Q W) *
          ∑ r ∈ (Icc 1 ⌊W/(d : ℝ)⌋₊).filter (fun r => r.Coprime (d*Q)),
            (ArithmeticFunction.moebius r : ℝ)^2/(r.totient : ℝ)) ∧
      factorizedSelbergWeight Q W 1 = 1 ∧
      (∑ d ∈ (Icc 1 ⌊W⌋₊).filter (fun d => d.Coprime Q), |factorizedSelbergWeight Q W d|) =
        upsilonSum Q W/jSum Q W ∧
      ((integerWheelInterval (primorial ⌊W⌋₊*Q) x (x+y)).card : ℝ) ≤
        density Q*y/jSum Q W + wheelRhoReal Q*(upsilonSum Q W/jSum Q W)^2 :=
  ⟨fun _ hdW hdQ => factorizedSelbergWeight_displayed hdW hdQ,
    factorizedSelbergWeight_one Q hW, factorizedSelbergWeight_L1_full Q hW,
    manuscript_optimized_wheeled_selberg hQ hW hx hy⟩

end BrunTitchmarsh
