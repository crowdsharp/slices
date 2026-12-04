import TwinBrunSieve.TorusParseval
import TwinBrunSieve.SquarefreeSieve

/-! The already proved squarefree local Fourier identity, lifted to translated
points of the actual unit torus. No symmetry of the residue sets is assumed. -/
namespace TwinBrunSieve
open scoped BigOperators ComplexConjugate

/-- Translation in the argument multiplies the two Fourier characters. -/
theorem torus_fourier_translate (n : ℤ) (a b : AddCircle (1 : ℝ)) :
    fourier n (a+b) = fourier n a * fourier n b := by
  simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

/-- The torus character at a rational center is the actual residue character. -/
theorem torus_fourier_residue {q : ℕ} [NeZero q] (n : ℤ) (a : ZMod q) :
    fourier n (ZMod.toAddCircle a) = residueChar (a*(n : ZMod q)) := by
  change (AddCircle.toCircle (n • ZMod.toAddCircle a) : ℂ) =
    (AddCircle.toCircle (ZMod.toAddCircle (a*(n : ZMod q))) : ℂ)
  rw [← map_zsmul]
  simp only [zsmul_eq_mul,mul_comm]

/-- Local orthogonality holds at every translated torus point, as needed
inside the majorant pairing integral. The conjugation is retained. -/
theorem crt_translated_torus_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] {p : ι → ℕ} [∀ i, Fact (p i).Prime]
    (e : ZMod q ≃+* ∀ i, ZMod (p i))
    (K : ∀ i, Finset (ZMod (p i))) (hK : ∀ i, (K i).Nonempty)
    (s : Finset ℤ) (u : ℤ → ℂ)
    (hsupp : ∀ n ∈ s, u n ≠ 0 → (n : ZMod q) ∈ crtFourierSet e K)
    (β : AddCircle (1 : ℝ)) :
    (∑ a ∈ Finset.univ.filter (fun a : ZMod q => IsUnit a),
      starRingEnd ℂ (localCoeff (crtFourierSet e K) a)*
        sieveFourierPolynomial s u (ZMod.toAddCircle a+β)) =
      (∏ i, ((p i : ℂ)/((K i).card : ℂ)-1))*sieveFourierPolynomial s u β := by
  have h := crt_primitive_supported_sum e K hK s (fun n : ℤ => (n : ZMod q))
    (fun n => u n*fourier n β) (by
      intro n hn hv
      exact hsupp n hn (fun hu => hv (by simp [hu])))
  simp only [sieveFourierPolynomial_apply,torus_fourier_translate,torus_fourier_residue]
  convert h using 1
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  ring

end TwinBrunSieve
