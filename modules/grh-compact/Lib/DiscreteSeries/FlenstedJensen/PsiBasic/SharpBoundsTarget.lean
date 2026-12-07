import Lib.DiscreteSeries.FlenstedJensen.FlenstedJensenInvariance
import Lib.DiscreteSeries.Holomorphic.HolomorphicExtension

set_option maxHeartbeats 4000000

/-! Part of: Flensted-Jensen's function: coefficient of the lowest K-type of a discrete series
(known result; see Lib.DiscreteSeries.FlenstedJensen.KTypeProjection).

This file: Basic properties of the coefficient: polar formula, inversion, conjugation, values on
K. -/


open Matrix MeasureTheory ComplexConjugate ComplexOrder U
variable {n} [Fintype n] {ε l h} (hg : @HasGap n _ ε l h) (g : USign ε)
attribute [local simp] flenstedJensen dsCoeff ne_of_gt
attribute [local simp↓ ←] maxCompactU.coe_inv principalMinor_coe_inv integral_conj

lemma weightMinors_unitary_inv w : weightMinors w g.1.1⁻¹ = conj (weightMinors w
  g) := by simp [↓conj_weightMinors, weightMinors, ← principalMinor_of_forall (p := ⊤)]

instance {J : Matrix n n ℂ} : SigmaCompactSpace (U J) := inferInstance

/-- The function ψ_λ takes the value 1 at the identity matrix. -/
@[simp] lemma dsCoeff_one : l.dsCoeff 1 = 1 := by simp [RCLike.mul_conj, field]; norm_cast

include hg

/-- For a parameter l = 2λ, p, q in K and z in U(diag ε) positive definite, ψ_λ(pzq⁻¹) = c_Λ⁻¹ ∫_K
m_Λ(pu) conj(m_Λ(qu)) / m_{−μ}(u*zu) du, c_Λ = ∫_K |m_Λ|², Haar probability on K. -/
lemma dsCoeff_polar (p q : maxCompactU ε) {z : USign ε} (hz : z.1.1.PosDef) :
  l.dsCoeff (p * z * q⁻¹ :) = (∫ u, weightMinors l.lowestKType (p * u.1) * conj (weightMinors
  l.lowestKType (q * u)) / weightMinors (-paramAddRho l) (u.1.1.1ᴴ * z * u) ∂haarK ε) /
  l.lowestKType.kTypeNormSq := by
    rw [dsCoeff_eq_flenstedJensen hg (mem_maxCompactU.1 (p * q⁻¹).2),
      flenstedJensen, ← integral_mul_left_eq_self _ q]
    · simp [mul_assoc]
    simpa [mul_assoc] using hz.isAccretive.conjTranspose_mul_mul (k := ↑q⁻¹)

/-- For a parameter λ of gap h and g in U(diag ε), ψ_λ(g⁻¹) is the complex conjugate of ψ_λ(g). -/
lemma dsCoeff_inv : l.dsCoeff ↑g⁻¹ = conj (l.dsCoeff g) := by
  obtain ⟨k, z, ⟨hz⟩⟩ := exists_polar g
  obtain ⟨⟩ := dsCoeff_polar hg 1 k (z := z⁻¹) (by simpa), dsCoeff_polar hg k 1 hz,
    (weightMinors_unitary_inv <| ·⁻¹ * z * ·)
  simp_all [mul_assoc, mul_comm]

/-- For a parameter λ of gap h and g in U(diag ε), ψ_{−λ}(g) is the complex conjugate of ψ_λ(g). -/
@[simp] lemma dsCoeff_neg : (-l).dsCoeff g = conj (l.dsCoeff g) := by
  obtain ⟨k, z, hz, hkz, _⟩ := exists_polar g
  have hp := dsCoeff_polar hg k 1 hz
  have hn := dsCoeff_polar hg.neg k 1 hz
  simp only [inv_one, Subgroup.coe_one, GeneralLinearGroup.coe_one, mul_one, one_mul] at hp hn
  have hParam : paramAddRho (-l) = -paramAddRho l := by
    grind [two_mul_paramAddRho, hg.neg, twoRho_neg, Pi.neg_def]
  have hW (w : HCParam ε) (u : USign ε) :
      weightMinors (-w) u = conj (weightMinors w u) :=
    (weightMinors_neg (by simp) w).trans (weightMinors_unitary_inv u w)
  have hNorm : (-l.lowestKType).kTypeNormSq = l.lowestKType.kTypeNormSq := by
    apply integral_congr_ae
    filter_upwards with u
    rw [hW l.lowestKType u.1, Complex.norm_conj]
  rw [hkz, hp, hn]
  rw [lowestKType_neg hg, hParam, neg_neg, hNorm]
  rw [map_div₀, Complex.conj_ofReal]
  refine congrArg (fun a : ℂ => a / (l.lowestKType.kTypeNormSq : ℂ)) ?_
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with u
  let m : USign ε := (↑u : USign ε)⁻¹ * z * ↑u
  have hm : (u.1.1.1ᴴ * z * u : Matrix n n ℂ) = (m : Matrix n n ℂ) := by
    rw [← maxCompactU.coe_inv]
    change u.1.1.1⁻¹ * z.1.1 * u.1.1.1 = ↑(u.1.1⁻¹ * z.1 * u.1.1)
    rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_inv]
  rw [hm]
  let a : USign ε := (↑k : USign ε) * u.1
  change weightMinors (-l.lowestKType) a * conj (weightMinors (-l.lowestKType) u.1) /
    weightMinors (paramAddRho l) m = conj (weightMinors l.lowestKType a *
      conj (weightMinors l.lowestKType u.1) / weightMinors (-paramAddRho l) m)
  have hDen : weightMinors (paramAddRho l) m = conj (weightMinors (-paramAddRho l) m) := by
    simpa only [neg_neg] using hW (-paramAddRho l) m
  rw [hW l.lowestKType a, hW l.lowestKType u.1, hDen, map_div₀, map_mul]

/-- For a parameter λ of gap h and k in K = U(diag ε) ∩ U(n), ψ_λ(k) = m_Λ(k), the product of
principal minors of weight Λ = λ + ρ − 2ρ_c. -/
lemma dsCoeff_of_mem_maxCompactU {k} (hk : k ∈ maxCompactU ε) : l.dsCoeff k =
  weightMinors l.lowestKType k := by simp_all [mem_maxCompactU,
  by simpa using (isHolOfWeight_weightMinors hg.neg.1 k fun () ↦
  hg.isKDominant_lowestKType).integral_mul_conj_weightMinors hg.neg.1 hg.isKDominant_lowestKType]
