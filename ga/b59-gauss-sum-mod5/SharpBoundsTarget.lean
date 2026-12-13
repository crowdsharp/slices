import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Quadratic Gauss Sum Modulus over `𝔽_5`:
    `‖∑_{x ∈ 𝔽_5} exp(2 π i x² / 5)‖ ≤ C · √5` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ‖∑ x : ZMod 5, Complex.exp (2 * Real.pi * Complex.I * ((x.val ^ 2 : ℕ) : ℂ) / (5 : ℂ))‖ ≤
    C * Real.sqrt (5 : ℝ)

end SharpBounds

namespace SharpBounds

open Complex AddChar

private def diffSum {p : ℕ} [Fact p.Prime] (h2 : (2:ZMod p)≠0) :
    (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) where
  toFun z := (z.1-z.2,z.1+z.2)
  invFun z := ((z.2+z.1)/2,(z.2-z.1)/2)
  left_inv z := by
    apply Prod.ext <;> dsimp <;> field_simp [h2] <;> ring
  right_inv z := by
    apply Prod.ext <;> dsimp <;> field_simp [h2] <;> ring

private theorem squareGauss {p : ℕ} [Fact p.Prime] (h2 : (2:ZMod p)≠0) :
    ‖∑ x : ZMod p, ZMod.stdAddChar (x^2)‖ ^ 2 = p := by
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  let G : ℂ := ∑ x : ZMod p, ψ (x^2)
  have hconj : (starRingEnd ℂ) G = ∑ y : ZMod p, ψ (-(y^2)) := by
    simp only [G,map_sum,AddChar.map_neg_eq_conj]
  have hsum (u : ZMod p) : (∑ v : ZMod p, ψ (u*v)) = if u=0 then (p:ℂ) else 0 := by
    split_ifs with hu
    · simp [hu,map_zero_eq_one]
    · exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hu)
  have hprod : G * (starRingEnd ℂ) G = (p:ℂ) := calc
    _ = ∑ x : ZMod p, ∑ y : ZMod p, ψ (x^2-y^2) := by
      rw [hconj]
      unfold G
      simp_rw [Finset.sum_mul,Finset.mul_sum,sub_eq_add_neg,map_add_eq_mul]
    _ = ∑ z : ZMod p × ZMod p, ψ ((diffSum h2 z).1*(diffSum h2 z).2) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      congr 1
      dsimp [diffSum]
      ring
    _ = ∑ z : ZMod p × ZMod p, ψ (z.1*z.2) :=
      (diffSum h2).sum_comp (fun z => ψ (z.1*z.2))
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [hsum]
  have hFinal : ((‖G‖^2:ℝ):ℂ) = (p:ℂ) := by simpa only [Complex.mul_conj', Complex.ofReal_pow] using hprod
  exact_mod_cast hFinal

theorem target_bound : target_pred (1 : ℝ) := by
  have h2 : (2:ZMod 5)≠0 := by decide
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have he (x : ZMod 5) :
      ZMod.stdAddChar (x^2) = Complex.exp (2*Real.pi*Complex.I*((x.val^2:ℕ):ℂ)/(5:ℂ)) := by
    calc
      _ = ZMod.stdAddChar ((((x.val^2:ℕ):ℤ):ZMod 5)) := by
        rw [Int.cast_natCast,Nat.cast_pow,ZMod.natCast_zmod_val]
      _ = _ := by rw [ZMod.stdAddChar_coe,Int.cast_natCast]; norm_num
  unfold target_pred
  simp_rw [← he]
  rw [one_mul]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [squareGauss h2,Real.sq_sqrt (by norm_num)]; norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
