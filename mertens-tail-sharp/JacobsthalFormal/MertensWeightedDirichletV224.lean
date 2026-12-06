import JacobsthalFormal.MertensDirichletCorrectionDerivativeV224
import JacobsthalFormal.MertensDirichletEulerV224
import JacobsthalFormal.ZetaDirichletPhaseV224

/-! The actual log-weighted prime Dirichlet series and justified
termwise differentiation of the unweighted prime series. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter Set
open scoped BigOperators Topology
noncomputable section

def mertensWeightedDirichletTerm (s : ℝ) (p : ℕ) : ℝ :=
  if p.Prime then Real.log (p:ℝ)*(p:ℝ)^(-s) else 0

def mertensWeightedDirichletSum (s : ℝ) : ℝ := ∑' p, mertensWeightedDirichletTerm s p

theorem mertensWeightedDirichletTerm_nonneg (s : ℝ) (p : ℕ) :
    0 ≤ mertensWeightedDirichletTerm s p := by
  unfold mertensWeightedDirichletTerm
  split_ifs with hp
  · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
      (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  · rfl

theorem mertensWeightedDirichletTerm_le_mangoldt (s : ℝ) (p : ℕ) :
    mertensWeightedDirichletTerm s p ≤ zetaMangoldtWeight s p := by
  unfold mertensWeightedDirichletTerm
  split_ifs with hp
  · rw [zetaMangoldtWeight, ArithmeticFunction.vonMangoldt_apply_prime hp,
      Real.rpow_neg (Nat.cast_nonneg p), div_eq_mul_inv]
  · exact zetaMangoldtWeight_nonneg s p

theorem mertensWeightedDirichletTerm_summable {s : ℝ} (hs : 1 < s) :
    Summable (mertensWeightedDirichletTerm s) :=
  Summable.of_nonneg_of_le (mertensWeightedDirichletTerm_nonneg s)
    (mertensWeightedDirichletTerm_le_mangoldt s) (zetaMangoldtWeight_summable hs)

theorem mertensWeightedDirichletTerm_antitone (p : ℕ) :
    Antitone (fun s => mertensWeightedDirichletTerm s p) := by
  intro a b hab
  unfold mertensWeightedDirichletTerm
  split_ifs with hp
  · have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg hab)) (Real.log_nonneg hp1)
  · rfl

theorem mertensPrimeDirichletTerm_hasDeriv (s : ℝ) (p : ℕ) :
    HasDerivAt (fun x => mertensPrimeDirichletTerm x p) (-mertensWeightedDirichletTerm s p) s := by
  unfold mertensPrimeDirichletTerm mertensWeightedDirichletTerm
  split_ifs with hp
  · have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    convert (hasDerivAt_const s (p:ℝ)).rpow (hasDerivAt_id s).neg hp0 using 1 <;>
      simp only [zero_mul, zero_add, neg_mul, one_mul, Pi.neg_apply, id_eq] <;> ring
  · simpa using hasDerivAt_const s (0:ℝ)

/-- The derivative series has a summable uniform majorant on a neighborhood
of every real exponent greater than one. -/
theorem mertensPrimeDirichletSum_hasDeriv {s : ℝ} (hs : 1 < s) :
    HasDerivAt mertensPrimeDirichletSum (-mertensWeightedDirichletSum s) s := by
  let a := (1+s)/2
  have ha : 1 < a := by dsimp [a]; linarith
  have has : a < s := by dsimp [a]; linarith
  have h := hasDerivAt_tsum_of_isPreconnected (mertensWeightedDirichletTerm_summable ha)
    isOpen_Ioi (convex_Ioi a).isPreconnected
    (fun p y _ => mertensPrimeDirichletTerm_hasDeriv y p)
    (fun p y hy => by
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (mertensWeightedDirichletTerm_nonneg y p)]
      exact mertensWeightedDirichletTerm_antitone p hy.le)
    (show s ∈ Ioi a from has) (mertensPrimeDirichletTerm_summable hs) has
  unfold mertensPrimeDirichletSum mertensWeightedDirichletSum
  simpa only [tsum_neg] using h

end
end JacobsthalFormal
