import JacobsthalFormal.MertensInfiniteCorrectionV224
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries

/-! The prime correction series with a real Dirichlet parameter. The same
summable correction at s=1 dominates the entire family s>=1. This justifies
the passage to the boundary without identifying the harmonic limit yet. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter Set
open scoped BigOperators Topology
noncomputable section

/-- The logarithmic correction is increasing on the nonnegative unit interval. -/
theorem mertens_log_correction_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    -Real.log (1-x)-x ≤ -Real.log (1-y)-y := by
  let f : ℝ → ℝ := fun t => -Real.log (1-t)-t
  have hc : ContinuousOn f (Icc 0 y) := by
    exact ((continuousOn_const.sub continuousOn_id).log
      (fun t ht => by change 1 - t ≠ 0; linarith [ht.2])).neg.sub continuousOn_id
  have hm : MonotoneOn f (Icc 0 y) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y) hc
      (f' := fun t => t/(1-t))
    · intro t ht
      have ht' : t ∈ Icc 0 y := interior_subset ht
      have hn : 1-t ≠ 0 := by linarith [ht'.2]
      have hd := (((hasDerivAt_id t).const_sub 1).log hn).neg.sub (hasDerivAt_id t)
      convert hd.hasDerivWithinAt using 1
      · funext z; rfl
      · simp only [id_eq]; field_simp [hn] <;> ring
    · intro t ht
      have ht' : t ∈ Icc 0 y := interior_subset ht
      exact div_nonneg ht'.1 (by linarith [ht'.2])
  exact hm ⟨hx,hxy⟩ ⟨hx.trans hxy,le_rfl⟩ hxy

/-- Prime reciprocal powers, extended by zero at nonprimes. -/
def mertensPrimeDirichletTerm (s : ℝ) (p : ℕ) : ℝ :=
  if p.Prime then (p : ℝ)^(-s) else 0

/-- The nonlinear part of a prime Euler factor at exponent s. -/
def mertensDirichletCorrection (s : ℝ) (p : ℕ) : ℝ :=
  if p.Prime then -Real.log (1-(p : ℝ)^(-s))-(p : ℝ)^(-s) else 0

theorem mertens_prime_rpow_bounds {s : ℝ} (hs : 1 ≤ s) {p : ℕ} (hp : p.Prime) :
    0 ≤ (p : ℝ)^(-s) ∧ (p : ℝ)^(-s) ≤ 1/(p : ℝ) ∧ 1/(p : ℝ) < 1 := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  refine ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_, ?_⟩
  · simpa only [Real.rpow_neg_one, one_div] using
      (Real.rpow_le_rpow_of_exponent_le hp1.le (show -s ≤ (-1:ℝ) by linarith))
  · exact (div_lt_one (by linarith)).mpr hp1

theorem mertensDirichletCorrection_one (p : ℕ) :
    mertensDirichletCorrection 1 p = mertensPrimeCorrection p := by
  simp [mertensDirichletCorrection, mertensPrimeCorrection, Real.rpow_neg_one, one_div]

/-- A single fixed summable sequence dominates all s>=1. -/
theorem mertensDirichletCorrection_bounds {s : ℝ} (hs : 1 ≤ s) (p : ℕ) :
    0 ≤ mertensDirichletCorrection s p ∧
      mertensDirichletCorrection s p ≤ mertensPrimeCorrection p := by
  unfold mertensDirichletCorrection mertensPrimeCorrection
  split_ifs with hp
  · have h := mertens_prime_rpow_bounds hs hp
    constructor
    · have hl := Real.log_le_sub_one_of_pos (show 0 < 1-(p:ℝ)^(-s) by linarith)
      linarith
    · exact mertens_log_correction_mono h.1 h.2.1 h.2.2
  · exact ⟨le_rfl,le_rfl⟩

theorem mertensDirichletCorrection_summable {s : ℝ} (hs : 1 ≤ s) :
    Summable (mertensDirichletCorrection s) :=
  Summable.of_nonneg_of_le (fun p => (mertensDirichletCorrection_bounds hs p).1)
    (fun p => (mertensDirichletCorrection_bounds hs p).2) mertensPrimeCorrection_summable

theorem mertensDirichletCorrection_continuousOn (p : ℕ) :
    ContinuousOn (fun s => mertensDirichletCorrection s p) (Ici 1) := by
  by_cases hp : p.Prime
  · have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hc : Continuous (fun s : ℝ => (p:ℝ)^(-s)) :=
      continuous_const.rpow continuous_id.neg (fun _ => Or.inl hp0.ne')
    have he := (((continuousOn_const.sub (hc.continuousOn (s := Ici (1 : ℝ)))).log
        (fun s hs => ne_of_gt (show 0 < 1-(p:ℝ)^(-s) by
          have h := mertens_prime_rpow_bounds hs hp; linarith))).neg.sub hc.continuousOn)
    apply he.congr
    intro s _
    simp only [mertensDirichletCorrection, if_pos hp, Pi.sub_apply, Pi.neg_apply]
  · simpa only [mertensDirichletCorrection, if_neg hp] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Ici 1))

/-- Uniform domination proves continuity even at the boundary exponent 1. -/
theorem mertensDirichletCorrection_tsum_continuousOn :
    ContinuousOn (fun s : ℝ => ∑' p, mertensDirichletCorrection s p) (Ici 1) := by
  apply continuousOn_tsum mertensDirichletCorrection_continuousOn mertensPrimeCorrection_summable
  intro p s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (mertensDirichletCorrection_bounds hs p).1]
  exact (mertensDirichletCorrection_bounds hs p).2

/-- The right-hand boundary value is the original convergent correction series. -/
theorem mertensDirichletCorrection_tsum_tendsto_one :
    Tendsto (fun s : ℝ => ∑' p, mertensDirichletCorrection s p) (𝓝[>] 1)
      (𝓝 (Real.eulerMascheroniConstant-mertensPrimeConstant)) := by
  have h := (mertensDirichletCorrection_tsum_continuousOn.continuousWithinAt
    (show (1:ℝ) ∈ Ici 1 by simp)).mono Ioi_subset_Ici_self
  simpa only [ContinuousWithinAt, mertensDirichletCorrection_one, mertensPrimeConstant,
    sub_sub_cancel] using h

theorem mertensPrimeDirichletTerm_summable {s : ℝ} (hs : 1 < s) :
    Summable (mertensPrimeDirichletTerm s) := by
  apply Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
    (Real.summable_nat_rpow.mpr (show -s < -1 by linarith))
  · unfold mertensPrimeDirichletTerm
    split_ifs <;> positivity
  · unfold mertensPrimeDirichletTerm
    split_ifs
    · exact le_rfl
    · positivity

end
end JacobsthalFormal
