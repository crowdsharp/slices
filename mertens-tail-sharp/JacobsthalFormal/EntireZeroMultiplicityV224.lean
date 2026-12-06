import JacobsthalFormal.ZetaContinuationBoundsV224
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order

/-! Finite zeros and finite analytic multiplicities of a nonzero entire function.
The compact-set statement includes zeros on the boundary. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Filter Function
open scoped Topology
noncomputable section

/-- A nonzero entire function cannot vanish on a neighborhood. -/
theorem entire_not_locally_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ c, f c ≠ 0) (a : ℂ) : ¬ ∀ᶠ z in 𝓝 a, f z = 0 := by
  intro h
  obtain ⟨c, hc⟩ := hne
  have ha : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  exact hc (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ a) h (mem_univ c))

/-- Every zero is isolated, including points on a later counting boundary. -/
theorem entire_eventually_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ c, f c ≠ 0) (a : ℂ) : ∀ᶠ z in 𝓝[≠] a, f z ≠ 0 := by
  exact (hf.analyticAt a).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (entire_not_locally_zero hf hne a)

/-- A compact set contains only finitely many zeros of a nonzero entire function. -/
theorem entire_finite_zeros_compact {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ c, f c ≠ 0) {K : Set ℂ} (hK : IsCompact K) :
    {z ∈ K | f z = 0}.Finite := by
  by_contra hinf
  have hc : IsCompact {z ∈ K | f z = 0} :=
    hK.inter_right (isClosed_eq hf.continuous continuous_const)
  obtain ⟨a, _, ha⟩ := exists_nhds_ne_inf_principal_neBot hc hinf
  have hz : ∃ᶠ z in 𝓝[≠] a, z ∈ {z ∈ K | f z = 0} :=
    frequently_iff_neBot.mpr ha
  exact hz ((entire_eventually_ne_zero hf hne a).mono
    (fun z h hz => h hz.2))

/-- Natural-valued analytic order; finiteness is proved for nonzero entire functions. -/
def entireMultiplicity (f : ℂ → ℂ) (hf : Differentiable ℂ f) (a : ℂ) : ℕ :=
  (analyticOrderAt f a).toNat

/-- The natural order loses no information: the analytic order is finite. -/
theorem entireMultiplicity_eq_order {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ c, f c ≠ 0) (a : ℂ) :
    (entireMultiplicity f hf a : ENat) = analyticOrderAt f a := by
  exact ENat.coe_toNat ((analyticOrderAt_eq_top (f := f) (z₀ := a)).not.mpr
    (entire_not_locally_zero hf hne a))

/-- The canonical order has the usual local analytic factorization. -/
theorem entireMultiplicity_local_factor {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ c, f c ≠ 0) (a : ℂ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧
      ∀ᶠ z in 𝓝 a, f z = (z-a)^entireMultiplicity f hf a * g z := by
  simpa only [smul_eq_mul] using
    ((hf.analyticAt a).analyticOrderAt_eq_natCast (n := entireMultiplicity f hf a)).mp
      (entireMultiplicity_eq_order hf hne a).symm

/-- Positive multiplicity is equivalent to being an actual zero. -/
theorem entireMultiplicity_pos_iff {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ c, f c ≠ 0) (a : ℂ) : 0 < entireMultiplicity f hf a ↔ f a = 0 := by
  obtain ⟨g, _, hg, he⟩ := entireMultiplicity_local_factor hf hne a
  have he' := Filter.EventuallyEq.eq_of_nhds he
  constructor
  · intro hn
    simpa [hn.ne'] using he'
  · intro hz
    by_contra hn
    have hn' : entireMultiplicity f hf a = 0 := Nat.eq_zero_of_not_pos hn
    simp only [hz, sub_self, hn', pow_zero, one_mul] at he'
    exact hg he'.symm

private theorem entire_iterate_dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a : ℂ) (n : ℕ) : Differentiable ℂ ((swap dslope a)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact differentiableOn_univ.mp ((Complex.differentiableOn_dslope
      (show univ ∈ 𝓝 a from univ_mem)).mpr ih.differentiableOn)

/-- Removing the full multiplicity of one zero produces an entire quotient,
nonvanishing at that point, with an identity valid on the whole plane. -/
theorem entireMultiplicity_global_factor {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ c, f c ≠ 0) (a : ℂ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g a ≠ 0 ∧
      ∀ z, f z = (z-a)^entireMultiplicity f hf a * g z := by
  obtain ⟨p, hp⟩ := hf.analyticAt a
  have hpne : p ≠ 0 := (entire_not_locally_zero hf hne a).imp hp.locally_zero_iff.mpr
  let g : ℂ → ℂ := (swap dslope a)^[p.order] f
  have hg : Differentiable ℂ g := entire_iterate_dslope hf a p.order
  have hga : g a ≠ 0 := hp.iterate_dslope_fslope_ne_zero hpne
  have he : ∀ᶠ z in 𝓝 a, f z = (z-a)^p.order * g z := by
    simpa only [g, smul_eq_mul] using
      Eventually.of_forall hp.eq_pow_order_mul_iterate_dslope
  have ho : entireMultiplicity f hf a = p.order := by
    have ho' := ((hf.analyticAt a).analyticOrderAt_eq_natCast (n := p.order)).mpr
      ⟨g, hg.analyticAt a, hga, by simpa only [smul_eq_mul] using he⟩
    simpa [entireMultiplicity, ho']
  refine ⟨g, hg, hga, ?_⟩
  have hprod : Differentiable ℂ (fun z => (z-a)^p.order*g z) :=
    ((differentiable_id.sub_const a).pow p.order).mul hg
  have hglobal := AnalyticOnNhd.eq_of_eventuallyEq
    (fun z _ => hf.analyticAt z) (fun z _ => hprod.analyticAt z) he
  intro z
  simpa only [ho] using congrFun hglobal z

end
end JacobsthalFormal
