import JacobsthalFormal.EntireZeroMultiplicityV224

/-! Exact removal of finitely many zeros with their analytic multiplicities. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Filter Function
open scoped Topology BigOperators
noncomputable section

/-- Multiplication by a local analytic unit preserves the canonical multiplicity. -/
theorem entireMultiplicity_eq_of_unit {f g u : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hgne : ∃ c, g c ≠ 0) {a : ℂ} (hu : AnalyticAt ℂ u a) (hua : u a ≠ 0)
    (he : ∀ᶠ z in 𝓝 a, f z = u z * g z) :
    entireMultiplicity f hf a = entireMultiplicity g hg a := by
  obtain ⟨v, hv, hva, hev⟩ := entireMultiplicity_local_factor hg hgne a
  have ho : analyticOrderAt f a = (entireMultiplicity g hg a : ENat) := by
    apply ((hf.analyticAt a).analyticOrderAt_eq_natCast (n := _)).mpr
    refine ⟨fun z => u z * v z, hu.mul hv, mul_ne_zero hua hva, ?_⟩
    filter_upwards [he, hev] with z hz hvz
    simp only [smul_eq_mul]
    rw [hz, hvz]
    ring
  simp only [entireMultiplicity, ho, ENat.toNat_coe]

/-- The zero polynomial of a finite set, retaining the multiplicities of f. -/
def entireZeroProduct (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (S : Finset ℂ) (z : ℂ) : ℂ :=
  ∏ a ∈ S, (z-a)^entireMultiplicity f hf a

/-- A finite collection of complete zero factors can be removed globally. -/
theorem entire_finite_factor (S : Finset ℂ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : ∃ c, f c ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ a ∈ S, g a ≠ 0) ∧
      ∀ z, f z = entireZeroProduct f hf S z * g z := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨f, hf, by simp, by simp [entireZeroProduct]⟩
  | @insert a S ha ih =>
    obtain ⟨g, hg, hga, he⟩ := entireMultiplicity_global_factor hf hne a
    obtain ⟨q, hq, hqS, hqeq⟩ := ih hg ⟨a, hga⟩
    have hqa : q a ≠ 0 := by
      intro h
      exact hga (by rw [hqeq a, h, mul_zero])
    have hm : ∀ b ∈ S, entireMultiplicity f hf b = entireMultiplicity g hg b := by
      intro b hb
      have hba : b ≠ a := by intro h; exact ha (h ▸ hb)
      exact entireMultiplicity_eq_of_unit hf hg ⟨a, hga⟩
        (((differentiable_id.sub_const a).pow _).analyticAt b)
        (pow_ne_zero _ (sub_ne_zero.mpr hba)) (Filter.Eventually.of_forall he)
    refine ⟨q, hq, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hqa
      · exact hqS b hb
    · intro z
      rw [he z, hqeq z]
      simp only [entireZeroProduct, Finset.prod_insert ha]
      have hp : (∏ b ∈ S, (z-b)^entireMultiplicity f hf b) =
          ∏ b ∈ S, (z-b)^entireMultiplicity g hg b := by
        apply Finset.prod_congr rfl
        intro b hb
        rw [hm b hb]
      rw [hp, mul_assoc]

/-- The finite zero product is entire. -/
theorem entireZeroProduct_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (S : Finset ℂ) : Differentiable ℂ (entireZeroProduct f hf S) := by
  exact Differentiable.fun_finsetProd (fun a _ =>
    (differentiable_id.sub_const a).pow (entireMultiplicity f hf a))

/-- A complete compact-set factorization has a quotient nonzero everywhere on that set. -/
theorem entire_compact_factor {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ c, f c ≠ 0) {K : Set ℂ} (hK : IsCompact K) :
    let S := (entire_finite_zeros_compact hf hne hK).toFinset
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z ∈ K, g z ≠ 0) ∧
      ∀ z, f z = entireZeroProduct f hf S z * g z := by
  classical
  dsimp only
  obtain ⟨g, hg, hgS, he⟩ := entire_finite_factor
    (entire_finite_zeros_compact hf hne hK).toFinset hf hne
  refine ⟨g, hg, ?_, he⟩
  intro z hz
  by_cases hfz : f z = 0
  · exact hgS z (by simpa only [Set.Finite.mem_toFinset, mem_setOf_eq] using And.intro hz hfz)
  · intro hgz
    exact hfz (by rw [he z, hgz, mul_zero])

end
end JacobsthalFormal
