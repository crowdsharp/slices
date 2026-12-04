import TwinJacobsthal.Pass101Signed
open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP
namespace TwinJacobsthal.Pass103
noncomputable section

theorem signed_base_cutoff {q : ℕ} (hq : 19≤q) {W : ℝ} (hW : 0≤W) (hu : W≤q) :
    sieveV q*(J0Inclusive W-1) ≤ Pass101.signedFour q W ∧
    Pass101.signedFour q W ≤ sieveV q*J0Inclusive W := by
  rcases hu.lt_or_eq with lt|rfl
  · rw [Pass101.signed_below hW lt]
    constructor <;> linarith [sieveV_pos q]
  let B := roughPrimes (⌊(q:ℝ)⌋₊+1) \ roughPrimes q
  have hsub : B ⊆ {q} := by
    intro p hp
    obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hlt,hp'⟩ := mem_roughPrimes.mp ha
    rw [Nat.floor_natCast] at hlt
    have hn : ¬p<q := fun h => hb (mem_roughPrimes.mpr ⟨h,hp'⟩)
    simp only [Finset.mem_singleton]; omega
  by_cases mem : q∈B
  · have he := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr mem)
    have hp : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
    have h0 : J0Inclusive 1 = 1 := by norm_num [J0Inclusive,gContourArithmetic_apply]
    have hqR : (19:ℝ)≤q := by exact_mod_cast hq
    have hwt : jWeight q≤1 := by
      unfold jWeight
      apply (div_le_one (by linarith)).mpr
      linarith
    have hwt' := jWeight_nonneg (p:=q) (by omega)
    have hne : (∅ : Finset ℕ) ∉ ({ {q} } : Finset (Finset ℕ)) := by
      intro h
      have heq := Finset.mem_singleton.mp h
      have hqmem : q ∈ (∅ : Finset ℕ) := heq.symm ▸ Finset.mem_singleton_self q
      exact Finset.not_mem_empty _ hqmem
    have hu2 : ({∅}:Finset (Finset ℕ)) ∪ {{q}} = {∅,{q}} := by ext D; simp
    have formula : Pass101.signedFour q q = sieveV q*(J0Inclusive q-jWeight q) := by
      unfold Pass101.signedFour
      change _ * ∑ D ∈ B.powerset.filter _, _ = _
      rw [he,show ({q}:Finset ℕ)=insert q ∅ by rfl,Finset.powerset_insert]
      simp [Finset.filter_singleton,Finset.filter_insert,primeProduct,Finset.sum_insert,hne,hu2,hp.ne',h0,Pass101.density_eq_V,sub_eq_add_neg,add_comm]
    rw [formula]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) (sieveV_pos _).le,
      mul_le_mul_of_nonneg_left (by linarith) (sieveV_pos _).le⟩
  · have he : B=∅ := Finset.eq_empty_of_forall_not_mem (by
      intro p hp
      have h := Finset.mem_singleton.mp (hsub hp)
      exact mem (h ▸ hp))
    have formula : Pass101.signedFour q q = sieveV q*J0Inclusive q := by
      unfold Pass101.signedFour
      change _ * ∑ D ∈ B.powerset.filter _, _ = _
      rw [he]
      simp [Finset.filter_singleton,Finset.filter_insert,primeProduct,Pass101.density_eq_V]
    rw [formula]
    constructor <;> linarith [sieveV_pos q]
end
end TwinJacobsthal.Pass103
