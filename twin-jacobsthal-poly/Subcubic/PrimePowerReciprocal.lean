import Subcubic.OddRadicalSupport
import Subcubic.PrimePowerFamilies

/-! Exact reciprocal mass of each extra prime-power family. The map from
exponent and cofactor is a proved equivalence, so no multiplicities are lost. -/
namespace Subcubic
open scoped BigOperators

noncomputable def wheelCofactors (W : ℝ) (p : ℕ) : Finset ℕ :=
  by
    classical
    exact (Finset.range (⌊W/p⌋₊+1)).filter (WheelBase W p)

theorem mem_wheelCofactors {W : ℝ} {p u : ℕ} :
    u ∈ wheelCofactors W p ↔ WheelBase W p u := by
  simp only [wheelCofactors, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (Nat.le_floor h.2.1),h⟩⟩

noncomputable def wheelReciprocalSum (W : ℝ) (p : ℕ) : ℝ :=
  ∑ u ∈ wheelCofactors W p, (u:ℝ)⁻¹

def primePowerFamilyMap (W : ℝ) (p : ℕ) (ku : ℕ × wheelCofactors W p) :
    {n : ℕ // PrimePowerFamily W p n} :=
  ⟨p^(ku.1+2)*ku.2.val, ku.1+2, ku.2.val, by omega,
    mem_wheelCofactors.mp ku.2.property, rfl⟩

theorem primePowerFamilyMap_injective {W : ℝ} {p : ℕ} (hp : 1 < p) :
    Function.Injective (primePowerFamilyMap W p) := by
  intro a b h
  have hh := congrArg Subtype.val h
  change p^(a.1+2)*a.2.val = p^(b.1+2)*b.2.val at hh
  have he := primePowerFamily_exponent_unique hp
    (mem_wheelCofactors.mp a.2.property) (mem_wheelCofactors.mp b.2.property) hh
  have hk : a.1=b.1 := by omega
  have hu : a.2=b.2 := by
    apply Subtype.ext
    rw [he] at hh
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) _) hh
  exact Prod.ext hk hu

theorem primePowerFamilyMap_surjective (W : ℝ) (p : ℕ) :
    Function.Surjective (primePowerFamilyMap W p) := by
  intro n
  obtain ⟨e,u,he,hu,hn⟩ := n.property
  refine ⟨(e-2, ⟨u, mem_wheelCofactors.mpr hu⟩), ?_⟩
  apply Subtype.ext
  change p^(e-2+2)*u = n.val
  rw [Nat.sub_add_cancel he]
  exact hn.symm

noncomputable def primePowerFamilyEquiv (W : ℝ) {p : ℕ} (hp : 1 < p) :
    (ℕ × wheelCofactors W p) ≃ {n : ℕ // PrimePowerFamily W p n} :=
  Equiv.ofBijective (primePowerFamilyMap W p)
    ⟨primePowerFamilyMap_injective hp, primePowerFamilyMap_surjective W p⟩

theorem primePowerFamilyEquiv_apply (W : ℝ) {p : ℕ} (hp : 1 < p)
    (ku : ℕ × wheelCofactors W p) :
    (primePowerFamilyEquiv W hp ku).val = p^(ku.1+2)*ku.2.val := rfl

theorem hasSum_prime_power_tail {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => ((p^(k+2):ℕ):ℝ)⁻¹) ((p*(p-1):ℕ):ℝ)⁻¹ := by
  have hg := hasSum_geometric_of_norm_lt_one (natReciprocalHom_prime_norm hp)
  have h := hg.mul_left (((p:ℝ)⁻¹)^2)
  have hpR : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdR : ((p-1:ℕ):ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hp.one_lt).ne'
  have hc : ((p:ℝ)⁻¹)^2*(1-natReciprocalHom p)⁻¹ = ((p*(p-1):ℕ):ℝ)⁻¹ := by
    change ((p:ℝ)⁻¹)^2*(1-(p:ℝ)⁻¹)⁻¹ = _
    rw [reciprocal_euler_factor hp, Nat.cast_mul]
    field_simp
    ring
  rw [hc] at h
  convert h using 1
  ext k
  simp [natReciprocalHom, Nat.cast_pow, pow_add, mul_comm]

theorem hasSum_primePowerFamily {W : ℝ} {p : ℕ} (hp : p.Prime) :
    HasSum (fun n : {n : ℕ // PrimePowerFamily W p n} => (n.val:ℝ)⁻¹)
      (((p*(p-1):ℕ):ℝ)⁻¹ * wheelReciprocalSum W p) := by
  apply (primePowerFamilyEquiv W hp.one_lt).hasSum_iff.mp
  have hpow := hasSum_prime_power_tail hp
  have hu := (wheelCofactors W p).hasSum (fun u : ℕ => (u:ℝ)⁻¹)
  have hnorm : Summable (fun k : ℕ => ‖((p^(k+2):ℕ):ℝ)⁻¹‖) := by
    simpa only [norm_inv, Real.norm_natCast] using hpow.summable
  have hunorm : Summable (fun u : wheelCofactors W p => ‖(u.val:ℝ)⁻¹‖) :=
    (hasSum_fintype _).summable
  have h := hpow.mul hu (summable_mul_of_summable_norm hnorm hunorm)
  simpa only [Function.comp_def, primePowerFamilyEquiv_apply, Nat.cast_mul,
    mul_inv, mul_comm, wheelReciprocalSum] using h

theorem tsum_primePowerFamily {W : ℝ} {p : ℕ} (hp : p.Prime) :
    (∑' n : {n : ℕ // PrimePowerFamily W p n}, (n.val:ℝ)⁻¹) =
      ((p*(p-1):ℕ):ℝ)⁻¹ * wheelReciprocalSum W p :=
  (hasSum_primePowerFamily hp).tsum_eq

end Subcubic
