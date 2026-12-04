import TwinJacobsthal.BuchstabWeights
import Mathlib.Tactic.FieldSimp

namespace TwinJacobsthal
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

def sieveMain (Q : Finset ι) (lam : Finset ι → ℚ) (g : ι → ℚ) : ℚ :=
  ∑ D ∈ Q.powerset, lam D * ∏ p ∈ D, g p

def sieveDensity (Q : Finset ι) (g : ι → ℚ) : ℚ := ∏ p ∈ Q, (1 - g p)

/-- The mass of the exact bad-prime pattern U. -/
def sieveAtom (Q U : Finset ι) (g : ι → ℚ) : ℚ :=
  (∏ p ∈ U, g p) * ∏ p ∈ Q \ U, (1 - g p)

theorem sieveTheta_insert (p : ι) (U : Finset ι) (hp : p ∉ U)
    (lam : Finset ι → ℚ) :
    sieveTheta lam (insert p U) = sieveTheta lam U +
      sieveTheta (fun D => lam (insert p D)) U := by
  exact Finset.sum_powerset_insert hp lam

theorem sieveAtom_insert_absent (Q U : Finset ι) (p : ι)
    (hp : p ∉ Q) (hU : U ⊆ Q) (g : ι → ℚ) :
    sieveAtom (insert p Q) U g = (1 - g p) * sieveAtom Q U g := by
  have hpu : p ∉ U := fun h => hp (hU h)
  have he : insert p Q \ U = insert p (Q \ U) := Finset.insert_sdiff_of_not_mem Q hpu
  simp [sieveAtom, he, hp, mul_left_comm]

theorem sieveAtom_insert_present (Q U : Finset ι) (p : ι)
    (hp : p ∉ Q) (hU : U ⊆ Q) (g : ι → ℚ) :
    sieveAtom (insert p Q) (insert p U) g = g p * sieveAtom Q U g := by
  have hpu : p ∉ U := fun h => hp (hU h)
  have he : insert p Q \ insert p U = Q \ U := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; constructor
    · intro h; exact ⟨h.1.resolve_left (fun he => h.2 (Or.inl he)), fun hu => h.2 (Or.inr hu)⟩
    · intro h; exact ⟨Or.inr h.1, fun hu => hu.elim (fun he => hp (he ▸ h.1)) h.2⟩
  simp [sieveAtom, he, hpu, mul_assoc]

/-- Boolean-lattice divisor expansion, with no sign or nonzero assumptions. -/
theorem sieveMain_eq_theta_atoms (Q : Finset ι) (lam : Finset ι → ℚ)
    (g : ι → ℚ) :
    sieveMain Q lam g = ∑ U ∈ Q.powerset, sieveTheta lam U * sieveAtom Q U g := by
  induction Q using Finset.induction_on generalizing lam with
  | empty => simp [sieveMain, sieveAtom]
  | @insert p Q hp ih =>
    have ht : ∀ U ∈ Q.powerset, p ∉ U := fun U hU h => hp (Finset.mem_powerset.mp hU h)
    have hm : sieveMain (insert p Q) lam g = sieveMain Q lam g +
        g p * sieveMain Q (fun D => lam (insert p D)) g := by
      unfold sieveMain
      rw [Finset.sum_powerset_insert hp, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro D hD
      rw [Finset.prod_insert (ht D hD)]
      ring
    rw [hm, ih, ih, Finset.sum_powerset_insert hp, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro U hU
    rw [sieveTheta_insert p U (ht U hU),
      sieveAtom_insert_absent Q U p hp (Finset.mem_powerset.mp hU),
      sieveAtom_insert_present Q U p hp (Finset.mem_powerset.mp hU)]
    ring

omit [DecidableEq ι] in
theorem sieveDensity_pos (Q : Finset ι) (g : ι → ℚ)
    (hg : ∀ p ∈ Q, g p < 1) : 0 < sieveDensity Q g := by
  exact Finset.prod_pos (fun p hp => sub_pos.mpr (hg p hp))

theorem sieveAtom_eq_density_odds (Q U : Finset ι) (hU : U ⊆ Q)
    (g : ι → ℚ) (hg : ∀ p ∈ Q, g p ≠ 1) :
    sieveAtom Q U g = sieveDensity Q g * ∏ p ∈ U, g p / (1 - g p) := by
  have hn : (∏ p ∈ U, (1 - g p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => sub_ne_zero.mpr (Ne.symm (hg p (hU hp))))
  unfold sieveAtom sieveDensity
  rw [Finset.prod_div_distrib, ← Finset.prod_sdiff hU]
  field_simp
  ring

/-- The exact normalized identity used in Lemma 3.3(2). -/
theorem sieveMain_normalized (Q : Finset ι) (lam : Finset ι → ℚ)
    (g : ι → ℚ) (hzero : lam ∅ = 1) (hg : ∀ p ∈ Q, g p < 1) :
    sieveMain Q lam g / sieveDensity Q g =
      normalizedMain (Q.powerset.erase ∅) (sieveTheta lam) (fun p => g p / (1-g p)) := by
  have hV := ne_of_gt (sieveDensity_pos Q g hg)
  rw [sieveMain_eq_theta_atoms]
  simp_rw [div_eq_mul_inv, Finset.sum_mul]
  have he : ∀ U ∈ Q.powerset,
      sieveTheta lam U * sieveAtom Q U g * (sieveDensity Q g)⁻¹ =
        sieveTheta lam U * ∏ p ∈ U, g p / (1-g p) := by
    intro U hU
    rw [sieveAtom_eq_density_odds Q U (Finset.mem_powerset.mp hU) g
      (fun p hp => ne_of_lt (hg p hp))]
    calc
      _ = (sieveTheta lam U * ∏ p ∈ U, g p / (1-g p)) *
          (sieveDensity Q g * (sieveDensity Q g)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hV, mul_one]
  rw [Finset.sum_congr rfl he, ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset Q)]
  simp [normalizedMain, hzero, add_comm, div_eq_mul_inv]

/-- The normalized main term increases when local densities decrease. -/
theorem sieveMain_normalized_mono (Q : Finset ι) (lam : Finset ι → ℚ)
    (old new : ι → ℚ) (hl : SieveLower Q lam)
    (hn : ∀ p ∈ Q, 0 ≤ new p) (hle : ∀ p ∈ Q, new p ≤ old p)
    (ho : ∀ p ∈ Q, old p < 1) :
    sieveMain Q lam old / sieveDensity Q old ≤
      sieveMain Q lam new / sieveDensity Q new := by
  rw [sieveMain_normalized Q lam old hl.1 ho,
    sieveMain_normalized Q lam new hl.1 (fun p hp => lt_of_le_of_lt (hle p hp) (ho p hp))]
  unfold normalizedMain
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro U hU
  obtain ⟨hne, hU⟩ := Finset.mem_erase.mp hU
  have hsub := Finset.mem_powerset.mp hU
  apply mul_le_mul_of_nonpos_left _ (hl.2 U hsub (Finset.nonempty_iff_ne_empty.mpr hne))
  exact Finset.prod_le_prod
    (fun p hp => (odds_mono (hn p (hsub hp)) (hle p (hsub hp)) (ho p (hsub hp))).1)
    (fun p hp => (odds_mono (hn p (hsub hp)) (hle p (hsub hp)) (ho p (hsub hp))).2)

theorem sieveMain_scaled_transfer (Q : Finset ι) (lam : Finset ι → ℚ)
    (old new : ι → ℚ) (hl : SieveLower Q lam)
    (hn : ∀ p ∈ Q, 0 ≤ new p) (hle : ∀ p ∈ Q, new p ≤ old p)
    (ho : ∀ p ∈ Q, old p < 1) :
    sieveDensity Q new / sieveDensity Q old * sieveMain Q lam old ≤ sieveMain Q lam new := by
  have h := sieveMain_normalized_mono Q lam old new hl hn hle ho
  have hVn := sieveDensity_pos Q new (fun p hp => lt_of_le_of_lt (hle p hp) (ho p hp))
  have hm := (le_div_iff₀ hVn).mp h
  convert hm using 1; ring

theorem sieveMain_transfer (Q : Finset ι) (lam : Finset ι → ℚ)
    (old new : ι → ℚ) (hl : SieveLower Q lam)
    (hn : ∀ p ∈ Q, 0 ≤ new p) (hle : ∀ p ∈ Q, new p ≤ old p)
    (ho : ∀ p ∈ Q, old p < 1) (hm : 0 ≤ sieveMain Q lam old) :
    sieveMain Q lam old ≤ sieveMain Q lam new := by
  have hV := sieveDensity_pos Q old ho
  have hD : sieveDensity Q old ≤ sieveDensity Q new :=
    sieve_density_mono Q old new (fun p hp => le_of_lt (ho p hp)) hle
  have hratio : 1 ≤ sieveDensity Q new / sieveDensity Q old :=
    (le_div_iff₀ hV).mpr (by simpa using hD)
  calc
    sieveMain Q lam old ≤ sieveDensity Q new / sieveDensity Q old * sieveMain Q lam old := by
      simpa using mul_le_mul_of_nonneg_right hratio hm
    _ ≤ sieveMain Q lam new := sieveMain_scaled_transfer Q lam old new hl hn hle ho

end TwinJacobsthal
