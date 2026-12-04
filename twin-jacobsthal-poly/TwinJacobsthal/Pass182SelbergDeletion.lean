import TwinJacobsthal.Pass182RankinFiber

namespace TwinJacobsthal.Pass182
open scoped BigOperators

/-- The Euler factor accounting for primes excluded by the cofactors. -/
noncomputable def rankinDeletionFactor (m : ℕ) : ℚ :=
  ∏ p ∈ m.primeFactors.filter (5 ≤ ·), (1 + 2/((p:ℚ)-2))

private theorem deletion_local_nonneg {p : ℕ} (hp : 5 ≤ p) : 0 ≤ (2:ℚ)/((p:ℚ)-2) := by
  have hp' : (5:ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by norm_num) (by linarith)

private theorem one_le_deletion_product (s : Finset ℕ) (hs : ∀ p ∈ s, 5 ≤ p) :
    (1:ℚ) ≤ ∏ p ∈ s, (1 + 2/((p:ℚ)-2)) := by
  calc
    _ = ∏ _p ∈ s, (1:ℚ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) fun p hp =>
      le_add_of_nonneg_right (deletion_local_nonneg (hs p hp))

theorem rankin_deletion_one_le (m : ℕ) : 1 ≤ rankinDeletionFactor m := by
  unfold rankinDeletionFactor
  exact one_le_deletion_product _ (fun p hp => (Finset.mem_filter.mp hp).2)

theorem rankin_deletion_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    rankinDeletionFactor (a*b) = rankinDeletionFactor a * rankinDeletionFactor b := by
  unfold rankinDeletionFactor
  rw [Nat.primeFactors_mul ha.ne' hb.ne', Finset.filter_union, Finset.prod_union]
  apply Finset.disjoint_left.mpr
  intro p hpa hpb
  obtain ⟨hpr,hda,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpa).1
  have hdb := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpb).1).2.1
  have hd := Nat.dvd_gcd hda hdb
  exact hpr.not_dvd_one (hab.gcd_eq_one ▸ hd)

/-- Decompose a squarefree divisor into the primes kept in the sieve and
the primes removed from it. Dropping the cutoff on the removed part gives
an Euler product times the mass of the restricted sieve. -/
theorem selbergG2_remove_support {P Q : Finset ℕ} (hQP : Q ⊆ P)
    (hP : ∀ p ∈ P, 5 ≤ p) (ξ : ℝ) :
    selbergG2 P ξ ≤ selbergG2 Q ξ * ∏ p ∈ P \ Q, (1 + 2/((p:ℚ)-2)) := by
  classical
  let D := selbergDivisorFamily P ξ
  let E := selbergDivisorFamily Q ξ
  let B := (P \ Q).powerset
  let f : Finset ℕ → Finset ℕ × Finset ℕ := fun d => (d ∩ Q, d \ Q)
  let w : Finset ℕ × Finset ℕ → ℚ := fun t => selbergPrimeMass t.1 * selbergPrimeMass t.2
  have hf : Function.Injective f := by
    intro d e he
    have hleft := congrArg Prod.fst he
    have hright := congrArg Prod.snd he
    change d ∩ Q = e ∩ Q at hleft
    change d \ Q = e \ Q at hright
    rw [← Finset.sdiff_union_inter d Q, hleft, hright, Finset.sdiff_union_inter]
  have hprod : D.image f ⊆ E ×ˢ B := by
    intro t ht
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp ht
    have hm := mem_selbergDivisorFamily.mp hd
    have hd' := selbergDivisorFamily_downward hP ξ d hd (d ∩ Q) Finset.inter_subset_left
    refine Finset.mem_product.mpr ⟨mem_selbergDivisorFamily.mpr ⟨Finset.inter_subset_right,
      (mem_selbergDivisorFamily.mp hd').2⟩, Finset.mem_powerset.mpr ?_⟩
    intro p hp
    have h := Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨hm.1 h.1,h.2⟩
  have hnonneg (t : Finset ℕ × Finset ℕ) (ht : t ∈ E ×ˢ B) : 0 ≤ w t := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp ht
    refine mul_nonneg (selbergPrimeMass_pos hP ((mem_selbergDivisorFamily.mp h₁).1.trans hQP)).le ?_
    exact (selbergPrimeMass_pos hP ((Finset.mem_powerset.mp h₂).trans Finset.sdiff_subset)).le
  have hmass (d : Finset ℕ) : w (f d) = selbergPrimeMass d := by
    change selbergPrimeMass (d ∩ Q) * selbergPrimeMass (d \ Q) = _
    rw [mul_comm]
    unfold selbergPrimeMass
    rw [← Finset.prod_union, Finset.sdiff_union_inter]
    exact Finset.disjoint_left.mpr fun p h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 (Finset.mem_inter.mp h₂).2
  change (∑ d ∈ D, selbergPrimeMass d) ≤
    (∑ d ∈ E, selbergPrimeMass d) * ∏ p ∈ P \ Q, (1 + 2/((p:ℚ)-2))
  calc
    _ = ∑ t ∈ D.image f, w t := by
      rw [Finset.sum_image (fun _ _ _ _ h => hf h)]
      simp_rw [hmass]
    _ ≤ ∑ t ∈ E ×ˢ B, w t :=
      Finset.sum_le_sum_of_subset_of_nonneg hprod (fun t ht _ => hnonneg t ht)
    _ = _ := by
      rw [Finset.sum_product]
      simp only [w, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [Finset.prod_one_add]
      rfl

theorem selbergQ6_support_mono {P Q : Finset ℕ} (hQP : Q ⊆ P)
    (hP : ∀ p ∈ P, 5 ≤ p) (ξ : ℝ) :
    selbergQ6 Q ξ ≤ selbergQ6 P ξ := by
  rw [selbergQ6_eq_prime_product_sum,selbergQ6_eq_prime_product_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨hs,hl⟩ := mem_selbergDivisorFamily.mp hd
    exact mem_selbergDivisorFamily.mpr ⟨hs.trans hQP,hl⟩
  · intro d hd _
    apply Finset.prod_nonneg
    intro p hp
    have hp' : (5:ℚ) ≤ p := by exact_mod_cast (hP p ((mem_selbergDivisorFamily.mp hd).1 hp))
    exact div_nonneg (by positivity) (by linarith)

theorem rankin_fiber_mass_deletion {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (ξ : ℝ) :
    selbergG2 (contourPrimeSupport ξ) ξ ≤
      rankinDeletionFactor (a*b) * selbergG2 (rankinFiberSupport ξ a b) ξ := by
  let P := contourPrimeSupport ξ
  let Q := rankinFiberSupport ξ a b
  have hQP : Q ⊆ P := Finset.filter_subset _ _
  have hP (p : ℕ) (hp : p ∈ P) := (mem_contourPrimeSupport.mp hp).2.1
  have hs : P \ Q ⊆ (a*b).primeFactors.filter (5 ≤ ·) := by
    intro p hp
    obtain ⟨hpP,hpQ⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpr,h5,_⟩ := mem_contourPrimeSupport.mp hpP
    have hd : p ∣ a*b := by
      by_contra h
      exact hpQ (Finset.mem_filter.mpr ⟨hpP,h⟩)
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr,hd,(Nat.mul_pos ha hb).ne'⟩,h5⟩
  have hprod : (∏ p ∈ P \ Q, (1 + 2/((p:ℚ)-2))) ≤ rankinDeletionFactor (a*b) := by
    unfold rankinDeletionFactor
    rw [← Finset.prod_sdiff hs]
    have hnonneg : 0 ≤ ∏ p ∈ P \ Q, (1 + 2/((p:ℚ)-2)) := by
      exact Finset.prod_nonneg fun p hp => by
        have h₀ := deletion_local_nonneg (hP p (Finset.mem_sdiff.mp hp).1)
        linarith
    exact le_mul_of_one_le_left hnonneg (one_le_deletion_product _
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2))
  have hG : 0 ≤ selbergG2 Q ξ := by
    unfold selbergG2 selbergMass
    exact Finset.sum_nonneg fun d hd => (selbergPrimeMass_pos
      (fun p hp => hP p (hQP hp)) (mem_selbergDivisorFamily.mp hd).1).le
  exact (selbergG2_remove_support hQP hP ξ).trans
    ((mul_le_mul_of_nonneg_left hprod hG).trans_eq (mul_comm _ _))

/-- The actual cofactor fiber bounded by the unrestricted Selberg sums and
the explicit support-deletion factor. -/
theorem rankin_fiber_unrestricted {U x g a b : ℕ} (hg : 0 < g) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) {ξ : ℝ} (hξ : 1 < ξ) (hξx : ξ ≤ (x:ℝ)) :
    ((rankinFiber U x g a b).card : ℝ) ≤
      (rankinDeletionFactor a:ℝ)*(rankinDeletionFactor b:ℝ)*((U:ℝ)/((2*g*a*b:ℕ):ℝ)+1)/G2 ξ+
      ((rankinDeletionFactor a:ℝ)*(rankinDeletionFactor b:ℝ)*(Q6 ξ/G2 ξ))^2 := by
  let Q := rankinFiberSupport ξ a b
  let P := contourPrimeSupport ξ
  let H := rankinDeletionFactor (a*b)
  let L := (U:ℚ)/((2*g*a*b:ℕ):ℚ)+1
  have hQP : Q ⊆ P := Finset.filter_subset _ _
  have hP (p : ℕ) (hp : p ∈ P) := (mem_contourPrimeSupport.mp hp).2.1
  have hGS := selbergG2_pos (fun p hp => hP p (hQP hp)) hξ
  have hGP := selbergG2_pos hP hξ
  have hG := rankin_fiber_mass_deletion ha hb ξ
  have hI : 1/selbergG2 Q ξ ≤ H/selbergG2 P ξ :=
    (div_le_div_iff₀ hGS hGP).mpr (by rw [one_mul]; exact hG)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hmain : L/selbergG2 Q ξ ≤ H*L/selbergG2 P ξ := by
    calc
      _ ≤ L*(H/selbergG2 P ξ) := by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hI hL
      _ = _ := by ring
  have hQ₀ : 0 ≤ selbergQ6 Q ξ := by
    rw [selbergQ6_eq_prime_product_sum]
    apply Finset.sum_nonneg
    intro d hd
    apply Finset.prod_nonneg
    intro p hp
    have h₀ : (5:ℚ) ≤ p := by exact_mod_cast (hP p (hQP ((mem_selbergDivisorFamily.mp hd).1 hp)))
    exact div_nonneg (by positivity) (by linarith)
  have hQ := selbergQ6_support_mono hQP hP ξ
  have hratio : selbergQ6 Q ξ/selbergG2 Q ξ ≤ H*(selbergQ6 P ξ/selbergG2 P ξ) := by
    calc
      _ ≤ selbergQ6 P ξ/selbergG2 Q ξ := div_le_div_of_nonneg_right hQ hGS.le
      _ ≤ selbergQ6 P ξ*(H/selbergG2 P ξ) := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hI (hQ₀.trans hQ)
      _ = _ := by ring
  have h : ((rankinFiber U x g a b).card : ℚ) ≤
      H*L/selbergG2 P ξ+(H*(selbergQ6 P ξ/selbergG2 P ξ))^2 :=
    (rankin_fiber_selberg (U:=U) hg ha hb hab hξ hξx).trans
      (add_le_add hmain (pow_le_pow_left₀ (div_nonneg hQ₀ hGS.le) hratio _))
  have hh := (Rat.cast_le (K:=ℝ)).mpr h
  dsimp only [H,L,P] at hh
  push_cast at hh
  rw [selbergG2_cast_contour,selbergQ6_cast_contour,rankin_deletion_mul ha hb hab,Rat.cast_mul] at hh
  simpa only [Nat.cast_mul] using hh

end TwinJacobsthal.Pass182
