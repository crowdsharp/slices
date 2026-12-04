import TwinJacobsthal.Pass182SelbergDeletion

namespace TwinJacobsthal.Pass182
open scoped BigOperators
open Pass180 Pass181

/-- The possible normalized cofactors. When the gcd is one both cofactors
are odd. -/
noncomputable def rankinCofactorDomain (W g : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (W/g)).filter fun a => g ≠ 1 ∨ a % 2 = 1

noncomputable def rankinCofactorPairs (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun ab => ab.1.Coprime ab.2

noncomputable def rankinDeletionHarmonic (S : Finset ℕ) : ℝ :=
  ∑ a ∈ S, (rankinDeletionFactor a:ℝ)/(a:ℝ)

noncomputable def rankinDeletionMass (S : Finset ℕ) : ℝ :=
  ∑ a ∈ S, (rankinDeletionFactor a:ℝ)

noncomputable def rankinDeletionSquareMass (S : Finset ℕ) : ℝ :=
  ∑ a ∈ S, (rankinDeletionFactor a:ℝ)^2

noncomputable def rankinCofactorMajorant (U g : ℕ) (S : Finset ℕ) (ξ : ℝ) : ℝ :=
  ((U:ℝ)/(2*(g:ℝ)))/G2 ξ*(rankinDeletionHarmonic S)^2+
  (1/G2 ξ)*(rankinDeletionMass S)^2+
  (Q6 ξ/G2 ξ)^2*(rankinDeletionSquareMass S)^2

private theorem rankin_cofactor_parity {u U x : ℕ} (hx : 2 ≤ x)
    (B : RankinCofactorPair u U x) (hg : B.g = 1) :
    B.a₁ % 2 = 1 ∧ B.a₂ % 2 = 1 := by
  have hq : B.q₁ % 2 = 1 :=
    B.prime₁.eq_two_or_odd.resolve_left (by have := B.cutoff₁; omega)
  have hr : B.q₂ % 2 = 1 :=
    B.prime₂.eq_two_or_odd.resolve_left (by have := B.cutoff₂; omega)
  have h₁ : u % 2 = B.a₁ % 2 := by
    conv_lhs => rw [B.factor₁,hg,one_mul,Nat.mul_mod,hq,Nat.mul_one,Nat.mod_mod]
  have h₂ : (u+2) % 2 = B.a₂ % 2 := by
    conv_lhs => rw [B.factor₂,hg,one_mul,Nat.mul_mod,hr,Nat.mul_one,Nat.mod_mod]
  have he : B.a₁ % 2 = B.a₂ % 2 := by omega
  have hodd : B.a₁ % 2 = 1 := by
    by_cases h : B.a₁ % 2 = 1
    · exact h
    exfalso
    have hd₁ : 2 ∣ B.a₁ := Nat.dvd_of_mod_eq_zero (by omega)
    have hd₂ : 2 ∣ B.a₂ := Nat.dvd_of_mod_eq_zero (by omega)
    exact Nat.prime_two.not_dvd_one (B.coprime.gcd_eq_one ▸ Nat.dvd_gcd hd₁ hd₂)
  exact ⟨hodd,he ▸ hodd⟩

private theorem rankin_cofactor_mem_domain {u U x : ℕ} (hu : 0 < u) (hx : 2 ≤ x)
    (B : RankinCofactorPair u U x) :
    B.a₁ ∈ rankinCofactorDomain ((U+2)/(x+1)) B.g ∧
      B.a₂ ∈ rankinCofactorDomain ((U+2)/(x+1)) B.g := by
  have hg : 0 < B.g := by rcases B.gcd_cases with h | h <;> omega
  have ha : 1 ≤ B.a₁ := by
    by_contra! h
    have hz : B.a₁ = 0 := by omega
    have hU := B.factor₁
    rw [hz,mul_zero,zero_mul] at hU
    omega
  have hb : 1 ≤ B.a₂ := by
    by_contra! h
    have hz : B.a₂ = 0 := by omega
    have hU := B.factor₂
    rw [hz,mul_zero,zero_mul] at hU
    omega
  have haW : B.a₁ ≤ ((U+2)/(x+1))/B.g :=
    (Nat.le_div_iff_mul_le hg).mpr (by rw [mul_comm]; exact B.size₁)
  have hbW : B.a₂ ≤ ((U+2)/(x+1))/B.g :=
    (Nat.le_div_iff_mul_le hg).mpr (by rw [mul_comm]; exact B.size₂)
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha,haW⟩,?_⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb,hbW⟩,?_⟩⟩
  · by_cases h : B.g = 1
    · exact Or.inr (rankin_cofactor_parity hx B h).1
    · exact Or.inl h
  · by_cases h : B.g = 1
    · exact Or.inr (rankin_cofactor_parity hx B h).2
    · exact Or.inl h

private theorem sum_separable (S : Finset ℕ) (c : ℝ) (f : ℕ → ℝ) :
    (∑ ab ∈ S ×ˢ S, c*f ab.1*f ab.2) = c*(∑ a ∈ S, f a)^2 := by
  rw [Finset.sum_product]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Finset.mul_sum]
  ring

theorem rankin_fibers_majorized {U x g : ℕ} (hg : 0 < g) {S : Finset ℕ}
    (hS : ∀ a ∈ S, 0 < a) {ξ : ℝ} (hξ : 1 < ξ) (hξx : ξ ≤ (x:ℝ)) :
    (((rankinCofactorPairs S).biUnion fun ab => rankinFiber U x g ab.1 ab.2).card:ℝ) ≤
      rankinCofactorMajorant U g S ξ := by
  let D (a : ℕ) : ℝ := rankinDeletionFactor a
  have hD (a : ℕ) : 0 ≤ D a := by
    have h : (0:ℚ) ≤ rankinDeletionFactor a := zero_le_one.trans (rankin_deletion_one_le a)
    exact Rat.cast_nonneg.mpr h
  have hG : 0 < G2 ξ := by
    rw [← selbergG2_cast_contour]
    exact_mod_cast selbergG2_pos (fun _ hp => (mem_contourPrimeSupport.mp hp).2.1) hξ
  let f (ab : ℕ × ℕ) : ℝ :=
    ((U:ℝ)/(2*(g:ℝ)))/G2 ξ*(D ab.1/(ab.1:ℝ))*(D ab.2/(ab.2:ℝ))+
    (1/G2 ξ)*D ab.1*D ab.2+
    (Q6 ξ/G2 ξ)^2*(D ab.1)^2*(D ab.2)^2
  calc
    _ ≤ ∑ ab ∈ rankinCofactorPairs S, ((rankinFiber U x g ab.1 ab.2).card:ℝ) := by
      exact_mod_cast Finset.card_biUnion_le (s:=rankinCofactorPairs S)
        (t:= fun ab => rankinFiber U x g ab.1 ab.2)
    _ ≤ ∑ ab ∈ rankinCofactorPairs S, f ab := by
      apply Finset.sum_le_sum
      intro ab hab
      obtain ⟨hs,hcop⟩ := Finset.mem_filter.mp hab
      obtain ⟨hs₁,hs₂⟩ := Finset.mem_product.mp hs
      refine (rankin_fiber_unrestricted (U:=U) hg (hS _ hs₁) (hS _ hs₂) hcop hξ hξx).trans_eq ?_
      dsimp [f,D]
      push_cast
      ring
    _ ≤ ∑ ab ∈ S ×ˢ S, f ab := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun ab hab _ => ?_)
      have h₁ := hD ab.1
      have h₂ := hD ab.2
      dsimp [f]
      positivity
    _ = _ := by
      unfold f rankinCofactorMajorant rankinDeletionHarmonic rankinDeletionMass rankinDeletionSquareMass
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
        sum_separable S _ (fun a => D a / (a:ℝ)),
        sum_separable S _ D, sum_separable S _ (fun a => (D a)^2)]

/-- Sum the Selberg bounds for the actual non-smooth candidate set. -/
theorem rankin_cofactor_count_majorized {U x : ℕ} (hx : 2 ≤ x)
    {ξ : ℝ} (hξ : 1 < ξ) (hξx : ξ ≤ (x:ℝ)) :
    let W := (U+2)/(x+1)
    ((rankinCofactorCandidates U x).card:ℝ) ≤
      rankinCofactorMajorant U 1 (rankinCofactorDomain W 1) ξ+
      rankinCofactorMajorant U 2 (rankinCofactorDomain W 2) ξ := by
  classical
  let W := (U+2)/(x+1)
  let S (g : ℕ) := rankinCofactorDomain W g
  let F (g : ℕ) := (rankinCofactorPairs (S g)).biUnion fun ab => rankinFiber U x g ab.1 ab.2
  have hS (g a : ℕ) (ha : a ∈ S g) : 0 < a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  have hsub : rankinCofactorCandidates U x ⊆ F 1 ∪ F 2 := by
    intro u hu
    obtain ⟨huI,⟨B⟩⟩ := Finset.mem_filter.mp hu
    have hs := rankin_cofactor_mem_domain (Finset.mem_Icc.mp huI).1 hx B
    have hF : u ∈ F B.g := by
      refine Finset.mem_biUnion.mpr ⟨(B.a₁,B.a₂), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hs,B.coprime⟩
      · exact Finset.mem_filter.mpr ⟨huI,B.q₁,B.q₂,B.prime₁,B.prime₂,
          B.cutoff₁,B.cutoff₂,B.factor₁,B.factor₂⟩
    rcases B.gcd_cases with hg | hg
    · exact Finset.mem_union_left _ (hg ▸ hF)
    · exact Finset.mem_union_right _ (hg ▸ hF)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le (F 1) (F 2))
  have hR : ((rankinCofactorCandidates U x).card:ℝ) ≤ ((F 1).card:ℝ)+((F 2).card:ℝ) := by
    exact_mod_cast hcard
  refine hR.trans ?_
  exact add_le_add (rankin_fibers_majorized (by decide) (hS 1) hξ hξx)
    (rankin_fibers_majorized (by decide) (hS 2) hξ hξx)

end TwinJacobsthal.Pass182
