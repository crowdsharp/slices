import Oppermann.WeightedUpperSieve

/-! Precise interfaces for the published linear sieve and its auxiliary bounds.
These are propositions supplied as theorem arguments, never added axioms.
References: Bordignon--Johnston--Starichkova, arXiv:2207.09452v6,
Theorem 6 and Table 1 (Theorem 2.1 in the manuscript's numbering);
Johnston et al., arXiv:2601.15564v2, Lemmas 3.1--3.4;
Campbell, arXiv:2603.10356v2, Lemmas 2.2--2.5. -/
namespace Oppermann
open scoped BigOperators

noncomputable def exceptionalProduct (Q : Finset ℕ) : ℝ := (∏ q ∈ Q, q : ℕ)

noncomputable def partialMertensProduct (u z : ℝ) : ℝ :=
  ∏ p ∈ primeWindow u z, (1-1/(p : ℝ))⁻¹

noncomputable def excludedMertensProduct (Q : Finset ℕ) (u z : ℝ) : ℝ :=
  ∏ p ∈ (primeWindow u z \ Q), (1-1/(p : ℝ))⁻¹

/-- Equation (7), including every real lower endpoint u. -/
def SieveAdmissibleAt (Q : Finset ℕ) (ε z : ℝ) : Prop :=
  ∀ u : ℝ, 1 < u → u < z →
    excludedMertensProduct Q u z < (1+ε)*Real.log z / Real.log u

def SieveAdmissibleAbove (Q : Finset ℕ) (ε T : ℝ) : Prop :=
  ∀ z : ℝ, T ≤ z → SieveAdmissibleAt Q ε z

/-- Published partial Mertens estimate above a threshold, initially for u>=3. -/
def PartialMertensInput (Z ε : ℝ) : Prop := ∀ z u : ℝ,
  Z ≤ z → 3 ≤ u → u < z →
    partialMertensProduct u z < (1+ε)*Real.log z / Real.log u

/-- Published upper estimate, restricted to g(d)=1/d, all primes, and nonempty
finite positive sequences. Empty sequences are treated separately in Lean. -/
def PublishedUpperSieveInput (F C₁ : ℝ → ℝ) : Prop :=
  ∀ (B Q : Finset ℕ) (u D ε : ℝ),
  B.Nonempty → (∀ b ∈ B, 0 < b) → (∀ q ∈ Q, q.Prime) →
  2 ≤ u → u ≤ D → 0 < ε → ε ≤ 1/74 → SieveAdmissibleAt Q ε u →
  ((siftedSet B u).card : ℝ) < (B.card : ℝ)*sieveDensity u *
    (F (Real.log D/Real.log u) + ε*C₁ ε*Real.exp 2*sieveH (Real.log D/Real.log u)) +
      ∑ d ∈ remainderDivisors u (exceptionalProduct Q*D), |basicRemainder B d|

def UpperClosedFormInput (γ : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 3 → F s = 2*Real.exp γ/s

def MertensUpperInput (γ : ℝ) : Prop :=
  ∀ z : ℝ, 1 < z → MertensUpperAt γ z

/-- Only the coefficient-table entries and monotonicity needed by this paper. -/
structure UpperCoefficientInput (C₁ : ℝ → ℝ) : Prop where
  nonneg : ∀ ε ∈ Set.Ioc (0 : ℝ) (1/74), 0 ≤ C₁ ε
  monotone : MonotoneOn C₁ (Set.Ioc (0 : ℝ) (1/74))
  row800 : C₁ (1/800) ≤ 115
  row2000 : C₁ (1/2000) ≤ 109

theorem exceptionalProduct_pos {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) :
    0 < exceptionalProduct Q := by
  unfold exceptionalProduct
  exact_mod_cast Finset.prod_pos (fun q hq => (hQ q hq).pos)

theorem exceptionalProduct_two : exceptionalProduct {2} = 2 := by
  norm_num [exceptionalProduct]

theorem sieveDensity_pos (u : ℝ) : 0 < sieveDensity u := by
  unfold sieveDensity
  apply Finset.prod_pos
  intro p hp
  have hpp := (mem_primeWindow.mp hp).1
  have hpR : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < p)).mpr hpR)

theorem consecutivePositive_pos {A : Finset ℕ} (hA : ConsecutivePositive A) :
    ∀ a ∈ A, 0 < a := by
  obtain ⟨l,r,_,rfl⟩ := hA
  intro a ha
  exact Nat.zero_lt_of_lt (Finset.mem_Ioc.mp ha).1

/-- Excluding 2 changes no primes when the lower endpoint is at least 3. -/
theorem primeWindow_sdiff_two_of_three_le {u z : ℝ} (hu : 3 ≤ u) :
    primeWindow u z \ {2} = primeWindow u z := by
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_singleton, and_iff_left_iff_imp]
  intro hp he
  subst p
  have hlo := (mem_primeWindow.mp hp).2.1
  norm_num at hlo
  linarith

/-- For 1<u<3, the primes other than 2 are exactly those starting at 3. -/
theorem primeWindow_sdiff_two_below_three {u z : ℝ} (hu : u < 3) :
    primeWindow u z \ {2} = primeWindow 3 z := by
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_singleton, mem_primeWindow]
  constructor
  · rintro ⟨⟨hpp,_,hpz⟩,hp2⟩
    have hp3 : 3 ≤ p := by have := hpp.two_le; omega
    exact ⟨hpp,by exact_mod_cast hp3,hpz⟩
  · rintro ⟨hpp,hp3,hpz⟩
    refine ⟨⟨hpp,by linarith,hpz⟩,?_⟩
    intro he
    subst p
    norm_num at hp3

/-- The manuscript's extension of the partial Mertens estimate to all 1<u<z. -/
theorem admissible_two_of_partial_mertens {Z ε z : ℝ}
    (hpartial : PartialMertensInput Z ε) (hZ : 3 < Z) (hε : 0 ≤ ε) (hz : Z ≤ z) :
    SieveAdmissibleAt {2} ε z := by
  intro u hu huz
  by_cases hu3 : 3 ≤ u
  · simpa only [excludedMertensProduct, primeWindow_sdiff_two_of_three_le hu3,
      partialMertensProduct] using hpartial z u hz hu3 huz
  · have hu3' : u < 3 := lt_of_not_ge hu3
    have hbase := hpartial z 3 hz le_rfl (hZ.trans_le hz)
    have hlogu := Real.log_pos hu
    have hlogle := Real.log_le_log (by linarith : 0 < u) hu3'.le
    have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
    have hcoef : 0 ≤ (1+ε)*Real.log z := by positivity
    have hdiv := div_le_div_of_nonneg_left hcoef hlogu hlogle
    simpa only [excludedMertensProduct, primeWindow_sdiff_two_below_three hu3',
      partialMertensProduct] using hbase.trans_le hdiv

theorem admissibleAbove_two_of_partial_mertens {Z ε T : ℝ}
    (hpartial : PartialMertensInput Z ε) (hZ : 3 < Z) (hε : 0 ≤ ε) (hZT : Z ≤ T) :
    SieveAdmissibleAbove {2} ε T := by
  intro z hz
  exact admissible_two_of_partial_mertens hpartial hZ hε (hZT.trans hz)

theorem window1_epsilon_and_upper_coefficient {C₁ : ℝ → ℝ}
    (hC : UpperCoefficientInput C₁) :
    (0 : ℝ) < 113/100000 ∧ (113/100000 : ℝ) ≤ 1/74 ∧
    0 ≤ C₁ (113/100000) ∧ C₁ (113/100000) ≤ 115 := by
  refine ⟨by norm_num, by norm_num, hC.nonneg _ (by norm_num), ?_⟩
  exact (hC.monotone (by norm_num) (by norm_num) (by norm_num : (113/100000 : ℝ) ≤ 1/800)).trans hC.row800

theorem window2_epsilon_and_upper_coefficient {C₁ : ℝ → ℝ}
    (hC : UpperCoefficientInput C₁) :
    (0 : ℝ) < 7/25000 ∧ (7/25000 : ℝ) ≤ 1/74 ∧
    0 ≤ C₁ (7/25000) ∧ C₁ (7/25000) ≤ 109 := by
  refine ⟨by norm_num, by norm_num, hC.nonneg _ (by norm_num), ?_⟩
  exact (hC.monotone (by norm_num) (by norm_num) (by norm_num : (7/25000 : ℝ) ≤ 1/2000)).trans hC.row2000

end Oppermann
