import Oppermann.SieveApplication

/-! Lower-sieve application and the interface to the proved finite Richert
inequality. All published analytic estimates remain explicit hypotheses. -/
namespace Oppermann
open scoped BigOperators

def PublishedLowerSieveInput (f C₂ : ℝ → ℝ) : Prop :=
  ∀ (B Q : Finset ℕ) (u D ε : ℝ),
  B.Nonempty → (∀ b ∈ B, 0 < b) → (∀ q ∈ Q, q.Prime) →
  2 ≤ u → u^2 ≤ D → 0 < ε → ε ≤ 1/74 → SieveAdmissibleAt Q ε u →
  (B.card : ℝ)*sieveDensity u *
    (f (Real.log D/Real.log u) - ε*C₂ ε*Real.exp 2*sieveH (Real.log D/Real.log u)) -
      (∑ d ∈ remainderDivisors u (exceptionalProduct Q*D), |basicRemainder B d|) <
    (siftedSet B u).card

def LowerClosedFormInput (γ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, 2 ≤ s → s ≤ 4 → f s = 2*Real.exp γ*Real.log (s-1)/s

def MertensLowerInput (γ : ℝ) : Prop := ∀ z : ℝ, 285 ≤ z →
  Real.exp (-γ)/Real.log z*(1-1/(2*(Real.log z)^2)) < sieveDensity z

structure LowerCoefficientInput (C₂ : ℝ → ℝ) : Prop where
  nonneg : ∀ ε ∈ Set.Ioc (0 : ℝ) (1/74), 0 ≤ C₂ ε
  monotone : MonotoneOn C₂ (Set.Ioc (0 : ℝ) (1/74))
  row800 : C₂ (1/800) ≤ 116
  row2000 : C₂ (1/2000) ≤ 110

noncomputable def lowerSieveKernel (γ ε C u D : ℝ) : ℝ :=
  1/Real.log u*(1-1/(2*(Real.log u)^2)) *
    ((2*Real.log (Real.log D/Real.log u-1) -
      3*Real.exp (-γ)*ε*C*Real.exp (2-Real.log D/Real.log u))/(Real.log D/Real.log u))

theorem window1_lower_coefficient {C₂ : ℝ → ℝ} (hC : LowerCoefficientInput C₂) :
    0 ≤ C₂ (113/100000) ∧ C₂ (113/100000) ≤ 116 := by
  refine ⟨hC.nonneg _ (by norm_num), ?_⟩
  exact (hC.monotone (by norm_num) (by norm_num) (by norm_num : (113/100000 : ℝ) ≤ 1/800)).trans hC.row800

theorem window2_lower_coefficient {C₂ : ℝ → ℝ} (hC : LowerCoefficientInput C₂) :
    0 ≤ C₂ (7/25000) ∧ C₂ (7/25000) ≤ 110 := by
  refine ⟨hC.nonneg _ (by norm_num), ?_⟩
  exact (hC.monotone (by norm_num) (by norm_num) (by norm_num : (7/25000 : ℝ) ≤ 1/2000)).trans hC.row2000

theorem basicRemainder_divisor_sum_lt {A : Finset ℕ} (hA : ConsecutivePositive A)
    {u L : ℝ} (hL : 0 < L) :
    (∑ d ∈ remainderDivisors u L, |basicRemainder A d|) < L := by
  calc
    _ ≤ ∑ _d ∈ remainderDivisors u L, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact (consecutive_divisibility_error hA (remainderDivisors_positive_below hd).1).le
    _ = ((remainderDivisors u L).card : ℝ) := by simp
    _ < L := card_positive_below_real hL (fun _ hd => remainderDivisors_positive_below hd)

theorem lower_sieve_ratio_two_le {u D : ℝ} (hu : 1 < u) (hD : u^2 ≤ D) :
    2 ≤ Real.log D/Real.log u := by
  have hu0 : 0 < u := by linarith
  have hlog := Real.log_le_log (pow_pos hu0 2) hD
  rw [Real.log_pow] at hlog
  norm_num at hlog
  exact (le_div_iff₀ (Real.log_pos hu)).mpr hlog

/-- Lower-sieve count with its actual remainder replaced by the strict QD bound.
The proof includes the empty-sequence case and the gamma cancellation. -/
theorem lower_sieve_count_from_published
    {f C₂ : ℝ → ℝ} {γ : ℝ}
    (hsieve : PublishedLowerSieveInput f C₂) (hform : LowerClosedFormInput γ f)
    (hmertens : MertensLowerInput γ)
    {A Q : Finset ℕ} (hA : ConsecutivePositive A) (hQ : ∀ q ∈ Q, q.Prime)
    {u D ε C : ℝ} (hu : 285 ≤ u) (hD : u^2 ≤ D)
    (hs4 : Real.log D/Real.log u ≤ 4)
    (hε : 0 < ε) (hεmax : ε ≤ 1/74) (hC : 0 ≤ C) (hcoeff : C₂ ε ≤ C)
    (hadm : SieveAdmissibleAt Q ε u)
    (hbracket : 0 < 2*Real.log (Real.log D/Real.log u-1) -
      3*Real.exp (-γ)*ε*C*Real.exp (2-Real.log D/Real.log u)) :
    (A.card : ℝ)*lowerSieveKernel γ ε C u D - exceptionalProduct Q*D <
      (siftedSet A u).card := by
  have hu1 : 1 < u := by linarith
  have hDpos : 0 < D := (pow_pos (by linarith : 0 < u) 2).trans_le hD
  have hQD := mul_pos (exceptionalProduct_pos hQ) hDpos
  by_cases hne : A.Nonempty
  · have hs2 := lower_sieve_ratio_two_le hu1 hD
    have hspos : 0 < Real.log D/Real.log u := by linarith
    have hcancel := gamma_cancellation_lower hs2 hε.le hC (sieveDensity_pos u).le
      (hform _ hs2 hs4) (hmertens u hu) hbracket
    have hcount : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
    have hscaled := mul_le_mul_of_nonneg_left hcancel.le hcount
    have herr : ε*C₂ ε*Real.exp 2*sieveH (Real.log D/Real.log u) ≤
        ε*C*Real.exp 2*sieveH (Real.log D/Real.log u) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hε.le) (Real.exp_pos 2).le)
        (sieveH_pos hspos).le
    have hmain := mul_le_mul_of_nonneg_left
      (sub_le_sub_left herr (f (Real.log D/Real.log u)))
      (mul_nonneg hcount (sieveDensity_pos u).le)
    have hrem := basicRemainder_divisor_sum_lt (u := u) hA hQD
    have hraw := hsieve A Q u D ε hne (consecutivePositive_pos hA) hQ (by linarith)
      hD hε hεmax hadm
    dsimp [lowerSieveKernel]
    nlinarith [hscaled, hmain]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simpa [siftedSet] using neg_neg_of_pos hQD

/-- The prime-square estimate supplies an actual square-factor loss bound. -/
theorem prime_square_loss_from_sum_bound {A : Finset ℕ} (hA : ConsecutivePositive A)
    {H z y V : ℝ} (hcard : (A.card : ℝ) ≤ H) (hy : 0 < y)
    (hV : (∑ p ∈ primeWindow z y, 1/(p : ℝ)^2) ≤ V) :
    (∑ p ∈ primeWindow z y, ((divisibleSet A (p^2)).card : ℝ)) < H*V+y := by
  have hV0 : 0 ≤ V := (Finset.sum_nonneg (fun _ _ => by positivity)).trans hV
  have hsum := mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card)
  have hsize := mul_le_mul_of_nonneg_right hcard hV0
  have hbase := consecutive_prime_square_loss_bound (z := z) (y := y) hA
  have hprime := primeWindow_card_lt (z := z) hy
  linarith

/-- Combine verified lower, weighted-upper and square-loss bounds with the
actual finite Richert theorem. No Richert-counting hypothesis is assumed. -/
theorem richert_lower_from_sieve_bounds
    {A : Finset ℕ} {k : ℕ} {X k₁ k₂ L U B : ℝ}
    (hpos : ∀ a ∈ A, 0 < a) (hmax : ∀ a ∈ A, (a : ℝ) ≤ X)
    (hX : 1 < X) (hk : 0 < k) (hk₂ : 1 < k₂) (hk₂k : k₂ < (k : ℝ)+1)
    (hL : L ≤ (siftedSet A (X ^ (1/k₁))).card)
    (hU : weightedSiftedSum A X k₁ k₂ < U)
    (hB : (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
      ((divisibleSet A (p^2)).card : ℝ)) ≤ B) :
    (((k : ℝ)+1-k₂)/k)*L - U/k - (((k : ℝ)+1-k₂)/k)*B < (almostPrimeSet A k).card := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hlam : 0 < ((k : ℝ)+1-k₂)/k := div_pos (by linarith) hkR
  have hleft := mul_le_mul_of_nonneg_left hL hlam.le
  have hright := mul_le_mul_of_nonneg_left hB hlam.le
  have hupper := div_lt_div_of_pos_right hU hkR
  have hRichert := richert_counting_rpow (k₁ := k₁) hpos hmax hX hk hk₂ hk₂k
  dsimp [weightedSiftedSum] at hupper
  have hu_eq : (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
      logWeight (X ^ (1/k₂)) p * (siftedSet (divisibleSet A p) (X ^ (1/k₁))).card) / k =
    (1/(k : ℝ))*(∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
      logWeight (X ^ (1/k₂)) p * (siftedSet (divisibleSet A p) (X ^ (1/k₁))).card) := by ring
  rw [hu_eq] at hupper
  linarith

/-- The remaining analytic-window work is reduced to explicit scalar bounds:
cutoff size, lower-sieve domain and positivity, and a reciprocal prime-square sum.
Both sieve applications and the finite Richert counting step are instantiated. -/
theorem richert_count_from_published_sieves
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {F f C₁ C₂ : ℝ → ℝ} {γ : ℝ}
    (hupper : PublishedUpperSieveInput F C₁) (hupperForm : UpperClosedFormInput γ F)
    (hlower : PublishedLowerSieveInput f C₂) (hlowerForm : LowerClosedFormInput γ f)
    (hmertensU : MertensUpperInput γ) (hmertensL : MertensLowerInput γ)
    {Z ε : ℝ} (hpartial : PartialMertensInput Z ε) (hZ : 1000 < Z)
    {A : Finset ℕ} {k : ℕ} (hA : ConsecutivePositive A)
    {H X k₁ k₂ α D CU CL V : ℝ}
    (hcard : (A.card : ℝ) ≤ H) (hmax : ∀ a ∈ A, (a : ℝ) ≤ X)
    (hX : 1 < X) (hk : 0 < k) (hk₂ : 1 < k₂) (hkk : k₂ < k₁)
    (hk₂k : k₂ < (k : ℝ)+1)
    (hTZ : Z ≤ min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁)))
    (hα : α < 1/2-1/k₂) (hcap : k₁*(1/2-α) ≤ 4)
    (hε : 0 < ε) (hεmax : ε ≤ 1/74)
    (hCU : 0 ≤ CU) (hcoeffU : C₁ ε ≤ CU) (hCL : 0 ≤ CL) (hcoeffL : C₂ ε ≤ CL)
    (hD : (X ^ (1/k₁))^2 ≤ D) (hs4 : Real.log D/Real.log (X ^ (1/k₁)) ≤ 4)
    (hbracket : 0 < 2*Real.log (Real.log D/Real.log (X ^ (1/k₁))-1) -
      3*Real.exp (-γ)*ε*CL*Real.exp (2-Real.log D/Real.log (X ^ (1/k₁))))
    (hV : (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)), 1/(p : ℝ)^2) ≤ V) :
    (((k : ℝ)+1-k₂)/k)*((A.card : ℝ)*lowerSieveKernel γ ε CL (X ^ (1/k₁)) D - 2*D) -
      weightedSieveBound H X k₁ k₂ α 2 γ ε CU / k -
      (((k : ℝ)+1-k₂)/k)*(H*V+X ^ (1/k₂)) < (almostPrimeSet A k).card := by
  have hk₂pos : 0 < k₂ := by linarith
  have hzZ := hTZ.trans (min_le_right _ _)
  have hz1000 := hZ.trans_le hzZ
  have hadm := admissible_two_of_partial_mertens hpartial (by linarith) hε.le hzZ
  have hL := lower_sieve_count_from_published hlower hlowerForm hmertensL hA
    (by intro q hq; have he := Finset.mem_singleton.mp hq; subst q; exact Nat.prime_two)
    (by linarith : 285 ≤ X ^ (1/k₁)) hD hs4 hε hεmax hCL hcoeffL hadm hbracket
  rw [exceptionalProduct_two] at hL
  have hU := proposition44_from_partial_mertens hgreaves hprime hupper hupperForm hmertensU
    hpartial hZ hA hcard hX hk₂pos hkk hTZ hα hcap hε hεmax hCU hcoeffU
  have hy : 0 < X ^ (1/k₂) := Real.rpow_pos_of_pos (by linarith) _
  have hB := prime_square_loss_from_sum_bound hA hcard hy hV
  exact richert_lower_from_sieve_bounds (consecutivePositive_pos hA) hmax hX hk hk₂ hk₂k hL.le hU hB.le

end Oppermann
