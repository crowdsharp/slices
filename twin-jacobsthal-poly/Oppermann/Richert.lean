import Oppermann.Bridge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite Richert counting with prime factors counted with multiplicity. -/
namespace Oppermann
open scoped BigOperators

noncomputable def primeWindow (z y : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (Nat.ceil y)).filter (fun p => p.Prime ∧ z ≤ (p : ℝ))

theorem mem_primeWindow {z y : ℝ} {p : ℕ} :
    p ∈ primeWindow z y ↔ p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < y := by
  classical
  simp only [primeWindow, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  tauto

def Sifted (z : ℝ) (a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬p ∣ a

noncomputable def siftedSet (A : Finset ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact A.filter (Sifted z)

def almostPrimeSet (A : Finset ℕ) (k : ℕ) : Finset ℕ := A.filter (fun a => omega a ≤ k)

def divisibleSet (A : Finset ℕ) (d : ℕ) : Finset ℕ := A.filter (fun a => d ∣ a)

noncomputable def logWeight (y : ℝ) (p : ℕ) : ℝ := 1 - Real.log p / Real.log y

noncomputable def richertWeight (k : ℕ) (k₂ z y : ℝ) (a : ℕ) : ℝ :=
  (k : ℝ) + 1 - k₂ - ∑ p ∈ primeWindow z y, if p ∣ a then logWeight y p else 0

theorem omega_eq_sum_factorization (a : ℕ) :
    omega a = ∑ p ∈ a.primeFactors, a.factorization p := by
  simpa [omega] using (List.sum_toFinset_count_eq_length a.primeFactorsList).symm

theorem multiplicity_log_weight_sum (a : ℕ) (y : ℝ) :
    ∑ p ∈ a.primeFactors, (a.factorization p : ℝ) * logWeight y p =
      (omega a : ℝ) - Real.log a / Real.log y := by
  rw [Real.log_nat_eq_sum_factorization]
  simp only [Finsupp.sum, Nat.support_factorization, logWeight, mul_sub, mul_one,
    mul_div_assoc, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [omega_eq_sum_factorization, Nat.cast_sum]
  simp_rw [← mul_div_assoc]
  rw [Finset.sum_div]

theorem logWeight_nonneg {z y : ℝ} (hy : 1 < y) {p : ℕ}
    (hp : p ∈ primeWindow z y) : 0 ≤ logWeight y p := by
  obtain ⟨hpprime, _, hpy⟩ := mem_primeWindow.1 hp
  have hppos : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
  have hl := Real.log_le_log hppos hpy.le
  have hly := Real.log_pos hy
  unfold logWeight
  have hdiv : Real.log (p : ℝ) / Real.log y ≤ 1 := (div_le_one hly).2 hl
  linarith

theorem factorization_eq_one_of_no_square {a p : ℕ} (ha : a ≠ 0)
    (hp : p ∈ a.primeFactors) (hno : ¬p^2 ∣ a) : a.factorization p = 1 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < a.factorization p := by
    rw [← Nat.primeFactorsList_count_eq]
    exact List.count_pos_iff.2 (Nat.mem_primeFactors_iff_mem_primeFactorsList.1 hp)
  have hlt : a.factorization p < 2 := by
    by_contra h
    exact hno ((hprime.pow_dvd_iff_le_factorization ha).2 (by omega))
  omega

theorem multiplicity_sum_le_medium_sum {a : ℕ} {z y : ℝ}
    (ha : 0 < a) (hy : 1 < y) (hsift : Sifted z a)
    (hclean : ∀ p ∈ primeWindow z y, ¬p^2 ∣ a) :
    ∑ p ∈ a.primeFactors, (a.factorization p : ℝ) * logWeight y p ≤
      ∑ p ∈ primeWindow z y, if p ∣ a then logWeight y p else 0 := by
  classical
  have hsets : a.primeFactors.filter (fun p => p ∈ primeWindow z y) =
      (primeWindow z y).filter (fun p => p ∣ a) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_, hd, _⟩, hp⟩
      exact ⟨hp, hd⟩
    · rintro ⟨hp, hd⟩
      exact ⟨⟨(mem_primeWindow.1 hp).1, hd, ha.ne'⟩, hp⟩
  rw [← Finset.sum_filter, ← hsets, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p hp
  by_cases hpm : p ∈ primeWindow z y
  · simp [hpm, factorization_eq_one_of_no_square ha.ne' hp (hclean p hpm)]
  · simp only [hpm, if_false]
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hpz : z ≤ (p : ℝ) := le_of_not_gt (fun h => hsift p hprime h hd)
    have hpy : y ≤ (p : ℝ) := by
      by_contra h
      exact hpm (mem_primeWindow.2 ⟨hprime, hpz, by linarith⟩)
    have hlog := Real.log_le_log (by linarith : 0 < y) hpy
    have hdiv : 1 ≤ Real.log (p : ℝ) / Real.log y := (one_le_div (Real.log_pos hy)).2 hlog
    have hw : logWeight y p ≤ 0 := by unfold logWeight; linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hw

theorem richertWeight_le_factor_count {a k : ℕ} {k₂ z y : ℝ}
    (ha : 0 < a) (hy : 1 < y) (hsift : Sifted z a)
    (hclean : ∀ p ∈ primeWindow z y, ¬p^2 ∣ a)
    (hsize : Real.log a ≤ k₂ * Real.log y) :
    richertWeight k k₂ z y a ≤ (k : ℝ) + 1 - (omega a : ℝ) := by
  have h := multiplicity_sum_le_medium_sum ha hy hsift hclean
  rw [multiplicity_log_weight_sum] at h
  have hlog : Real.log a / Real.log y ≤ k₂ := (div_le_iff₀ (Real.log_pos hy)).2 hsize
  unfold richertWeight
  linarith

theorem positive_richertWeight_implies_almostPrime {a k : ℕ} {k₂ z y : ℝ}
    (ha : 0 < a) (hy : 1 < y) (hsift : Sifted z a)
    (hclean : ∀ p ∈ primeWindow z y, ¬p^2 ∣ a)
    (hsize : Real.log a ≤ k₂ * Real.log y) (hw : 0 < richertWeight k k₂ z y a) :
    omega a ≤ k := by
  have h := richertWeight_le_factor_count (k := k) ha hy hsift hclean hsize
  have hr : (omega a : ℝ) < (k : ℝ) + 1 := by linarith
  have hn : omega a < k + 1 := by exact_mod_cast hr
  omega

theorem sifted_iff_coprime_product {z : ℝ} {a : ℕ} :
    Sifted z a ↔ Nat.Coprime a (∏ p ∈ primeWindow 0 z, p) := by
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp
    obtain ⟨hprime, _, hpz⟩ := mem_primeWindow.1 hp
    exact (hprime.coprime_iff_not_dvd.2 (h p hprime hpz)).symm
  · intro h p hprime hpz
    have hp : p ∈ primeWindow 0 z := mem_primeWindow.2 ⟨hprime, Nat.cast_nonneg p, hpz⟩
    exact hprime.coprime_iff_not_dvd.1 (h p hp).symm

theorem richertWeight_le_lambda {a k : ℕ} {k₂ z y : ℝ} (hy : 1 < y) :
    richertWeight k k₂ z y a ≤ (k : ℝ) + 1 - k₂ := by
  classical
  have hsum : 0 ≤ ∑ p ∈ primeWindow z y, if p ∣ a then logWeight y p else 0 := by
    apply Finset.sum_nonneg
    intro p hp
    split_ifs
    · exact logWeight_nonneg hy hp
    · exact le_rfl
  unfold richertWeight
  linarith

theorem richert_pointwise_counting {a k : ℕ} {k₂ z y : ℝ}
    (ha : 0 < a) (hy : 1 < y) (hk₂ : 1 < k₂) (hlam : 0 ≤ (k : ℝ) + 1 - k₂)
    (hsift : Sifted z a) (hsize : Real.log a ≤ k₂ * Real.log y) :
    richertWeight k k₂ z y a ≤
      (if omega a ≤ k then (k : ℝ) else 0) +
        ((k : ℝ) + 1 - k₂) * ∑ p ∈ primeWindow z y, if p^2 ∣ a then (1 : ℝ) else 0 := by
  classical
  have hw := richertWeight_le_lambda (a := a) (k := k) (k₂ := k₂) (z := z) hy
  have hsum : 0 ≤ ∑ p ∈ primeWindow z y, if p^2 ∣ a then (1 : ℝ) else 0 := by
    apply Finset.sum_nonneg
    intro p hp
    split_ifs <;> norm_num
  by_cases hk : omega a ≤ k
  · rw [if_pos hk]
    nlinarith
  · rw [if_neg hk, zero_add]
    by_cases hb : ∃ p ∈ primeWindow z y, p^2 ∣ a
    · obtain ⟨p, hp, hpa⟩ := hb
      have hone : (1 : ℝ) ≤ ∑ q ∈ primeWindow z y, if q^2 ∣ a then (1 : ℝ) else 0 := by
        have h := Finset.single_le_sum (f := fun q => if q^2 ∣ a then (1 : ℝ) else 0)
          (fun q hq => by dsimp only; split_ifs <;> norm_num) hp
        simpa [hpa] using h
      nlinarith
    · have hclean : ∀ p ∈ primeWindow z y, ¬p^2 ∣ a := by
        intro p hp hd
        exact hb ⟨p, hp, hd⟩
      have hn : richertWeight k k₂ z y a ≤ 0 := by
        by_contra h
        exact hk (positive_richertWeight_implies_almostPrime ha hy hsift hclean hsize (by linarith))
      nlinarith

theorem sum_predicate_indicator (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (c : ℝ) :
    (∑ a ∈ A, if P a then c else 0) = c * (A.filter P).card := by
  rw [← Finset.sum_filter]
  simp [mul_comm]

theorem sum_divisibility_indicators (A P : Finset ℕ) (d : ℕ → ℕ) (c : ℕ → ℝ) :
    (∑ a ∈ A, ∑ p ∈ P, if d p ∣ a then c p else 0) =
      ∑ p ∈ P, c p * (divisibleSet A (d p)).card := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  exact sum_predicate_indicator A (fun a => d p ∣ a) (c p)

theorem richert_sum_identity (A : Finset ℕ) (k : ℕ) (k₂ z y : ℝ) :
    (∑ a ∈ A, richertWeight k k₂ z y a) =
      ((k : ℝ) + 1 - k₂) * A.card -
        ∑ p ∈ primeWindow z y, logWeight y p * (divisibleSet A p).card := by
  classical
  simp only [richertWeight]
  rw [Finset.sum_sub_distrib]
  have h := sum_divisibility_indicators A (primeWindow z y) (fun p => p) (logWeight y)
  rw [h]
  simp [mul_comm] <;> ring

theorem divisible_sifted_comm (A : Finset ℕ) (z : ℝ) (d : ℕ) :
    divisibleSet (siftedSet A z) d = siftedSet (divisibleSet A d) z := by
  classical
  ext a
  simp only [divisibleSet, siftedSet, Finset.mem_filter]
  tauto

/-- The undivided finite Richert inequality, with square losses counted by a union bound. -/
theorem richert_finite_counting {A : Finset ℕ} {k : ℕ} {k₂ z y : ℝ}
    (hpos : ∀ a ∈ A, 0 < a) (hy : 1 < y) (hk₂ : 1 < k₂)
    (hlam : 0 ≤ (k : ℝ) + 1 - k₂)
    (hsize : ∀ a ∈ A, Real.log a ≤ k₂ * Real.log y) :
    ((k : ℝ) + 1 - k₂) * (siftedSet A z).card -
        (∑ p ∈ primeWindow z y, logWeight y p * (divisibleSet (siftedSet A z) p).card) ≤
      (k : ℝ) * (almostPrimeSet A k).card +
        ((k : ℝ) + 1 - k₂) * ∑ p ∈ primeWindow z y, ((divisibleSet A (p^2)).card : ℝ) := by
  classical
  let S := siftedSet A z
  have hSA : S ⊆ A := Finset.filter_subset _ _
  have hpoint : ∀ a ∈ S, richertWeight k k₂ z y a ≤
      (if omega a ≤ k then (k : ℝ) else 0) +
        ((k : ℝ) + 1 - k₂) * ∑ p ∈ primeWindow z y, if p^2 ∣ a then (1 : ℝ) else 0 := by
    intro a ha
    exact richert_pointwise_counting (hpos a (hSA ha)) hy hk₂ hlam
      (Finset.mem_filter.1 ha).2 (hsize a (hSA ha))
  have hsum := Finset.sum_le_sum hpoint
  have hright : (∑ a ∈ S, ((if omega a ≤ k then (k : ℝ) else 0) +
        ((k : ℝ) + 1 - k₂) * ∑ p ∈ primeWindow z y, if p^2 ∣ a then (1 : ℝ) else 0)) =
      (k : ℝ) * (almostPrimeSet S k).card +
        ((k : ℝ) + 1 - k₂) * ∑ p ∈ primeWindow z y, ((divisibleSet S (p^2)).card : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_predicate_indicator S (fun a => omega a ≤ k) (k : ℝ),
      sum_divisibility_indicators S (primeWindow z y) (fun p => p^2) (fun _ => 1)]
    simp only [one_mul, almostPrimeSet]
  rw [hright, richert_sum_identity] at hsum
  have hcount : ((almostPrimeSet S k).card : ℝ) ≤ (almostPrimeSet A k).card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter (fun a => omega a ≤ k) hSA)
  have hsquares : (∑ p ∈ primeWindow z y, ((divisibleSet S (p^2)).card : ℝ)) ≤
      ∑ p ∈ primeWindow z y, ((divisibleSet A (p^2)).card : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter (fun a => p^2 ∣ a) hSA)
  have hc := mul_le_mul_of_nonneg_left hcount (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have hsq := mul_le_mul_of_nonneg_left hsquares hlam
  dsimp only [S] at hsum hc hsq
  linarith

/-- Equation (18): the finite Richert counting inequality with all sums instantiated. -/
theorem richert_counting {A : Finset ℕ} {k : ℕ} {k₂ z y : ℝ}
    (hpos : ∀ a ∈ A, 0 < a) (hk : 0 < k) (hy : 1 < y) (hk₂ : 1 < k₂)
    (hlam : 0 ≤ (k : ℝ) + 1 - k₂)
    (hsize : ∀ a ∈ A, Real.log a ≤ k₂ * Real.log y) :
    (((k : ℝ) + 1 - k₂) / k) * (siftedSet A z).card -
        (1 / (k : ℝ)) * (∑ p ∈ primeWindow z y,
          logWeight y p * (siftedSet (divisibleSet A p) z).card) -
        (((k : ℝ) + 1 - k₂) / k) *
          (∑ p ∈ primeWindow z y, ((divisibleSet A (p^2)).card : ℝ)) ≤
      (almostPrimeSet A k).card := by
  have h := richert_finite_counting (z := z) hpos hy hk₂ hlam hsize
  simp_rw [divisible_sifted_comm] at h
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  calc
    _ = (((k : ℝ) + 1 - k₂) * (siftedSet A z).card -
        (∑ p ∈ primeWindow z y, logWeight y p * (siftedSet (divisibleSet A p) z).card) -
        ((k : ℝ) + 1 - k₂) * (∑ p ∈ primeWindow z y, ((divisibleSet A (p^2)).card : ℝ))) / k := by ring
    _ ≤ _ := (div_le_iff₀ hkpos).2 (by linarith)

/-- The paper's `y = X^(1/k₂)` parameters supply the size hypothesis automatically. -/
theorem richert_size_bound {A : Finset ℕ} {X k₂ : ℝ}
    (hX : 1 < X) (hk₂ : 0 < k₂) (hpos : ∀ a ∈ A, 0 < a)
    (hmax : ∀ a ∈ A, (a : ℝ) ≤ X) :
    1 < X ^ (1 / k₂) ∧ ∀ a ∈ A, Real.log a ≤ k₂ * Real.log (X ^ (1 / k₂)) := by
  constructor
  · exact Real.one_lt_rpow hX (one_div_pos.2 hk₂)
  · intro a ha
    have ha0 : (0 : ℝ) < a := by exact_mod_cast hpos a ha
    have hl := Real.log_le_log ha0 (hmax a ha)
    rw [Real.log_rpow (by linarith : 0 < X)]
    have he : k₂ * ((1 / k₂) * Real.log X) = Real.log X := by field_simp
    rwa [he]

/-- Lemma 4.1 with the paper's real-power cutoffs and any upper bound `X > 1` on `A`. -/
theorem richert_counting_rpow {A : Finset ℕ} {k : ℕ} {X k₁ k₂ : ℝ}
    (hpos : ∀ a ∈ A, 0 < a) (hmax : ∀ a ∈ A, (a : ℝ) ≤ X)
    (hX : 1 < X) (hk : 0 < k) (hk₂ : 1 < k₂) (hk₂k : k₂ < (k : ℝ) + 1) :
    (((k : ℝ) + 1 - k₂) / k) * (siftedSet A (X ^ (1/k₁))).card -
        (1 / (k : ℝ)) * (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
          logWeight (X ^ (1/k₂)) p * (siftedSet (divisibleSet A p) (X ^ (1/k₁))).card) -
        (((k : ℝ) + 1 - k₂) / k) *
          (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)), ((divisibleSet A (p^2)).card : ℝ)) ≤
      (almostPrimeSet A k).card := by
  obtain ⟨hy, hsize⟩ := richert_size_bound hX (by linarith : 0 < k₂) hpos hmax
  exact richert_counting hpos hk hy hk₂ (by linarith) hsize

end Oppermann
