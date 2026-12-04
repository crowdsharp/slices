import TwinBrunSieve.LocalOrthogonality

/-! Fourier orthogonality for an arbitrary faithful additive character.
This permits restriction of the standard character to individual CRT factors. -/
namespace TwinBrunSieve
open scoped BigOperators
open Finset AddChar

noncomputable def characterCoeff {R : Type*} [CommRing R] [DecidableEq R]
    (χ : AddChar R ℂ) (K : Finset R) (a : R) : ℂ :=
  (K.card : ℂ)⁻¹ * ∑ c ∈ K, χ (a*c)

theorem additive_character_finset_sum {R : Type*} [AddCommMonoid R]
    (χ : AddChar R ℂ) {α : Type*} (s : Finset α) (f : α → R) :
    χ (∑ a ∈ s, f a) = ∏ a ∈ s, χ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, map_add_eq_mul, ih]

theorem faithful_character_sum {R : Type*} [CommRing R] [DecidableEq R] [Fintype R]
    (χ : AddChar R ℂ) (hχ : Function.Injective χ) (t : R) :
    ∑ a : R, χ (a*t) = if t = 0 then (Fintype.card R : ℂ) else 0 := by
  classical
  by_cases ht : t = 0
  · simp [ht]
  · rw [if_neg ht]
    have hne : χ t ≠ 1 := by
      intro h
      exact ht (hχ (by simpa using h : χ t = χ 0))
    have hshift : (∑ a : R, χ ((1+a)*t)) = ∑ a : R, χ (a*t) :=
      Fintype.sum_bijective _ (AddGroup.addLeft_bijective (1 : R)) _ _ (fun _ => rfl)
    simp_rw [add_mul, one_mul, map_add_eq_mul] at hshift
    rw [← Finset.mul_sum] at hshift
    exact eq_zero_of_mul_eq_self_left hne hshift

theorem faithful_nonzero_character_sum {R : Type*} [CommRing R] [DecidableEq R] [Fintype R]
    (χ : AddChar R ℂ) (hχ : Function.Injective χ) (t : R) :
    ∑ a ∈ (Finset.univ.erase (0 : R)), χ (a*t) =
      (if t = 0 then (Fintype.card R : ℂ) else 0)-1 := by
  classical
  have he := Finset.sum_erase_add (Finset.univ : Finset R)
    (fun a => χ (a*t)) (Finset.mem_univ (0 : R))
  simp only [zero_mul, map_zero_eq_one] at he
  rw [faithful_character_sum χ hχ] at he
  exact eq_sub_of_add_eq he

theorem characterCoeff_conj {R : Type*} [CommRing R] [DecidableEq R]
    (χ : AddChar R ℂ) (hconj : ∀ x, starRingEnd ℂ (χ x) = χ (-x))
    (K : Finset R) (a : R) :
    starRingEnd ℂ (characterCoeff χ K a) = characterCoeff χ K (-a) := by
  simp only [characterCoeff, map_mul, map_inv₀, map_natCast, map_sum, hconj, neg_mul]

theorem faithful_fourier_pointwise {R : Type*} [CommRing R] [DecidableEq R] [Fintype R]
    (χ : AddChar R ℂ) (hχ : Function.Injective χ)
    (hconj : ∀ x, starRingEnd ℂ (χ x) = χ (-x))
    (K : Finset R) (hK : K.Nonempty) (n : R) :
    ∑ a ∈ (Finset.univ.erase (0 : R)),
      starRingEnd ℂ (characterCoeff χ K a) * χ (a*n) =
      (if n ∈ K then (Fintype.card R : ℂ)/(K.card : ℂ) else 0)-1 := by
  classical
  have hc : (K.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hK).ne'
  simp_rw [characterCoeff_conj χ hconj]
  simp_rw [characterCoeff, mul_assoc, Finset.sum_mul, ← map_add_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hmul (a c : R) : -a*c+a*n = a*(n-c) := by ring
  simp_rw [hmul, faithful_nonzero_character_sum χ hχ, sub_eq_zero]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum : (∑ c ∈ K, if n = c then (Fintype.card R : ℂ) else 0) =
      if n ∈ K then Fintype.card R else 0 := by simp [eq_comm]
  rw [hsum]
  split_ifs <;> field_simp

/-- Pointwise restricted inversion implies the supported-sequence identity. -/
theorem character_supported_identity {R : Type*} [CommRing R] [DecidableEq R] [Fintype R]
    (χ : AddChar R ℂ) (K A : Finset R) (g : ℂ)
    (hpoint : ∀ n ∈ K, ∑ a ∈ A,
      starRingEnd ℂ (characterCoeff χ K a) * χ (a*n) = g)
    (v : R → ℂ) (hsupp : ∀ n, n ∉ K → v n = 0) :
    ∑ a ∈ A, starRingEnd ℂ (characterCoeff χ K a) *
      (∑ n : R, v n * χ (a*n)) = g * ∑ n : R, v n := by
  classical
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [show ∀ a n : R, starRingEnd ℂ (characterCoeff χ K a) *
      (v n * χ (a*n)) = v n * (starRingEnd ℂ (characterCoeff χ K a) * χ (a*n)) by
        intros; ring]
  simp_rw [← Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n ∈ K
  · rw [hpoint n hn, mul_comm]
  · simp [hsupp n hn]

/-- Averaging the pointwise identity over the allowed set yields exact energy. -/
theorem character_energy {R : Type*} [CommRing R] [DecidableEq R]
    (χ : AddChar R ℂ) (K A : Finset R) (hK : K.Nonempty) (g : ℂ)
    (hpoint : ∀ n ∈ K, ∑ a ∈ A,
      starRingEnd ℂ (characterCoeff χ K a) * χ (a*n) = g) :
    ∑ a ∈ A, starRingEnd ℂ (characterCoeff χ K a) * characterCoeff χ K a = g := by
  classical
  have hc : (K.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hK).ne'
  have hexpand (a : R) :
      starRingEnd ℂ (characterCoeff χ K a) * characterCoeff χ K a =
      (K.card : ℂ)⁻¹ * ∑ n ∈ K,
        starRingEnd ℂ (characterCoeff χ K a) * χ (a*n) := by
    rw [← Finset.mul_sum]
    unfold characterCoeff
    ring
  simp_rw [hexpand]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have he : (∑ n ∈ K, ∑ a ∈ A,
      starRingEnd ℂ (characterCoeff χ K a) * χ (a*n)) = (K.card : ℂ)*g := by
    rw [Finset.sum_congr rfl (fun n hn => hpoint n hn)]
    simp
  rw [he]
  field_simp

end TwinBrunSieve
