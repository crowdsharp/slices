import TwinBrunSieve.CharacterOrthogonality
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.BigOperators.Ring.Finset
import TwinBrunSieve.ModSix

/-! Exact primitive-frequency Fourier identities for squarefree CRT products.
No symmetry under negation is imposed on the allowed residue sets. -/
set_option maxHeartbeats 30000

namespace TwinBrunSieve
open scoped BigOperators
open Finset AddChar

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {q : ℕ} [NeZero q] {p : ι → ℕ}

/-- Restriction of the standard character to a CRT coordinate. -/
noncomputable def crtCoordinateChar (e : ZMod q ≃+* ∀ i, ZMod (p i)) (i : ι) :
    AddChar (ZMod (p i)) ℂ where
  toFun x := residueChar (e.symm (Pi.single i x))
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [Pi.single_add, map_add, map_add_eq_mul]

omit [Fintype ι] in
theorem crtCoordinateChar_injective (e : ZMod q ≃+* ∀ i, ZMod (p i)) (i : ι) :
    Function.Injective (crtCoordinateChar e i) := by
  intro x y h
  have he := e.symm.injective (residueChar_injective h)
  have hi := congrFun he i
  simpa using hi

omit [Fintype ι] in
theorem crtCoordinateChar_conj (e : ZMod q ≃+* ∀ i, ZMod (p i)) (i : ι)
    (x : ZMod (p i)) :
    starRingEnd ℂ (crtCoordinateChar e i x) = crtCoordinateChar e i (-x) := by
  change starRingEnd ℂ (residueChar (e.symm (Pi.single i x))) = _
  rw [stdAddChar_conj]
  simp [crtCoordinateChar, Pi.single_neg]

theorem crt_character_product (e : ZMod q ≃+* ∀ i, ZMod (p i)) (z : ZMod q) :
    residueChar z = ∏ i, crtCoordinateChar e i (e z i) := by
  have h : (∑ i, e.symm (Pi.single i (e z i))) = z := by
    rw [← map_sum, Finset.univ_sum_single, e.symm_apply_apply]
  conv_lhs => rw [← h]
  rw [additive_character_finset_sum]
  rfl

theorem crt_character_mul (e : ZMod q ≃+* ∀ i, ZMod (p i)) (a n : ZMod q) :
    residueChar (a*n) = ∏ i, crtCoordinateChar e i (e a i * e n i) := by
  rw [crt_character_product e, map_mul]
  rfl

/-- All independent local choices, transported to the product modulus. -/
noncomputable def crtFourierSet (e : ZMod q ≃+* ∀ i, ZMod (p i))
    (K : ∀ i, Finset (ZMod (p i))) : Finset (ZMod q) :=
  (Fintype.piFinset K).map e.symm.toEquiv.toEmbedding

omit [NeZero q] in
theorem mem_crtFourierSet (e : ZMod q ≃+* ∀ i, ZMod (p i))
    (K : ∀ i, Finset (ZMod (p i))) (n : ZMod q) :
    n ∈ crtFourierSet e K ↔ ∀ i, e n i ∈ K i := by
  classical
  simp [crtFourierSet, Finset.mem_map, Fintype.mem_piFinset, e.symm_apply_eq]

omit [NeZero q] in
theorem crtFourierSet_card (e : ZMod q ≃+* ∀ i, ZMod (p i))
    (K : ∀ i, Finset (ZMod (p i))) :
    (crtFourierSet e K).card = ∏ i, (K i).card := by
  simp [crtFourierSet, Fintype.card_piFinset]

omit [NeZero q] in
theorem crtFourierSet_nonempty (e : ZMod q ≃+* ∀ i, ZMod (p i))
    (K : ∀ i, Finset (ZMod (p i))) (hK : ∀ i, (K i).Nonempty) :
    (crtFourierSet e K).Nonempty := by
  rw [← Finset.card_pos, crtFourierSet_card]
  exact Finset.prod_pos (fun i _ => Finset.card_pos.mpr (hK i))

/-- Normalized Fourier coefficients multiply in CRT coordinates. -/
theorem crt_localCoeff_product (e : ZMod q ≃+* ∀ i, ZMod (p i))
    (K : ∀ i, Finset (ZMod (p i))) (a : ZMod q) :
    localCoeff (crtFourierSet e K) a =
      ∏ i, characterCoeff (crtCoordinateChar e i) (K i) (e a i) := by
  classical
  unfold localCoeff
  rw [crtFourierSet_card]
  change (↑(∏ i, (K i).card) : ℂ)⁻¹ *
    (∑ c ∈ (Fintype.piFinset K).map e.symm.toEquiv.toEmbedding,
      residueChar (a*c)) = _
  rw [Finset.sum_map]
  change (↑(∏ i, (K i).card) : ℂ)⁻¹ *
    (∑ c ∈ Fintype.piFinset K, residueChar (a*e.symm c)) = _
  simp_rw [crt_character_mul e, e.apply_symm_apply]
  simp only [characterCoeff, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    Nat.cast_prod, Finset.prod_univ_sum]

/-- For prime coordinates, units are exactly the tuples of nonzero frequencies. -/
theorem crt_primitive_frequencies [∀ i, Fact (p i).Prime]
    (e : ZMod q ≃+* ∀ i, ZMod (p i)) :
    (Finset.univ.filter fun a : ZMod q => IsUnit a) =
      crtFourierSet e (fun i => Finset.univ.erase (0 : ZMod (p i))) := by
  classical
  ext a
  rw [mem_crtFourierSet]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
    and_true]
  rw [← MulEquiv.isUnit_map e, Pi.isUnit_iff]
  simp only [isUnit_iff_ne_zero]

/-- The full squarefree pointwise identity, including points outside K. -/
theorem crt_primitive_pointwise [∀ i, Fact (p i).Prime]
    (e : ZMod q ≃+* ∀ i, ZMod (p i))
    (K : ∀ i, Finset (ZMod (p i))) (hK : ∀ i, (K i).Nonempty) (n : ZMod q) :
    ∑ a ∈ (Finset.univ.filter fun a : ZMod q => IsUnit a),
      starRingEnd ℂ (localCoeff (crtFourierSet e K) a) * residueChar (a*n) =
      ∏ i, ((if e n i ∈ K i then (p i : ℂ)/((K i).card : ℂ) else 0)-1) := by
  classical
  rw [crt_primitive_frequencies e]
  simp only [crtFourierSet, Finset.sum_map, Equiv.toEmbedding_apply, RingEquiv.coe_toEquiv]
  change (∑ a ∈ Fintype.piFinset (fun i => Finset.univ.erase (0 : ZMod (p i))),
      starRingEnd ℂ (localCoeff (crtFourierSet e K) (e.symm a)) *
        residueChar (e.symm a*n)) = _
  simp_rw [crt_localCoeff_product, crt_character_mul e, e.apply_symm_apply,
    map_prod, ← Finset.prod_mul_distrib]
  rw [← Finset.prod_univ_sum (fun i => Finset.univ.erase (0 : ZMod (p i)))
    (fun i a => starRingEnd ℂ (characterCoeff (crtCoordinateChar e i) (K i) a) *
      crtCoordinateChar e i (a * e n i))]
  apply Finset.prod_congr rfl
  intro i _
  simpa using faithful_fourier_pointwise (crtCoordinateChar e i)
    (crtCoordinateChar_injective e i) (crtCoordinateChar_conj e i) (K i) (hK i) (e n i)

end TwinBrunSieve

/-! Squarefree instances using Mathlib's proved CRT equivalence. The index set
may be empty, so modulus 1 is retained. -/
namespace TwinBrunSieve
open scoped BigOperators
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {q : ℕ} [NeZero q] {p : ι → ℕ} [∀ i, Fact (p i).Prime]

/-- Primitive pointwise inversion on every allowed residue. -/
theorem crt_primitive_on_allowed (e : ZMod q ≃+* ∀ i, ZMod (p i))
    (K : ∀ i, Finset (ZMod (p i))) (hK : ∀ i, (K i).Nonempty)
    {n : ZMod q} (hn : n ∈ crtFourierSet e K) :
    ∑ a ∈ (Finset.univ.filter fun a : ZMod q => IsUnit a),
      starRingEnd ℂ (localCoeff (crtFourierSet e K) a) * residueChar (a*n) =
      ∏ i, ((p i : ℂ)/((K i).card : ℂ)-1) := by
  rw [crt_primitive_pointwise e K hK]
  exact Finset.prod_congr rfl (fun i _ => by simp [(mem_crtFourierSet e K n).mp hn i])

/-- The supported identity holds for arbitrary finite sequences, not just a
single complete residue period. Indices may repeat modulo q. -/
theorem crt_primitive_supported_sum (e : ZMod q ≃+* ∀ i, ZMod (p i))
    (K : ∀ i, Finset (ZMod (p i))) (hK : ∀ i, (K i).Nonempty)
    {α : Type*} (s : Finset α) (n : α → ZMod q) (v : α → ℂ)
    (hsupp : ∀ t ∈ s, v t ≠ 0 → n t ∈ crtFourierSet e K) :
    ∑ a ∈ (Finset.univ.filter fun a : ZMod q => IsUnit a),
      starRingEnd ℂ (localCoeff (crtFourierSet e K) a) *
        (∑ t ∈ s, v t * residueChar (a*n t)) =
      (∏ i, ((p i : ℂ)/((K i).card : ℂ)-1)) * ∑ t ∈ s, v t := by
  classical
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [show ∀ a t, starRingEnd ℂ (localCoeff (crtFourierSet e K) a) *
      (v t * residueChar (a*n t)) =
      v t * (starRingEnd ℂ (localCoeff (crtFourierSet e K) a) * residueChar (a*n t)) by
        intros; ring]
  simp_rw [← Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hv : v t = 0
  · simp [hv]
  · rw [crt_primitive_on_allowed e K hK (hsupp t ht hv), mul_comm]

/-- Exact complex energy; this is an identity, with no energy bound assumed. -/
theorem crt_primitive_energy (e : ZMod q ≃+* ∀ i, ZMod (p i))
    (K : ∀ i, Finset (ZMod (p i))) (hK : ∀ i, (K i).Nonempty) :
    ∑ a ∈ (Finset.univ.filter fun a : ZMod q => IsUnit a),
      starRingEnd ℂ (localCoeff (crtFourierSet e K) a) *
        localCoeff (crtFourierSet e K) a =
      ∏ i, ((p i : ℂ)/((K i).card : ℂ)-1) := by
  exact character_energy residueChar (crtFourierSet e K) _
    (crtFourierSet_nonempty e K hK) _
    (fun _ hn => crt_primitive_on_allowed e K hK hn)

/-- Real squared-norm form of the squarefree energy identity. -/
theorem crt_primitive_normSq_sum (e : ZMod q ≃+* ∀ i, ZMod (p i))
    (K : ∀ i, Finset (ZMod (p i))) (hK : ∀ i, (K i).Nonempty) :
    ∑ a ∈ (Finset.univ.filter fun a : ZMod q => IsUnit a),
      Complex.normSq (localCoeff (crtFourierSet e K) a) =
      ∏ i, ((p i : ℝ)/((K i).card : ℝ)-1) := by
  have h := crt_primitive_energy e K hK
  simp_rw [← Complex.normSq_eq_conj_mul_self] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

omit [NeZero q] [DecidableEq ι] in
/-- The density excess is nonnegative for every nonempty local set. -/
theorem squarefree_density_nonneg (K : ∀ i, Finset (ZMod (p i)))
    (hK : ∀ i, (K i).Nonempty) :
    0 ≤ ∏ i, ((p i : ℝ)/((K i).card : ℝ)-1) := by
  apply Finset.prod_nonneg
  intro i _
  have hc : 0 < ((K i).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (hK i)
  have hp : ((K i).card : ℝ) ≤ (p i : ℝ) := by
    exact_mod_cast (show (K i).card ≤ p i by simpa using Finset.card_le_univ (K i))
  have := (le_div_iff₀ hc).mpr (by simpa using hp : 1*((K i).card : ℝ) ≤ (p i : ℝ))
  linarith

omit [NeZero q] [DecidableEq ι] in
/-- A fully allowed prime contributes a zero density-excess factor. -/
theorem squarefree_density_zero_of_full (K : ∀ i, Finset (ZMod (p i)))
    (j : ι) (hj : K j = Finset.univ) :
    (∏ i, ((p i : ℝ)/((K i).card : ℝ)-1)) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [hj]
  simp [NeZero.ne (p j)]

local instance primeProductNeZero : NeZero (∏ i, p i) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (p i))⟩

/-- Concrete CRT allowed set for a product of pairwise coprime primes. -/
noncomputable def squarefreeFourierSet (p : ι → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (p i) (p j)))
    (K : ∀ i, Finset (ZMod (p i))) : Finset (ZMod (∏ i, p i)) :=
  crtFourierSet (ZMod.prodEquivPi p hcop) K

omit [NeZero q] in
/-- Lemma 2.1 energy for every product of distinct primes, via the actual CRT. -/
theorem squarefree_primitive_energy
    (hcop : Pairwise (fun i j => Nat.Coprime (p i) (p j)))
    (K : ∀ i, Finset (ZMod (p i))) (hK : ∀ i, (K i).Nonempty) :
    ∑ a ∈ (Finset.univ.filter fun a : ZMod (∏ i, p i) => IsUnit a),
      Complex.normSq (localCoeff (squarefreeFourierSet p hcop K) a) =
      ∏ i, ((p i : ℝ)/((K i).card : ℝ)-1) :=
  crt_primitive_normSq_sum (ZMod.prodEquivPi p hcop) K hK

omit [NeZero q] in
/-- Correctly conjugated Lemma 2.1 for any finite integer-supported sequence. -/
theorem squarefree_primitive_integer_sum
    (hcop : Pairwise (fun i j => Nat.Coprime (p i) (p j)))
    (K : ∀ i, Finset (ZMod (p i))) (hK : ∀ i, (K i).Nonempty)
    (s : Finset ℤ) (v : ℤ → ℂ)
    (hsupp : ∀ n ∈ s, v n ≠ 0 → (n : ZMod (∏ i, p i)) ∈ squarefreeFourierSet p hcop K) :
    ∑ a ∈ (Finset.univ.filter fun a : ZMod (∏ i, p i) => IsUnit a),
      starRingEnd ℂ (localCoeff (squarefreeFourierSet p hcop K) a) *
        (∑ n ∈ s, v n * residueChar (a*(n : ZMod (∏ i, p i)))) =
      (∏ i, ((p i : ℂ)/((K i).card : ℂ)-1)) * ∑ n ∈ s, v n :=
  crt_primitive_supported_sum (ZMod.prodEquivPi p hcop) K hK s (fun n => n) v hsupp

end TwinBrunSieve

/-! Actual residue sets for 6t-1 and 6t+1, and their local Fourier factors. -/
namespace TwinBrunSieve
open scoped BigOperators
open Finset

noncomputable def modSixFourierAllowed (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  (Finset.univ.erase ((6 : ZMod p)⁻¹)).erase (-((6 : ZMod p)⁻¹))

theorem modSix_six_ne_zero {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (6 : ZMod p) ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  exact (ZMod.isUnit_iff_coprime 6 p).mpr (prime_coprime_six (Fact.out) hp)

theorem modSix_two_ne_zero {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp h
  have := Nat.le_of_dvd (by norm_num : 0 < (2 : ℕ)) hd
  omega

theorem modSix_inverse_distinct {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    -((6 : ZMod p)⁻¹) ≠ (6 : ZMod p)⁻¹ := by
  have h6 := inv_ne_zero (modSix_six_ne_zero hp)
  have h2 := modSix_two_ne_zero hp
  intro he
  have hm : (2 : ZMod p)*(6 : ZMod p)⁻¹ = 0 := by
    calc
      2*(6 : ZMod p)⁻¹ = (6 : ZMod p)⁻¹+(6 : ZMod p)⁻¹ := by ring
      _ = -(6 : ZMod p)⁻¹+(6 : ZMod p)⁻¹ := congrArg (fun x => x+(6 : ZMod p)⁻¹) he.symm
      _ = 0 := neg_add_cancel _
  exact (mul_ne_zero h2 h6) hm

theorem modSixFourierAllowed_card {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (modSixFourierAllowed p).card = p-2 := by
  have hmem : -((6 : ZMod p)⁻¹) ∈ Finset.univ.erase ((6 : ZMod p)⁻¹) := by
    simp [modSix_inverse_distinct hp]
  rw [modSixFourierAllowed, Finset.card_erase_of_mem hmem,
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [Nat.sub_sub]

theorem modSixFourierAllowed_nonempty {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (modSixFourierAllowed p).Nonempty := by
  rw [← Finset.card_pos, modSixFourierAllowed_card hp]
  omega

/-- Literal modular avoidance of both twin linear forms. -/
theorem mem_modSixFourierAllowed {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (t : ZMod p) :
    t ∈ modSixFourierAllowed p ↔ 6*t-1 ≠ 0 ∧ 6*t+1 ≠ 0 := by
  have h6 := modSix_six_ne_zero hp
  have hpos : 6*t-1 = 0 ↔ t = (6 : ZMod p)⁻¹ := by
    constructor
    · intro h
      apply mul_left_cancel₀ h6
      rw [mul_inv_cancel₀ h6]
      exact sub_eq_zero.mp h
    · rintro rfl
      rw [mul_inv_cancel₀ h6, sub_self]
  have hneg : 6*t+1 = 0 ↔ t = -((6 : ZMod p)⁻¹) := by
    constructor
    · intro h
      apply (mul_left_cancel₀ h6)
      rw [mul_neg, mul_inv_cancel₀ h6]
      calc
        6*t = (6*t+1)-1 := by ring
        _ = -1 := by rw [h]; ring
    · intro h
      rw [h, mul_neg, mul_inv_cancel₀ h6]
      ring
  simp only [modSixFourierAllowed, Finset.mem_erase, Finset.mem_univ, and_true]
  simp only [ne_eq, hpos, hneg]
  tauto

/-- The exact dimension-two local factor in the manuscript. -/
theorem modSixFourier_factor {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (p : ℝ)/((modSixFourierAllowed p).card : ℝ)-1 = 2/((p : ℝ)-2) := by
  rw [modSixFourierAllowed_card hp, Nat.cast_sub (by omega : 2 ≤ p)]
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : (p : ℝ)-2 ≠ 0 := by linarith
  push_cast
  field_simp [hd]

/-- The sieve set defined directly by the two linear forms. -/
noncomputable def modSixSieveAllowed (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter fun t => 6*t-1 ≠ 0 ∧ 6*t+1 ≠ 0

theorem modSixSieveAllowed_eq {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    modSixSieveAllowed p = modSixFourierAllowed p := by
  ext t
  simp [modSixSieveAllowed, mem_modSixFourierAllowed hp]

theorem modSixSieveAllowed_two : modSixSieveAllowed 2 = Finset.univ := by
  ext t
  simp only [modSixSieveAllowed, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  change (¬ (6 : ZMod 2)*t-1 = 0) ∧ (¬ (6 : ZMod 2)*t+1 = 0)
  rw [show (6 : ZMod 2) = 0 by decide]
  norm_num

theorem modSixSieveAllowed_three : modSixSieveAllowed 3 = Finset.univ := by
  ext t
  simp only [modSixSieveAllowed, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  change (¬ (6 : ZMod 3)*t-1 = 0) ∧ (¬ (6 : ZMod 3)*t+1 = 0)
  rw [show (6 : ZMod 3) = 0 by decide]
  norm_num

/-- The exact primitive Fourier energy of the actual pre-wheeled twin set. -/
theorem modSix_crt_primitive_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] {p : ι → ℕ} [∀ i, Fact (p i).Prime]
    (e : ZMod q ≃+* ∀ i, ZMod (p i)) (hp : ∀ i, 5 ≤ p i) :
    ∑ a ∈ (Finset.univ.filter fun a : ZMod q => IsUnit a),
      Complex.normSq (localCoeff (crtFourierSet e (fun i => modSixSieveAllowed (p i))) a) =
      ∏ i, 2/((p i : ℝ)-2) := by
  have hK : ∀ i, (modSixSieveAllowed (p i)).Nonempty := by
    intro i
    rw [modSixSieveAllowed_eq (hp i)]
    exact modSixFourierAllowed_nonempty (hp i)
  rw [crt_primitive_normSq_sum e _ hK]
  apply Finset.prod_congr rfl
  intro i _
  rw [modSixSieveAllowed_eq (hp i), modSixFourier_factor (hp i)]

end TwinBrunSieve

/-! Boundary and nonsymmetric-set instances of the composite Fourier theorem. -/
namespace TwinBrunSieve
open scoped BigOperators

/-- Fully allowed sets force a zero factor even inside a larger product. -/
theorem crt_energy_zero_of_full {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] {p : ι → ℕ} [∀ i, Fact (p i).Prime]
    (e : ZMod q ≃+* ∀ i, ZMod (p i))
    (K : ∀ i, Finset (ZMod (p i))) (hK : ∀ i, (K i).Nonempty)
    (j : ι) (hj : K j = Finset.univ) :
    ∑ a ∈ (Finset.univ.filter fun a : ZMod q => IsUnit a),
      Complex.normSq (localCoeff (crtFourierSet e K) a) = 0 := by
  rw [crt_primitive_normSq_sum e K hK, squarefree_density_zero_of_full K j hj]

/-- The empty local product is the modulus-one contribution, of energy one. -/
theorem modulus_one_primitive_energy :
    ∑ a ∈ (Finset.univ.filter fun a : ZMod 1 => IsUnit a),
      Complex.normSq (localCoeff (Finset.univ : Finset (ZMod 1)) a) = 1 := by
  have he : (Finset.univ : Finset (ZMod 1)) = {0} := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim a 0
  have hu : IsUnit (0 : ZMod 1) := ⟨1, Subsingleton.elim _ _⟩
  have hA : (Finset.univ.filter fun a : ZMod 1 => IsUnit a) = {0} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      exact Subsingleton.elim a 0
    · intro h
      rw [h]
      exact hu
  rw [hA, Finset.sum_singleton]
  simp only [localCoeff, he, Finset.card_singleton, Nat.cast_one, inv_one, one_mul,
    Finset.sum_singleton, zero_mul, AddChar.map_zero_eq_one, Complex.normSq_one]

/-- Nonsymmetric singleton sets modulo 3 and 5 have primitive energy 8.
This tests a genuine composite modulus with no negation-invariance premise. -/
theorem crt_three_five_singleton_energy
    (e : ZMod 15 ≃+* ∀ i : Fin 2, ZMod (if i = 0 then 3 else 5)) :
    ∑ a ∈ (Finset.univ.filter fun a : ZMod 15 => IsUnit a),
      Complex.normSq (localCoeff (crtFourierSet e (fun _ => {1})) a) = 8 := by
  let p : Fin 2 → ℕ := fun i => if i = 0 then 3 else 5
  letI : ∀ i, Fact (p i).Prime := fun i => ⟨by
    dsimp [p]
    split_ifs <;> decide⟩
  have h := crt_primitive_normSq_sum (p := p) e (fun _ => {1}) (by intro i; simp)
  norm_num [p, Fin.prod_univ_two] at h
  exact h

end TwinBrunSieve
