import GaussRealClassOneDag.Specs
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

open scoped Classical

namespace GaussRealClassOneDag.Primes13And17NormEuclideanClassOneShard

private theorem nearest_half (x : ℚ) : ∃ m : ℤ, -(1 / 2 : ℚ) ≤ x - (m : ℚ) ∧
    x - (m : ℚ) ≤ 1 / 2 := by
  refine ⟨⌊x + 1 / 2⌋, ?_, ?_⟩
  · linarith only [Int.floor_le (x + 1 / 2)]
  · linarith only [Int.lt_floor_add_one (x + 1 / 2)]

private theorem small_square {x : ℚ} (hl : -(1 / 2 : ℚ) ≤ x) (hu : x ≤ 1 / 2) :
    x ^ 2 ≤ 1 / 4 := by
  have h := mul_nonneg (sub_nonneg.mpr hu) ((by linarith only [hl] : 0 ≤ x + 1 / 2))
  nlinarith only [h]

private theorem outer_square {x : ℚ} (hl : (1 / 2 : ℚ) ≤ x) (hu : x ≤ 1) :
    (1 / 4 : ℚ) ≤ x ^ 2 ∧ x ^ 2 ≤ 1 := by
  constructor
  · have h := mul_nonneg (sub_nonneg.mpr hl) (by linarith only [hl] : 0 ≤ x + 1 / 2)
    nlinarith only [h]
  · have h := mul_nonneg (sub_nonneg.mpr hu) (by linarith only [hl] : 0 ≤ 1 + x)
    nlinarith only [h]

theorem quadratic_norm_rounding (D a b : ℚ) (hD₀ : 0 ≤ D) (hD₁ : D ≤ 17) :
    ∃ m n : ℤ, |(a - (m : ℚ))^2 + (a - (m : ℚ)) * (b - (n : ℚ)) +
      ((1 - D) / 4) * (b - (n : ℚ))^2| < 1 := by
  obtain ⟨n, hbl, hbu⟩ := nearest_half b
  let β := b - (n : ℚ)
  obtain ⟨m, hgl, hgu⟩ := nearest_half (a + β / 2)
  let γ := a + β / 2 - (m : ℚ)
  let w := D * β ^ 2 / 4
  have hbs : β ^ 2 ≤ 1 / 4 := small_square hbl hbu
  have hgs : γ ^ 2 ≤ 1 / 4 := small_square hgl hgu
  have hw₀ : 0 ≤ w := div_nonneg (mul_nonneg hD₀ (sq_nonneg _)) (by norm_num)
  have hw₁ : w ≤ 17 / 16 := by
    have hn : D * β ^ 2 ≤ 17 * (1 / 4 : ℚ) :=
      mul_le_mul hD₁ hbs (sq_nonneg _) (by norm_num)
    dsimp [w]
    linarith only [hn]
  have hnorm (k : ℤ) :
      (a - (k : ℚ))^2 + (a - (k : ℚ)) * (b - (n : ℚ)) +
        ((1 - D) / 4) * (b - (n : ℚ))^2 =
        (a + β / 2 - (k : ℚ))^2 - w := by
    dsimp [β, w]
    ring
  by_cases hw : w < 1
  · refine ⟨m, n, ?_⟩
    rw [hnorm, abs_lt]
    change -1 < γ ^ 2 - w ∧ γ ^ 2 - w < 1
    constructor
    · linarith only [sq_nonneg γ, hw]
    · linarith only [hgs, hw₀]
  · have hwlo : 1 ≤ w := le_of_not_gt hw
    by_cases hγ : γ < 0
    · refine ⟨m - 1, n, ?_⟩
      have he : a + β / 2 - ((m - 1 : ℤ) : ℚ) = γ + 1 := by
        simp only [γ, Int.cast_sub, Int.cast_one]
        ring
      have ⟨hl, hu⟩ := outer_square (x := γ + 1)
        (by change -(1 / 2 : ℚ) ≤ γ at hgl; linarith only [hgl]) (by linarith only [hγ])
      rw [hnorm, he, abs_lt]
      constructor
      · linarith only [hl, hw₁]
      · linarith only [hu, hwlo]
    · refine ⟨m + 1, n, ?_⟩
      have he : a + β / 2 - ((m + 1 : ℤ) : ℚ) = γ - 1 := by
        simp only [γ, Int.cast_add, Int.cast_one]
        ring
      have ⟨hl, hu⟩ := outer_square (x := 1 - γ)
        (by change γ ≤ (1 / 2 : ℚ) at hgu; linarith only [hgu]) (by linarith only [le_of_not_gt hγ])
      rw [hnorm, he, abs_lt]
      constructor
      · nlinarith only [hl, hw₁]
      · nlinarith only [hu, hwlo]

private theorem int_quad_principal (a : ℤ) (D : ℚ) (hD₀ : 0 ≤ D) (hD₁ : D ≤ 17)
    (hD : D = 4 * (a : ℚ) + 1) [Fact (∀ r : ℚ, r ^ 2 ≠ (a : ℚ) + 1 * r)] :
    IsPrincipalIdealRing (QuadraticAlgebra ℤ a 1) := by
  classical
  let O := QuadraticAlgebra ℤ a 1
  let K := QuadraticAlgebra ℚ (a : ℚ) ((1 : ℤ) : ℚ)
  let e : O →+* K := algebraMap O K
  have hinj : Function.Injective e := QuadraticAlgebra.baseChange_injective ℚ a (1 : ℤ)
  have hn (x : O) : QuadraticAlgebra.norm (e x) = ((QuadraticAlgebra.norm x : ℤ) : ℚ) :=
    QuadraticAlgebra.Int.norm_algebraMap_eq x
  have close (x : K) : ∃ q : O, |QuadraticAlgebra.norm (x - e q)| < 1 := by
    obtain ⟨m, n, h⟩ := quadratic_norm_rounding D x.re x.im hD₀ hD₁
    refine ⟨⟨m, n⟩, ?_⟩
    have hcoeff : (1 - D) / 4 = -(a : ℚ) := by linarith only [hD]
    rw [hcoeff] at h
    have heq : QuadraticAlgebra.norm (x - e ⟨m, n⟩) =
        (x.re - (m : ℚ))^2 + (x.re - (m : ℚ)) * (x.im - (n : ℚ)) +
          (-(a : ℚ)) * (x.im - (n : ℚ))^2 := by
      rw [QuadraticAlgebra.norm_def]
      have hre : (x - e ⟨m, n⟩).re = x.re - (m : ℚ) := rfl
      have him : (x - e ⟨m, n⟩).im = x.im - (n : ℚ) := rfl
      rw [hre, him]
      norm_num; ring
    rwa [heq]
  refine ⟨fun I : Ideal O => ?_⟩
  by_cases hI : I = ⊥
  · subst I
    exact ⟨⟨0, by simp⟩⟩
  · obtain ⟨u, hu, hune⟩ := I.ne_bot_iff.mp hI
    let Q (k : ℕ) : Prop := ∃ b ∈ I, b ≠ 0 ∧ (QuadraticAlgebra.norm b).natAbs = k
    have hQ : ∃ k, Q k := ⟨_, u, hu, hune, rfl⟩
    obtain ⟨g, hg, hgne, hgmin⟩ := Nat.find_spec hQ
    refine ⟨⟨g, le_antisymm ?_ ((I.span_singleton_le_iff_mem).mpr hg)⟩⟩
    intro b hb
    have heg : e g ≠ 0 := fun h => hgne (hinj (h.trans (map_zero e).symm))
    obtain ⟨q, hq⟩ := close (e b / e g)
    let r := b - g * q
    have hr : r ∈ I := I.sub_mem hb (I.mul_mem_right q hg)
    have hdecomp : e r = e g * (e b / e g - e q) := by
      simp only [r, map_sub, map_mul, mul_sub, mul_comm (e g) (e b / e g), div_mul_cancel₀ _ heg]
    have hng : QuadraticAlgebra.norm (e g) ≠ 0 :=
      mt QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp heg
    have hlt : |QuadraticAlgebra.norm (e r)| < |QuadraticAlgebra.norm (e g)| := by
      rw [hdecomp, map_mul, abs_mul]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hq (abs_pos.mpr hng)
    rw [hn r, hn g] at hlt
    have hcast (z : ℤ) : (z.natAbs : ℚ) = |(z : ℚ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [← hcast, ← hcast] at hlt
    have hlt' : (QuadraticAlgebra.norm r).natAbs < (QuadraticAlgebra.norm g).natAbs := by
      exact_mod_cast hlt
    have hrzero : r = 0 := by
      by_contra hne
      have hmin := Nat.find_min' hQ (show Q (QuadraticAlgebra.norm r).natAbs from ⟨r, hr, hne, rfl⟩)
      omega
    exact Ideal.mem_span_singleton.mpr ⟨q, (sub_eq_zero.mp hrzero)⟩

private theorem class_one_small_quad (p : ℕ) (a : ℤ) (hp : Nat.Prime p)
    (hmod : p % 4 = 1) (hp17 : p ≤ 17) (hd : 4 * a + 1 = (p : ℤ)) :
    IsPrincipalIdealRing (integralClosure ℤ (QuadraticAlgebra ℚ (p : ℚ) 0)) := by
  classical
  have hdQ : 4 * (a : ℚ) + 1 = (p : ℚ) := by exact_mod_cast hd
  have hnsq : ¬IsSquare (p : ℚ) :=
    fun h => (Nat.prime_iff.mp hp).not_isSquare (Rat.isSquare_natCast_iff.mp h)
  let : Fact (∀ r : ℚ, r ^ 2 ≠ (a : ℚ) + 1 * r) := ⟨fun r hr =>
    hnsq ⟨2 * r - 1, by
      have h := (show (2 * r - 1) ^ 2 = (p : ℚ) by nlinarith only [hr, hdQ])
      simpa only [pow_two] using h.symm⟩⟩
  have hp0Q : (0 : ℚ) ≤ (p : ℚ) := by positivity
  have hp17Q : (p : ℚ) ≤ 17 := by exact_mod_cast hp17
  let : IsPrincipalIdealRing (QuadraticAlgebra ℤ a 1) :=
    int_quad_principal a p hp0Q hp17Q hdQ.symm
  have hf : Int.IsFundamentalDiscr (QuadraticAlgebra.discr a 1) := by
    have hde : QuadraticAlgebra.discr a 1 = (p : ℤ) := by
      simpa [QuadraticAlgebra.discr, add_comm] using hd
    rw [hde, Int.isFundamentalDiscr_iff_squarefree]
    exact Or.inl ⟨by exact_mod_cast hmod, Int.squarefree_natCast.mpr hp.squarefree⟩
  let K := QuadraticAlgebra ℚ (a : ℚ) 1
  let L := QuadraticAlgebra ℚ (p : ℚ) 0
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  have hdiscr : QuadraticAlgebra.discr (a : ℚ) 1 = (p : ℚ) := by
    simpa [QuadraticAlgebra.discr, add_comm] using hdQ
  let eQ : K ≃ₐ[ℚ] L := by
    let Q (d : ℚ) := QuadraticAlgebra ℚ (a : ℚ) 1 ≃ₐ[ℚ] QuadraticAlgebra ℚ d 0
    exact Eq.mp (congrArg Q hdiscr) (QuadraticAlgebra.algEquivDiscrZero (a : ℚ) 1)
  let eZ : K ≃ₐ[ℤ] L := eQ.restrictScalars ℤ
  let eCl : integralClosure ℤ K ≃+* integralClosure ℤ L := {
    toFun x := ⟨eZ x.val, x.property.map eZ.toAlgHom⟩
    invFun x := ⟨eZ.symm x.val, x.property.map eZ.symm.toAlgHom⟩
    left_inv x := Subtype.ext (eZ.symm_apply_apply x.val)
    right_inv x := Subtype.ext (eZ.apply_symm_apply x.val)
    map_mul' x y := Subtype.ext (map_mul eZ x.val y.val)
    map_add' x y := Subtype.ext (map_add eZ x.val y.val) }
  let e0 : QuadraticAlgebra ℤ a 1 ≃+* integralClosure ℤ K :=
    (QuadraticAlgebra.Int.algEquivIntegralClosure hf).toRingEquiv
  exact IsPrincipalIdealRing.of_surjective (e0.trans eCl).toRingHom (e0.trans eCl).surjective

theorem p13_17_norm_euclid_pid_ok : GaussRealClassOneDag.Specs.Primes13And17NormEuclideanClassOneShardSpec := by
  have p13 : Nat.Prime 13 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have m13 : 13 % 4 = 1 := by decide
  have m17 : 17 % 4 = 1 := by decide
  let := class_one_small_quad 13 3 p13 m13 (by decide) (by decide)
  let := class_one_small_quad 17 4 p17 m17 (by decide) (by decide)
  exact ⟨⟨p13, m13, fun I => inferInstance⟩, ⟨p17, m17, fun I => inferInstance⟩⟩

end GaussRealClassOneDag.Primes13And17NormEuclideanClassOneShard
