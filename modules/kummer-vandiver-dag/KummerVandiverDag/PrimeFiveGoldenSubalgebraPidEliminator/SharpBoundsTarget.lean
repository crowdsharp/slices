import KummerVandiverDag.Specs
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination

open scoped Classical

namespace KummerVandiverDag.PrimeFiveGoldenSubalgebraPidEliminator

open QuadraticAlgebra

private abbrev ZQ := QuadraticAlgebra ℤ 1 (-1)
private abbrev RQ := QuadraticAlgebra ℝ ((1 : ℤ) : ℝ) ((-1 : ℤ) : ℝ)

private noncomputable def extend : ZQ →+* RQ :=
  mapRingHom (Int.castRingHom ℝ) 1 (-1)

private theorem extendNorm (x : ZQ) : (extend x).norm = (x.norm : ℝ) :=
  norm_mapRingHom _ _ _ _

private noncomputable def theta : ℝ := 2 * Real.cos (2 * Real.pi / 5)

private theorem thetaValue : theta = (Real.sqrt 5 - 1) / 2 := by
  unfold theta
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  have hs : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * hs

private theorem thetaEquation : theta * theta = (1 : ℤ) • (1 : ℝ) + (-1 : ℤ) • theta := by
  rw [thetaValue]
  have hs : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [one_zsmul, neg_smul]
  linear_combination (1 / 4 : ℝ) * hs

private theorem thetaIrrational : Irrational theta := by
  have h : theta = Real.goldenRatio - (1 : ℤ) := by rw [thetaValue]; unfold Real.goldenRatio; push_cast; ring
  rw [h]
  exact Real.goldenRatio_irrational.sub_intCast 1

private noncomputable def goldenMap : ZQ →ₐ[ℤ] ℝ :=
  QuadraticAlgebra.lift ⟨theta, thetaEquation⟩

private theorem goldenRange : goldenMap.range =
    Algebra.adjoin ℤ ({2 * Real.cos (2 * Real.pi / (5 : ℝ))} : Set ℝ) :=
  QuadraticAlgebra.range_lift thetaEquation

private theorem goldenInj : Function.Injective goldenMap := by
  rw [injective_iff_map_eq_zero]
  intro x h
  change x.re • (1 : ℝ) + x.im • theta = 0 at h
  simp only [zsmul_eq_mul, mul_one] at h
  by_cases hi : x.im = 0
  · have hr : x.re = 0 := by
      simp only [hi, Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h
      exact h
    exact QuadraticAlgebra.ext (by simpa using hr) (by simpa using hi)
  · exfalso
    apply thetaIrrational.ne_rational (-x.re) x.im
    apply (eq_div_iff (Int.cast_ne_zero.mpr hi)).mpr
    rw [Int.cast_neg, mul_comm]
    exact eq_neg_of_add_eq_zero_right h

private theorem normNonzero {g : ZQ} (hg : g ≠ 0) : g.norm ≠ 0 := by
  intro hn
  have hzero : g * star g = 0 := by rw [← algebraMap_norm_eq_mul_star, hn, map_zero]
  have he := congrArg goldenMap hzero
  rw [map_mul, map_zero] at he
  rcases mul_eq_zero.mp he with h | h
  · exact hg (goldenInj (h.trans (map_zero goldenMap).symm))
  · have hs : star g = 0 := goldenInj (h.trans (map_zero goldenMap).symm)
    exact hg (star_eq_zero.mp hs)

private theorem absDiffLe (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

private theorem normEstimate (a b : ℝ) (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    |a * a - a * b - b * b| ≤ 3 / 4 := by
  have hAA := mul_le_mul ha ha (abs_nonneg a) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hAB := mul_le_mul ha hb (abs_nonneg b) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hBB := mul_le_mul hb hb (abs_nonneg b) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  calc
    |a * a - a * b - b * b| ≤ |a * a - a * b| + |b * b| := absDiffLe _ _
    _ ≤ |a * a| + |a * b| + |b * b| :=
      add_le_add (absDiffLe (a * a) (a * b)) le_rfl
    _ ≤ 3 / 4 := by simp only [abs_mul]; linarith only [hAA, hAB, hBB]

private theorem normSmall {u : RQ} (hr : |u.re| ≤ 1 / 2) (hi : |u.im| ≤ 1 / 2) :
    |u.norm| ≤ 3 / 4 := by
  have he : u.norm = u.re * u.re - u.re * u.im - u.im * u.im := by
    simp [QuadraticAlgebra.norm_def, sub_eq_add_neg]
  rw [he]
  exact normEstimate u.re u.im hr hi

private theorem reduceNorm (x g : ZQ) (hg : g ≠ 0) :
    ∃ q : ZQ, (x - q * g).norm.natAbs < g.norm.natAbs := by
  have hng : (g.norm : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (normNonzero hg)
  let v : RQ := algebraMap ℝ RQ ((g.norm : ℝ)⁻¹) * star (extend g)
  have hv : v * extend g = 1 := by
    dsimp only [v]
    rw [mul_assoc, mul_comm (star (extend g)), ← algebraMap_norm_eq_mul_star,
      extendNorm, ← map_mul, inv_mul_cancel₀ hng, map_one]
  let y := extend x * v
  have hy : y * extend g = extend x := by
    dsimp only [y]
    rw [mul_assoc, hv, mul_one]
  let q : ZQ := ⟨round y.re, round y.im⟩
  let u := y - extend q
  have hre : |u.re| ≤ 1 / 2 := abs_sub_round y.re
  have him : |u.im| ≤ 1 / 2 := abs_sub_round y.im
  have hrem : extend (x - q * g) = u * extend g := by
    dsimp only [u]
    rw [sub_mul, hy, map_sub, map_mul]
  have hfactor : ((x - q * g).norm : ℝ) = u.norm * (g.norm : ℝ) := by
    rw [← extendNorm, hrem, map_mul, extendNorm]
  have hlt : |((x - q * g).norm : ℝ)| < |(g.norm : ℝ)| := calc
    _ = |u.norm| * |(g.norm : ℝ)| := by rw [hfactor, abs_mul]
    _ ≤ (3 / 4 : ℝ) * |(g.norm : ℝ)| :=
      mul_le_mul_of_nonneg_right (normSmall hre him) (abs_nonneg _)
    _ < _ := by linarith only [abs_pos.mpr hng]
  refine ⟨q, ?_⟩
  have hr : ((x - q * g).norm.natAbs : ℝ) < (g.norm.natAbs : ℝ) := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hlt
  exact_mod_cast hr

private theorem idealPrincipal (I : Ideal ZQ) : I.IsPrincipal := by
  by_cases hi : I = ⊥
  · subst I
    infer_instance
  · obtain ⟨a, ha, ha₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
    let P (v : ℕ) : Prop := ∃ x ∈ I, x ≠ 0 ∧ x.norm.natAbs = v
    have hex : ∃ v, P v := ⟨a.norm.natAbs, a, ha, ha₀, rfl⟩
    obtain ⟨g, hg, hg₀, hn⟩ := Nat.find_spec hex
    refine ⟨g, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg))⟩
    intro x hx
    obtain ⟨q, hq⟩ := reduceNorm x g hg₀
    have hr : x - q * g ∈ I := I.sub_mem hx (I.mul_mem_left _ hg)
    have hzero : x - q * g = 0 := by
      by_contra! hz
      have hmin := Nat.find_min' hex ⟨x - q * g, hr, hz, rfl⟩
      omega
    exact Ideal.mem_span_singleton'.mpr ⟨q, (sub_eq_zero.mp hzero).symm⟩

theorem p5_kummer_vandiver_pid_ok : KummerVandiverDag.Specs.PrimeFiveGoldenSubalgebraPidEliminatorSpec := by
  unfold KummerVandiverDag.Specs.PrimeFiveGoldenSubalgebraPidEliminatorSpec
  rw [← goldenRange]
  let : IsPrincipalIdealRing ZQ := ⟨idealPrincipal⟩
  let : IsPrincipalIdealRing goldenMap.range :=
    IsPrincipalIdealRing.of_surjective goldenMap.rangeRestrict.toRingHom
      goldenMap.rangeRestrict_surjective
  intro I
  infer_instance

end KummerVandiverDag.PrimeFiveGoldenSubalgebraPidEliminator
