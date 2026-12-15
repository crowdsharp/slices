import Furstenberg23RigidityDag.Specs
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace Furstenberg23RigidityDag.AtomicPointMassForcesRationalSupportEliminator

open Set MeasureTheory Furstenberg23RigidityDag.Specs

private theorem rat_fract_iff (m : ℕ) (hm : m ≠ 0) (x : ℝ) :
    (∃ q : ℚ, (q : ℝ) = x) ↔ ∃ q : ℚ, (q : ℝ) = mapFractMul m x := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨(m : ℚ) * q - (⌊(m : ℝ) * (q : ℝ)⌋ : ℚ), ?_⟩
    simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast, mapFractMul, Int.fract]
  · rintro ⟨q, hq⟩
    refine ⟨(q + (⌊(m : ℝ) * x⌋ : ℚ)) / (m : ℚ), ?_⟩
    simp only [Rat.cast_div, Rat.cast_add, Rat.cast_intCast, Rat.cast_natCast, hq]
    apply (div_eq_iff (by exact_mod_cast hm)).mpr
    rw [mapFractMul, Int.fract_add_floor]
    exact mul_comm _ _

private theorem fract_mul_fract (m : ℕ) (a : ℝ) :
    Int.fract ((m : ℝ) * Int.fract a) = Int.fract ((m : ℝ) * a) := by
  apply Int.fract_eq_fract.mpr
  refine ⟨-(m : ℤ) * ⌊a⌋, ?_⟩
  simp only [Int.fract, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
  ring

private theorem iterate_doubling_fract {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    (mapFractMul 2)^[n] x = Int.fract ((2 : ℝ)^n * x) := by
  induction n with
  | zero =>
    simpa only [Function.iterate_zero_apply, pow_zero, one_mul] using
      (Int.fract_eq_self.mpr hx).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, mapFractMul, fract_mul_fract]
    push_cast
    congr 1
    rw [pow_succ]
    ring

theorem atomic_mass_rational_orbit_ok : Furstenberg23RigidityDag.Specs.AtomicPointMassForcesRationalSupportEliminatorSpec := by
  intro μ hp _ h2 _ he hAtom
  classical
  let _ : IsProbabilityMeasure μ := hp
  obtain ⟨x, hx, hmass⟩ := hAtom
  have hpres : MeasurePreserving (mapFractMul 2) μ μ :=
    ⟨measurable_fract.comp (measurable_const.mul measurable_id), h2⟩
  obtain ⟨y, hy, n, hn, hret⟩ :=
    hpres.conservative.exists_mem_iterate_mem (measurableSet_singleton x).nullMeasurableSet hmass
  have hyx : y = x := by simpa only [Set.mem_singleton_iff] using hy
  subst y
  change (mapFractMul 2)^[n] x = x at hret
  rw [iterate_doubling_fract hx n] at hret
  obtain ⟨a, ha⟩ := (Int.fract_eq_iff.mp hret).2.2
  have hpow : (1 : ℝ) < (2 : ℝ)^n := one_lt_pow₀ (by norm_num) hn
  have hrat : ∃ q : ℚ, (q : ℝ) = x := by
    refine ⟨(a : ℚ) / ((2 : ℚ)^n - 1), ?_⟩
    push_cast
    apply (div_eq_iff (sub_ne_zero.mpr hpow.ne')).mpr
    linarith only [ha]
  let R : Set ℝ := {z ∈ Set.Ico (0 : ℝ) 1 | ∃ q : ℚ, (q : ℝ) = z}
  have hcount : R.Countable :=
    (Set.countable_range (fun q : ℚ => (q : ℝ))).mono (fun z (hz : z ∈ R) => hz.2)
  have hmeas : MeasurableSet R := hcount.measurableSet
  have hImg (m : ℕ) (hm : m ≠ 0) (z : ℝ) (hz : z ∈ Set.Ico (0 : ℝ) 1) :
      z ∈ R ↔ mapFractMul m z ∈ R := by
    have ht : mapFractMul m z ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    exact ⟨fun h => ⟨ht, (rat_fract_iff m hm z).mp h.2⟩,
      fun h => ⟨hz, (rat_fract_iff m hm z).mpr h.2⟩⟩
  rcases he R hmeas (fun z hz => ⟨hImg 2 (by decide) z hz, hImg 3 (by decide) z hz⟩) with h0 | h1
  · have hsub : ({x} : Set ℝ) ⊆ R := Set.singleton_subset_iff.mpr ⟨hx, hrat⟩
    have hm := measure_mono (μ := μ) hsub
    rw [h0] at hm
    exact False.elim (hmass (le_antisymm hm bot_le))
  · exact h1

end Furstenberg23RigidityDag.AtomicPointMassForcesRationalSupportEliminator
