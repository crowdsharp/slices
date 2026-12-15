import GaussRealClassOneDag.Specs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.QuadraticAlgebra.Integral
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace GaussRealClassOneDag.PrimeFiveGoldenRingClassOneWitness

private abbrev K := QuadraticAlgebra ℚ (5 : ℚ) 0
private abbrev O := integralClosure ℤ K

private theorem prime_five : Nat.Prime 5 := by decide

local instance : Fact (∀ r : ℚ, r ^ 2 ≠ (5 : ℚ) + 0 * r) := ⟨by
  intro r h
  apply prime_five.not_isSquare
  apply Rat.isSquare_natCast_iff.mp
  exact ⟨r, by simpa [pow_two] using h.symm⟩⟩

private def golden (x y : ℚ) : K := ⟨x + y / 2, y / 2⟩

private theorem golden_norm (x y : ℚ) : (golden x y).norm = x ^ 2 + x * y - y ^ 2 := by
  simp only [QuadraticAlgebra.norm_def, golden]
  ring

private theorem golden_integral (a b : ℤ) : IsIntegral ℤ (golden (a : ℚ) (b : ℚ)) := by
  apply QuadraticAlgebra.isIntegral_of_trace_mem_range_of_norm_mem_range
  · refine ⟨2 * a + b, ?_⟩
    change ((2 * a + b : ℤ) : ℚ) = 2 * (a + (b : ℚ) / 2) + 0 * ((b : ℚ) / 2)
    push_cast
    ring
  · refine ⟨a ^ 2 + a * b - b ^ 2, ?_⟩
    rw [golden_norm]
    change ((a ^ 2 + a * b - b ^ 2 : ℤ) : ℚ) = _
    push_cast
    rfl

private theorem floor_half_bound (x : ℚ) :
    |x - (Int.floor (x + 1 / 2) : ℤ)| ≤ 1 / 2 := by
  have h₀ := Int.floor_le (x + 1 / 2)
  have h₁ := Int.lt_floor_add_one (x + 1 / 2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem golden_rounding (z : K) :
    ∃ a b : ℤ, |(z - golden a b).norm| ≤ 1 / 2 := by
  let x := z.re - z.im
  let y := 2 * z.im
  let a := ⌊x + 1 / 2⌋
  let b := ⌊y + 1 / 2⌋
  have hx : |x - (a : ℚ)| ≤ 1 / 2 := floor_half_bound x
  have hy : |y - (b : ℚ)| ≤ 1 / 2 := floor_half_bound y
  refine ⟨a, b, ?_⟩
  have he : z - golden a b = golden (x - a) (y - b) := by
    ext <;> simp only [golden, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, x, y] <;> ring
  rw [he, golden_norm]
  let r := x - (a : ℚ)
  let s := y - (b : ℚ)
  change |r| ≤ 1 / 2 at hx
  change |s| ≤ 1 / 2 at hy
  change |r ^ 2 + r * s - s ^ 2| ≤ 1 / 2
  have hb : |r * s| ≤ 1 / 4 := by
    rw [abs_mul]
    have h := mul_le_mul hx hy (abs_nonneg s) (by norm_num : (0 : ℚ) ≤ 1 / 2)
    norm_num at h ⊢
    exact h
  have hr : r ^ 2 ≤ 1 / 4 := by
    have h := mul_le_mul hx hx (abs_nonneg r) (by norm_num : (0 : ℚ) ≤ 1 / 2)
    rw [← sq_abs, pow_two] 
    linarith only [h]
  have hs : s ^ 2 ≤ 1 / 4 := by
    have h := mul_le_mul hy hy (abs_nonneg s) (by norm_num : (0 : ℚ) ≤ 1 / 2)
    rw [← sq_abs, pow_two]
    linarith only [h]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith only [hs, hlo, sq_nonneg r],
    by linarith only [hr, hhi, sq_nonneg s]⟩

private noncomputable def size (z : O) : ℕ := ⌊|(z : K).norm|⌋₊

private theorem size_cast (z : O) : (size z : ℚ) = |(z : K).norm| := by
  obtain ⟨n, hn⟩ := QuadraticAlgebra.norm_mem_range_of_isIntegral z.property
  change (n : ℚ) = (z : K).norm at hn
  have hnabs : (n.natAbs : ℚ) = |(n : ℚ)| := calc
    _ = ((n.natAbs : ℤ) : ℚ) := (Int.cast_natCast _).symm
    _ = ((|n| : ℤ) : ℚ) := congrArg (fun z : ℤ => (z : ℚ)) (Int.natCast_natAbs n)
    _ = _ := Int.cast_abs
  have h : (n.natAbs : ℚ) = |(z : K).norm| := hnabs.trans (congrArg abs hn)
  rw [size, ← h, Nat.floor_natCast]

private theorem principal_of_rounding (I : Ideal O) : I.IsPrincipal := by
  classical
  by_cases hI : I = ⊥
  · subst I
    exact ⟨0, by simp⟩
  obtain ⟨d₀, hd₀, hd₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hex : ∃ k : ℕ, ∃ d : O, d ∈ I ∧ d ≠ 0 ∧ size d = k :=
    ⟨size d₀, d₀, hd₀, hd₀ne, rfl⟩
  obtain ⟨d, hd, hdne, hsize⟩ := Nat.find_spec hex
  have hdK : (d : K) ≠ 0 := fun hz => hdne (Subtype.ext hz)
  refine ⟨d, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hd))⟩
  intro x hx
  obtain ⟨a, b, hab⟩ := golden_rounding ((x : K) / (d : K))
  let q : O := ⟨golden a b, golden_integral a b⟩
  let z := x - q * d
  have hzI : z ∈ I := I.sub_mem hx (I.mul_mem_left _ hd)
  have hzK : (z : K) = ((x : K) / (d : K) - (q : K)) * (d : K) := by
    change (x : K) - (q : K) * (d : K) = _
    rw [sub_mul, div_mul_cancel₀ _ hdK]
  have hnpos : 0 < |(d : K).norm| := abs_pos.mpr
    (fun h => hdK (QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp h))
  have hZ : z = 0 := by
    by_contra hz
    have hmin : Nat.find hex ≤ size z := Nat.find_min' hex ⟨z, hzI, hz, rfl⟩
    have hlt : (size z : ℚ) < size d := by
      rw [size_cast, size_cast, hzK, map_mul, abs_mul]
      change |((x : K) / (d : K) - golden a b).norm| * |(d : K).norm| < |(d : K).norm|
      simpa only [one_mul] using mul_lt_mul_of_pos_right
        (hab.trans_lt (by norm_num : (1 / 2 : ℚ) < 1)) hnpos
    have hltNat : size z < size d := by exact_mod_cast hlt
    omega
  exact Ideal.mem_span_singleton.mpr ⟨q, by
    have he : x = q * d := sub_eq_zero.mp hZ
    rw [he, mul_comm]⟩

theorem p5_golden_ring_pid_ok : Specs.PrimeFiveGoldenRingClassOneWitnessSpec :=
  ⟨prime_five, by decide, principal_of_rounding⟩

#print axioms p5_golden_ring_pid_ok
end GaussRealClassOneDag.PrimeFiveGoldenRingClassOneWitness
