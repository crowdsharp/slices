import ManinCubicSurfaceDag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace ManinCubicSurfaceDag.UniqueFourthCubeBoxBoundWitness


theorem unique_4th_cube_manin_ok : ManinCubicSurfaceDag.Specs.UniqueFourthCubeBoxBoundWitnessSpec := by
  intro B hB
  let I := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let T := I ×ˢ (I ×ˢ I)
  let P := (I ×ˢ (I ×ˢ (I ×ˢ Finset.Icc 1 (B : ℤ)))).filter (fun x =>
    Int.gcd (Int.gcd x.1 x.2.1) (Int.gcd x.2.2.1 x.2.2.2) = 1 ∧
    x.1 + x.2.1 ≠ 0 ∧ x.1 + x.2.2.1 ≠ 0 ∧ x.1 + x.2.2.2 ≠ 0 ∧
    x.1 ^ 3 + x.2.1 ^ 3 + x.2.2.1 ^ 3 + x.2.2.2 ^ 3 = 0)
  let project (x : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (x.1, x.2.1, x.2.2.1)
  have hmap : Set.MapsTo project (P : Set (ℤ × ℤ × ℤ × ℤ)) T := by
    intro x hx
    have hp := (Finset.mem_filter.mp (show x ∈ P from hx)).1
    simp only [Finset.mem_product] at hp
    exact Finset.mem_product.mpr ⟨hp.1, Finset.mem_product.mpr ⟨hp.2.1, hp.2.2.1⟩⟩
  have hinj : (P : Set (ℤ × ℤ × ℤ × ℤ)).InjOn project := by
    rintro ⟨x₀, x₁, x₂, x₃⟩ hx ⟨y₀, y₁, y₂, y₃⟩ hy he
    change (x₀, x₁, x₂) = (y₀, y₁, y₂) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hx₀ := (Finset.mem_filter.mp (show (x₀, x₁, x₂, x₃) ∈ P from hx)).2.2.2.2.2
    have hy₀ := (Finset.mem_filter.mp (show (x₀, x₁, x₂, y₃) ∈ P from hy)).2.2.2.2.2
    have hc : x₃ ^ 3 = y₃ ^ 3 := by
      change x₀^3 + x₁^3 + x₂^3 + x₃^3 = 0 at hx₀
      change x₀^3 + x₁^3 + x₂^3 + y₃^3 = 0 at hy₀
      omega
    have heq : x₃ = y₃ := ((show Odd (3 : ℕ) by decide).strictMono_pow (R := ℤ)).injective hc
    subst y₃
    rfl
  have hcard := Finset.card_le_card_of_injOn project hmap hinj
  have hI : I.card = 2 * B + 1 := by
    dsimp only [I]
    rw [Int.card_Icc]
    omega
  have hT : T.card = (2 * B + 1)^3 := by
    simp only [T, Finset.card_product, hI, pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [hT] at hcard
  have hc : (ManinCubicSurfaceDag.Specs.fermatCubicNonLinePts B : ℝ) ≤ (2 * (B : ℝ) + 1)^3 := by
    change (P.card : ℝ) ≤ _
    exact_mod_cast hcard
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  calc
    _ ≤ (2 * (B : ℝ) + 1)^3 := hc
    _ ≤ (3 * (B : ℝ))^3 := pow_le_pow_left₀ (by positivity) (by linarith only [hB1]) _
    _ = 27 * (B : ℝ)^3 := by ring

end ManinCubicSurfaceDag.UniqueFourthCubeBoxBoundWitness
