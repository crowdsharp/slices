import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — No-Three-in-Line Odd-Prime Grid Constructive Lower Density (max |S| ≥ C · p for All Odd Primes p) (`no-three-in-line-prime-parabola-lower-slope`):
    Universal constructive lower slope C in max |S| >= C * p for no-three-in-line grid sets. -/
def NoThreeInLinePrimeParabolaLowerSlopeBound (C : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)],
    3 ≤ p →
    ∃ S : Finset (Fin p × Fin p),
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
        a ≠ b → b ≠ c → a ≠ c →
        ((b.1.val : ℤ) - (a.1.val : ℤ)) * ((c.2.val : ℤ) - (a.2.val : ℤ)) ≠
        ((c.1.val : ℤ) - (a.1.val : ℤ)) * ((b.2.val : ℤ) - (a.2.val : ℤ))) ∧
      C * (p : ℝ) ≤ (S.card : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : NoThreeInLinePrimeParabolaLowerSlopeBound (1) := by
  intro p inst hp
  let liftPt (x : ZMod p) : Fin p := ⟨x.val, x.val_lt⟩
  let parabola (x : ZMod p) := (liftPt x,liftPt (x^2))
  have hinj : Function.Injective parabola := fun a b hab =>
    ZMod.val_injective p (congrArg (fun t : Fin p × Fin p => t.1.val) hab)
  let e : ZMod p ↪ Fin p × Fin p := ⟨parabola, hinj⟩
  refine ⟨Finset.univ.map e, ?_, ?_⟩
  · intro a ha b hb c hc hab hbc hac hcol
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hc
    have h1 : v-u ≠ 0 := sub_ne_zero.mpr (fun h => hab (congrArg e h.symm))
    have h2 : w-v ≠ 0 := sub_ne_zero.mpr (fun h => hbc (congrArg e h.symm))
    have h3 : w-u ≠ 0 := sub_ne_zero.mpr (fun h => hac (congrArg e h.symm))
    have h := congrArg (fun z : ℤ => (z : ZMod p)) hcol
    simp only [e,Function.Embedding.coeFn_mk,parabola,liftPt,Int.cast_mul,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val] at h
    apply (mul_ne_zero (mul_ne_zero h1 h3) h2)
    linear_combination h
  · simp [ZMod.card]
end SharpBounds

#print axioms SharpBounds.target_bound
