import SumsThreeCubesDag.Specs
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.IntervalCases

namespace SumsThreeCubesDag.ModNineSevenNinthsUpperCeilingWitness

theorem mod9_three_cubes_ceil_ok : Specs.ModNineSevenNinthsUpperCeilingWitnessSpec := by
  classical
  intro M hM
  let eligible (n : ℕ) := ∃ x ∈ Finset.Icc 0 (9*M), ∃ y ∈ Finset.Icc 0 (9*M),
    ∃ z ∈ Finset.Icc 0 (9*M), x^3+y^3+z^3=n
  let S := @Finset.filter ℕ eligible (fun _ => Classical.propDecidable _) (Finset.Icc 1 (9*M))
  change S.card ≤ 7 * M
  have mem (n : S) : n.val ∈ Finset.Icc 1 (9*M) ∧ eligible n.val :=
    (@Finset.mem_filter ℕ eligible (fun _ => Classical.propDecidable _) _ _).mp n.property
  have cubeMod (x : ℕ) : x^3 % 9 = 0 ∨ x^3 % 9 = 1 ∨ x^3 % 9 = 8 := by
    have hmod : x^3 % 9 = ((x % 9)^3) % 9 := Nat.pow_mod _ _ _
    rw [hmod]
    generalize hx : x % 9 = r
    have hr : r < 9 := hx ▸ Nat.mod_lt x (by decide)
    interval_cases r <;> decide
  have forbidden (n : S) : (n.val-1)%9 ≠ 3 ∧ (n.val-1)%9 ≠ 4 := by
    have hn := (Finset.mem_Icc.mp (mem n).1).1
    obtain ⟨x,_,y,_,z,_,h⟩ := (mem n).2
    have hmod : n.val % 9 ≠ 4 ∧ n.val % 9 ≠ 5 := by
      rw [← h, Nat.add_mod (x^3+y^3) (z^3) 9, Nat.add_mod (x^3) (y^3) 9]
      rcases cubeMod x with hx | hx | hx <;>
        rcases cubeMod y with hy | hy | hy <;>
        rcases cubeMod z with hz | hz | hz <;> rw [hx,hy,hz] <;> decide
    omega
  let label (n : S) : ℕ := (n.val-1) % 9
  let f (n : S) : Fin M × Fin 7 :=
    (⟨(n.val-1)/9, by have hh := (Finset.mem_Icc.mp (mem n).1).2; omega⟩,
      ⟨if label n < 3 then label n else label n-2, by
        dsimp only [label]
        split_ifs <;> omega⟩)
  have hinj : Function.Injective f := by
    intro x y hf
    have hx := (Finset.mem_Icc.mp (mem x).1).1
    have hy := (Finset.mem_Icc.mp (mem y).1).1
    have fx := forbidden x
    have fy := forbidden y
    have h₁ := congrArg (fun p : Fin M × Fin 7 => p.1.val) hf
    have h₂ := congrArg (fun p : Fin M × Fin 7 => p.2.val) hf
    change (x.val-1)/9 = (y.val-1)/9 at h₁
    change (if (x.val-1)%9 < 3 then (x.val-1)%9 else (x.val-1)%9-2) =
      (if (y.val-1)%9 < 3 then (y.val-1)%9 else (y.val-1)%9-2) at h₂
    apply Subtype.ext
    split_ifs at h₂ <;> omega
  simpa [Fintype.card_prod, Nat.mul_comm] using Fintype.card_le_of_injective f hinj

#print axioms mod9_three_cubes_ceil_ok
end SumsThreeCubesDag.ModNineSevenNinthsUpperCeilingWitness
