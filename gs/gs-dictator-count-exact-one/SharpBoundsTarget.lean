import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Uniqueness of the Gibbard–Satterthwaite Dictator (#{dictators} = 1 for |𝒜| ≥ 2) (`gs-dictator-count-exact-one`):
    Smallest constant C ≥ 1 bounding the number of simultaneous dictators of any social choice function on m ≥ 2 candidates. -/
def GsDictatorCountExactOneBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (n m : ℕ), 1 ≤ n → 2 ≤ m →
    ∀ f : (Fin n → Equiv.Perm (Fin m)) → Fin m,
      ((Finset.univ.filter (fun d : Fin n =>
        ∀ (P : Fin n → Equiv.Perm (Fin m)) (a : Fin m),
          a ≠ f P → P d a < P d (f P))).card : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : GsDictatorCountExactOneBound (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro n m hn hm f
  let top : Fin m := ⟨m-1,by omega⟩
  let bot : Fin m := ⟨0,by omega⟩
  have diff : top ≠ bot := by
    intro h
    have e := congrArg Fin.val h
    change m-1=0 at e
    omega
  have htop (a : Fin m) : a ≤ top := by
    change a.val ≤ m-1
    omega
  suffices H : (Finset.univ.filter (fun d : Fin n => ∀ (P : Fin n → Equiv.Perm (Fin m)) (a : Fin m),
      a ≠ f P → P d a < P d (f P))).card ≤ 1 by exact_mod_cast H
  apply Finset.card_le_one.mpr
  intro d hd e he
  by_contra hde
  let P : Fin n → Equiv.Perm (Fin m) := fun i => if i=e then Equiv.swap top bot else Equiv.refl _
  have hd' := (Finset.mem_filter.mp hd).2 P top
  have he' := (Finset.mem_filter.mp he).2 P bot
  have first : top=f P := by
    by_contra h
    have hh := hd' h
    simp only [P,if_neg hde,Equiv.refl_apply] at hh
    exact (not_lt_of_ge (htop _)) hh
  have hb : bot≠f P := by rw [← first]; exact diff.symm
  have hh := he' hb
  simp only [P,if_pos rfl,Equiv.swap_apply_right] at hh
  exact not_lt_of_ge (htop _) hh
end SharpBounds

#print axioms SharpBounds.target_bound
