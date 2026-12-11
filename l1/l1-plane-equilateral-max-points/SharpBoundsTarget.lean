import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 2D Manhattan Norm ℓ₁² Maximum Equilateral Set Size (e(ℓ₁²) = C) (`l1-plane-equilateral-max-points`):
    Exact maximum cardinality C = 4 of an equilateral point set in the 2D Manhattan norm l_1^2. -/
def L1PlaneEquilateralMaxPointsBound (C : ℝ) : Prop :=
  ∀ (m : ℕ) (pts : Fin m → Fin 2 → ℝ),
    (∀ i j : Fin m, i ≠ j → |pts i 0 - pts j 0| + |pts i 1 - pts j 1| = 1) →
    (m : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
private theorem rotateDist (a b : ℝ) (h : |a|+|b|=1) :
    |a+b|≤1 ∧ |a-b|≤1 ∧ (|a+b|=1 ∨ |a-b|=1) := by
  refine ⟨(abs_add_le a b).trans_eq h,(abs_sub a b).trans_eq h,?_⟩
  have ab (x : ℝ) : |x| = if 0≤x then x else -x := by split <;> rename_i hh; exact abs_of_nonneg hh; exact abs_of_neg (lt_of_not_ge hh)
  simp only [ab] at *
  split_ifs at * <;> first | left; linarith | right; linarith
private theorem sameBin {m : ℕ} (f : Fin m → ℝ) (k : Fin m)
    (hmin : ∀ i,f k≤f i) (diam : ∀ i j,|f i-f j|≤1) (i j : Fin m)
    (eqb : decide (f i=f k)=decide (f j=f k)) : |f i-f j|<1 := by
  have hi := hmin i
  have hj := hmin j
  have hu := (abs_le.mp (diam i k)).2
  have hv := (abs_le.mp (diam j k)).2
  by_cases h : f i=f k
  · have h' : f j=f k := by simpa [h] using eqb.symm
    simp [h,h']
  · have h' : f j≠f k := by simpa [h] using eqb.symm
    exact abs_lt.mpr ⟨by linarith [lt_of_le_of_ne hi (Ne.symm h)],by linarith [lt_of_le_of_ne hj (Ne.symm h')]⟩

theorem target_bound : L1PlaneEquilateralMaxPointsBound (4) := by
  intro m p he
  by_cases hm : m=0
  · simp [hm]
  letI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  let u (i : Fin m) := p i 0+p i 1
  let v (i : Fin m) := p i 0-p i 1
  have sep (i j) (hij : i≠j) : |u i-u j|≤1 ∧ |v i-v j|≤1 ∧ (|u i-u j|=1 ∨ |v i-v j|=1) := by
    have h := rotateDist _ _ (he i j hij)
    have e : u i-u j=(p i 0-p j 0)+(p i 1-p j 1) := by dsimp [u]; ring
    have f : v i-v j=(p i 0-p j 0)-(p i 1-p j 1) := by dsimp [v]; ring
    rwa [e,f]
  have dia (i j) : |u i-u j|≤1 ∧ |v i-v j|≤1 := by
    by_cases h : i=j
    · simp [h]
    · exact ⟨(sep i j h).1,(sep i j h).2.1⟩
  obtain ⟨ku,_,hu⟩ := Finset.exists_min_image Finset.univ u Finset.univ_nonempty
  obtain ⟨kv,_,hv⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  let tag (i : Fin m) := (decide (u i=u ku),decide (v i=v kv))
  have inj : Function.Injective tag := by
    intro i j hij
    by_contra h
    have du := sameBin u ku (fun a => hu a (Finset.mem_univ _)) (fun a b => (dia a b).1) i j (congrArg Prod.fst hij)
    have dv := sameBin v kv (fun a => hv a (Finset.mem_univ _)) (fun a b => (dia a b).2) i j (congrArg Prod.snd hij)
    rcases (sep i j h).2.2 with hh|hh <;> linarith
  have hcard : m≤4 := by simpa using Fintype.card_le_of_injective tag inj
  exact_mod_cast hcard
end SharpBounds

#print axioms SharpBounds.target_bound
