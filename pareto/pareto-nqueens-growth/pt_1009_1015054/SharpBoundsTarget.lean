import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.LinearCombination

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: N-Queens Combinatorial Growth: Board n vs. Q(n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 2 ≤ y ∧ ∃ (n : ℕ) (S : Finset (Fin n → Fin n)), 4 ≤ n ∧ x ≤ (n : ℝ) ∧ y ≤ (S.card : ℝ) ∧ ∀ f ∈ S, ∀ i j : Fin n, i ≠ j → f i ≠ f j ∧ Int.natAbs ((f i).1 - (f j).1 : ℤ) ≠ Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private def slope (a : Fin 1006) : ZMod 1009 := ((a.val+2:ℕ) : ZMod 1009)

private theorem slopeVal (a : Fin 1006) : (slope a).val = a.val+2 := by
  unfold slope
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem slopeInjective : Function.Injective slope := by
  intro a b h
  have e := congrArg ZMod.val h
  rw [slopeVal,slopeVal] at e
  exact Fin.ext (by omega)

private theorem slopeConditions (a : Fin 1006) :
    slope a ≠ 0 ∧ slope a ≠ 1 ∧ slope a ≠ -1 := by
  have hlt := a.isLt
  have hn : (-1:ZMod 1009).val = 1008 := by decide
  refine ⟨?_,?_,?_⟩ <;> intro h <;> have e := congrArg ZMod.val h <;>
    rw [slopeVal] at e
  · change a.val+2 = 0 at e
    omega
  · change a.val+2 = 1 at e
    omega
  · rw [hn] at e
    omega

private def queen (p : Fin 1006 × ZMod 1009) (i : Fin 1009) : Fin 1009 :=
  ⟨(slope p.1 * (i.val:ZMod 1009)+p.2).val,ZMod.val_lt _⟩

private theorem queenCast (p : Fin 1006 × ZMod 1009) (i : Fin 1009) :
    ((queen p i).val:ZMod 1009) = slope p.1*(i.val:ZMod 1009)+p.2 := by
  unfold queen
  exact ZMod.natCast_zmod_val (slope p.1*(i.val:ZMod 1009)+p.2)

private theorem queenInjective : Function.Injective queen := by
  intro a b h
  have e (i : Fin 1009) := congrArg (fun f : Fin 1009 → Fin 1009 =>
    ((f i).val:ZMod 1009)) h
  have hzero := e 0
  have hone := e 1
  simp only [queenCast, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    mul_zero, mul_one, zero_add] at hzero hone
  rw [hzero, add_right_cancel_iff] at hone
  exact Prod.ext (slopeInjective hone) hzero

private theorem noAttacks (p : Fin 1006 × ZMod 1009) (i j : Fin 1009) (hij : i ≠ j) :
    queen p i ≠ queen p j ∧
    Int.natAbs ((queen p i).val-(queen p j).val : ℤ) ≠
      Int.natAbs ((i.val:ℤ)-j.val) := by
  let d : ZMod 1009 := (i.val:ZMod 1009)-(j.val:ZMod 1009)
  have hd : d ≠ 0 := by
    intro hz
    apply hij
    apply Fin.ext
    have he := congrArg ZMod.val (sub_eq_zero.mp hz)
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using he
  obtain ⟨h0,h1,hneg⟩ := slopeConditions p.1
  constructor
  · intro he
    have hh := congrArg (fun f : Fin 1009 => (f.val:ZMod 1009)) he
    rw [queenCast,queenCast] at hh
    have hz : slope p.1 * d = 0 := by
      unfold d
      linear_combination hh
    exact (mul_ne_zero h0 hd) hz
  · intro h
    rcases Int.natAbs_eq_natAbs_iff.mp h with h | h
    · have hh := congrArg (fun z : ℤ => (z:ZMod 1009)) h
      simp only [Int.cast_sub,Int.cast_natCast,queenCast] at hh
      have hz : (slope p.1-1)*d = 0 := by
        unfold d
        linear_combination hh
      exact (mul_ne_zero (sub_ne_zero.mpr h1) hd) hz
    · have hh := congrArg (fun z : ℤ => (z:ZMod 1009)) h
      simp only [Int.cast_neg,Int.cast_sub,Int.cast_natCast,queenCast] at hh
      have hz : (slope p.1+1)*d = 0 := by
        unfold d
        linear_combination hh
      exact (mul_ne_zero (by simpa using sub_ne_zero.mpr hneg) hd) hz

private def embedding : Fin 1006 × ZMod 1009 ↪ (Fin 1009 → Fin 1009) :=
  ⟨queen,queenInjective⟩

private theorem imageSafe (s : Finset (Fin 1006 × ZMod 1009))
    (f : Fin 1009 → Fin 1009) (hf : f ∈ s.map embedding) (i j : Fin 1009) (hij : i ≠ j) :
    f i ≠ f j ∧ Int.natAbs ((f i).val-(f j).val : ℤ) ≠
      Int.natAbs ((i.val:ℤ)-j.val) := by
  obtain ⟨p,_,he⟩ := Finset.mem_map.mp hf
  change queen p = f at he
  rw [← he]
  exact noAttacks p i j hij

theorem target_point : pareto_pred (1009) (1015054) := by
  refine ⟨by norm_num,by norm_num,1009,Finset.univ.map embedding,
    by norm_num,by norm_num,?_,imageSafe Finset.univ⟩
  rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  norm_num

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
