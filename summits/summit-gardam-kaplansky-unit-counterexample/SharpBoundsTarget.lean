import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.List.Count
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- Promislow group and torsion freeness adapted from LeanPool/lean-pool at
   babbe95b04ae2cbf4d160ff0345690cd64832e20, originally by Siddhartha Gadgil
   and Anand Rao Tadipatri. The two lists encode Giles Gardam's unit and inverse. -/

/-
Copyright (c) 2026 Siddhartha Gadgil, Anand Rao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Siddhartha Gadgil, Anand Rao
-/




/-!
# LeanPool.Polylean.UnitConjecture.Tactics.AesopRuleSets

Imported Lean Pool material for `LeanPool.Polylean.UnitConjecture.Tactics.AesopRuleSets`.
-/



namespace LeanPool.Polylean


end LeanPool.Polylean

/-
Copyright (c) 2026 Siddhartha Gadgil, Anand Rao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Siddhartha Gadgil, Anand Rao
-/




namespace LeanPool.Polylean

/-!
## Decision by enumeration

For a type `X` that is finite (or more generally, *compact*), it is possible to
automatically decide any statement of the form `∀ x : X, P x` by enumeration
when `P` is a decidable predicate on `X`
(i.e., a predicate for the individual propositions `P x` are decidable for any given `x : X`).

## Overview

The `EnumDecide.decideForall` typeclass defines the property of a type being exhaustively checkable.

Results in this file include
- `EnumDecide.decideFin` - the type `Fin n` (the canonical finite set with
  `n` elements) is checkable for any `n : ℕ`.
- `EnumDecide.decideUnit` - the single-element type is exhaustively checkable.
- `EnumDecide.decideProd`, `EnumDecide.decideSum` - the product and direct sum
  of two exhaustively checkable types.
- `EnumDecide.funEnum` - the type of functions from an exhaustively checkable
  type to a type with decidable equality is exhaustively checkable.
-/

namespace EnumDecide

/--
It is possible to check whether a given decidable predicate holds for all natural
numbers below a given bound.
-/
def decideBelow (p : Nat → Prop) [DecidablePred p] (bound : Nat) :
    Decidable (∀ n : Nat, n < bound → p n) :=
    match bound with
    | 0 => .isTrue (fun _ bd => absurd bd (Nat.not_lt_zero _))
    | k + 1 =>
      let prev := decideBelow p k
      match prev with
      | .isTrue hyp =>
        if c: p k then
          .isTrue (fun n bd => by
            rcases Nat.eq_or_lt_of_le bd with eql | lt
            · simp_all
            · exact hyp n (Nat.le_of_succ_le_succ lt))
        else
          .isFalse (fun contra => c (contra k (Nat.lt_succ_self k)))
      | .isFalse hyp =>
        .isFalse (fun contra => hyp (fun n bd => contra n (Nat.le_succ_of_le bd)))

/--
It is possible to check whether a decidable predicate on `Fin m` holds below a
given natural-number bound.
-/
def decideBelowFin {m : Nat} (p : Fin m → Prop) [DecidablePred p] (bound : Nat) :
    Decidable (∀ n : Fin m, n < bound → p n) :=
    match bound with
    | 0 => .isTrue (fun _ bd => absurd bd (Nat.not_lt_zero _))
    | k + 1 =>
      let prev := decideBelowFin p k
      match prev with
      | .isTrue hyp =>
        if ineq : k < m then
          if c: p ⟨k, ineq⟩ then
            .isTrue (fun n bd => by
              rcases Nat.eq_or_lt_of_le bd with eql | lt
              · have : n = ⟨k, ineq⟩ := Fin.eq_of_val_eq (by injection eql)
                exact this ▸ c
              · exact hyp n (Nat.le_of_succ_le_succ lt))
          else
            .isFalse (fun contra => c (contra ⟨k, ineq⟩ (Nat.lt_succ_self k)))
        else
          .isTrue (fun ⟨n, nbd⟩ _ => hyp ⟨n, nbd⟩ (Nat.le_trans nbd (by omega)))
      | .isFalse hyp =>
        .isFalse (fun contra => hyp (fun n bd => contra n (Nat.le_succ_of_le bd)))

/-- It is possible to decide whether a predicate holds for all elements of `Fin n`. -/
def decideFin {m : Nat} (p : Fin m → Prop) [DecidablePred p] :
    Decidable (∀ n : Fin m, p n) :=
  match decideBelowFin p m with
  | .isTrue hyp => .isTrue (fun ⟨n, ineq⟩ => hyp ⟨n, ineq⟩ ineq)
  | .isFalse hyp => .isFalse (fun contra => hyp (fun ⟨n, ineq⟩ _ => contra ⟨n, ineq⟩))

/--
A typeclass for "exhaustively verifiable types", i.e., types for which it is
possible to decide whether a given (decidable) predicate holds for all its
elements.
-/
class DecideForall (α : Type _) where
  /-- Decide whether a decidable predicate holds for all elements. -/
  decideForall (p : α → Prop) [DecidablePred p]:
    Decidable (∀ x : α, p x)

instance {k : Nat} : DecideForall (Fin k) :=
  ⟨by apply decideFin⟩

instance {α : Type _} [dfa : DecideForall α] {p : α → Prop} [DecidablePred p] :
    Decidable (∀ x : α, p x) :=
  dfa.decideForall p

example : ∀ x : Fin 3, x + 0 = x := by decide

example : ∀ x y : Fin 3, x + y = y + x := by decide

example : ∀ x y z : Fin 3, (x + y) + z = x + (y + z) := by decide

@[reducible, instance]
def decideProd {α β : Type _} [dfa : DecideForall α] [dfb : DecideForall β]
    (p : α × β → Prop) [DecidablePred p] : Decidable (∀ xy : α × β, p xy) :=
    if c: (∀ x: α, ∀ y : β, p (x, y)) then
      .isTrue (fun (x, y) => c x y)
    else
      .isFalse (fun contra => c (fun x y => contra (x, y)))

instance {α β : Type _} [dfa : DecideForall α] [dfb : DecideForall β] :
  DecideForall (α × β) :=
  ⟨by apply decideProd⟩

@[reducible, instance]
def decideUnit (p : Unit → Prop) [DecidablePred p] : Decidable (∀ x : Unit, p x) :=
  if c : p () then
    .isTrue (fun x => by cases x; exact c)
  else
    .isFalse (fun contra => c (contra ()))

instance : DecideForall Unit :=
  ⟨by apply decideUnit⟩

@[reducible, instance]
def decideSum {α β : Type _} [dfa : DecideForall α] [dfb : DecideForall β]
    (p : α ⊕ β → Prop) [DecidablePred p] : Decidable (∀ x : α ⊕ β, p x) :=
    if c: ∀x: α, p (Sum.inl x) then
      if c': ∀y: β, p (Sum.inr y) then
        .isTrue (fun x => by cases x with | inl a => exact c a | inr a => exact c' a)
      else
        .isFalse (fun contra => c' (fun x => contra (Sum.inr x)))
    else
      .isFalse (fun contra => c (fun x => contra (Sum.inl x)))

instance {α β : Type _} [dfa : DecideForall α] [dfb : DecideForall β] :
  DecideForall (α ⊕ β) :=
  ⟨by apply decideSum⟩

instance funEnum {α β : Type _} [dfa : DecideForall α] [dfb : DecidableEq β] :
    DecidableEq (α → β) := fun f g =>
      if c: ∀ x: α, f x = g x then
        .isTrue (funext c)
      else
        .isFalse (fun contra => c (congrFun contra))


example : ∀ xy : (Fin 3) × (Fin 2),
      xy.1.val + xy.2.val = xy.2.val + xy.1.val := by decide
end EnumDecide
end LeanPool.Polylean

/-
Copyright (c) 2026 Siddhartha Gadgil, Anand Rao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Siddhartha Gadgil, Anand Rao
-/






/-!

## Free groups

The definition of a free group on a basis, along with a few properties.

Free groups are defined constructively to allow automatic equality checking of
homomorphisms on finitely generated free groups.

## Overview
- `AddFreeGroup` - the main definition.
- `decideHomsEqual` - the crucial result that allows the
  automatic comparison of homomorphisms by checking their values on the basis.
- `ℤFree` - a proof that the additive group of integers is a free group on the one-element type.
- `prodFree` - a proof that the product of free groups is free.
-/



namespace LeanPool.Polylean


/-- Free (Additive) Groups, implemented as a typeclass.
    A free additive group with a basis `X` is an additive group `F` with an
    inclusion map `ι : X → F`,
    such that any map `f : X → A` from the basis to any Abelian group `A`
    extends *uniquely* to an *additive group homomorphism* `φ : F →+ A`. -/
class AddFreeGroup (F : Type _) [AddCommGroup F] (X : Type _) where
  /-- The inclusion map from the basis to the free group. -/
  ι : X → F
  /-- The homomorphism from the free group induced by a map from the basis. -/
  inducedHom : (A : Type) → [AddCommGroup A] → (X → A) → (F →+ A)
  /-- A proof that the induced homomorphism extends the map from the basis. -/
  induced_extends {A : Type} [AddCommGroup A] : ∀ f : X → A, (inducedHom A f) ∘ ι = f
  /-- A proof that any homomorphism extending a map from the basis must be unique. -/
  unique_extension {A : Type} [AddCommGroup A] (f g : F →+ A) : f ∘ ι = g ∘ ι → f = g


/-- The additive group of integers `ℤ` is the free group on a singleton basis. -/
instance ℤFree : AddFreeGroup ℤ Unit where
  ι := fun _ => 1
  inducedHom := fun A _ f => (zmultiplesHom A).toFun (f ())
  induced_extends := by
    intro A _ f
    funext u; simp_all
  unique_extension := by
    intro A abg f g hyp
    let hyp' := congrFun hyp ()
    dsimp at hyp'
    rwa [← zmultiplesHom_symm_apply, ← zmultiplesHom_symm_apply, Equiv.apply_eq_iff_eq] at hyp'


open EnumDecide in
/-- Equality of homomorphisms from a free group on an exhaustively searchable basis is decidable. -/
def decideHomsEqual {F : Type _} [AddCommGroup F] {X : Type _} [DecideForall X]
    [fgp : AddFreeGroup F X]
    {A : Type _} [AddCommGroup A] [DecidableEq A] : DecidableEq (F →+ A) := fun f g =>
  if c : ∀ x : X, f (fgp.ι x) = g (fgp.ι x) then
    .isTrue (fgp.unique_extension f g (funext c))
  else
    .isFalse (fun contra => c (fun _ => congrFun (congrArg _ contra) _))

namespace AddFreeGroup.Product

variable {A B : Type _} [AddCommGroup A] [AddCommGroup B]
variable {X_A X_B : Type _}
variable [FAb_A : AddFreeGroup A X_A] [FAb_B : AddFreeGroup B X_B]

/-- The inclusion map from the direct sum of the bases of two free groups into their product. -/
def ι : (X_A ⊕ X_B) → A × B
  | Sum.inl x_a => (FAb_A.ι x_a, 0)
  | Sum.inr x_b => (0, FAb_B.ι x_b)

/-- The group homomorphism from the product of two free groups induced by a map from the basis. -/
def inducedProdHom (G : Type _) [AddCommGroup G] (f : X_A ⊕ X_B → G) : A × B →+ G :=
    let f_A : X_A → G := f ∘ Sum.inl
    let f_B : X_B → G := f ∘ Sum.inr
    AddMonoidHom.coprod
      (FAb_A.inducedHom G f_A)
      (FAb_B.inducedHom G f_B)

/-- The product of free groups is free. -/
instance prodFree : AddFreeGroup (A × B) (X_A ⊕ X_B) :=
  {
    ι := ι
    inducedHom := inducedProdHom
    induced_extends := by
      intro _ _ f
      funext x
      cases x with
      | inl x =>
        unfold inducedProdHom ι
        dsimp
        rw [map_zero, add_zero]
        exact congrFun (FAb_A.induced_extends (f ∘ Sum.inl)) x
      | inr x =>
        unfold inducedProdHom ι
        dsimp
        rw [map_zero, zero_add]
        exact congrFun (FAb_B.induced_extends (f ∘ Sum.inr)) x
    unique_extension := by
      intro _ _ f g hyp
      ext ⟨a, b⟩
      rw [show (a, b) = (a, 0) + (0, b) by simp, map_add, map_add]
      have A_unique : f.comp (.inl A B) = g.comp (.inl A B) := by
        apply FAb_A.unique_extension; funext x_A; apply congrFun hyp (Sum.inl x_A)
      have B_unique : f.comp (.inr A B) = g.comp (.inr A B) := by
        apply FAb_B.unique_extension; funext x_B; apply congrFun hyp (Sum.inr x_B)
      change f.comp (.inl _ _) a + f.comp (.inr _ _) b =
           g.comp (.inl _ _) a + g.comp (.inr _ _) b
      rw [A_unique, B_unique]
  }

end AddFreeGroup.Product

end LeanPool.Polylean

/-
Copyright (c) 2026 Siddhartha Gadgil, Anand Rao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Siddhartha Gadgil, Anand Rao
-/














/-!
## Cocycles and Group actions by automorphisms
The definitions of cocycles and group actions by automorphisms, which are required for the
Metabelian construction.

## Overview
- `AutAction` - the definition of an action of one group on another by automorphisms.
  This is done as a typeclass representing the property of being an action by automorphisms.
- `Cocycle` - the definition of a *cocycle* associated with a certain action by
  automorphisms. This is also done as a typeclass with the function as an explicit
  argument and the action as a field of the structure.
-/



namespace LeanPool.Polylean


/-!
### Actions by automorphisms
-/

/-- An action of an additive group on another additive group by automorphisms.
    There is a closely related typeclass `DistribMulAction` in `Mathlib` that uses
    multiplicative notation. -/
class AutAction {A B : Type _} [AddGroup A] [AddGroup B] (α : A → (B →+ B)) where
  /-- The automorphism corresponding to the zero element is the identity. -/
  id_action : α 0 = .id _
  /-- The compatibility of group addition with the action by automorphisms. -/
  compatibility : ∀ a a' : A, α (a + a') = (α a).comp (α a')


namespace AutAction


variable {A B : Type _} [AddGroup A] [AddGroup B] (α : A → (B →+ B)) [AutAction α]

/-!
Some easy consequences of the definition of an action by automorphisms.
-/

omit [AddGroup A] [AutAction α] in
lemma apply_zero : ∀ {a : A}, α a (0 : B) = (0 : B) := by
  simp_all

lemma zero_apply : ∀ {b : B}, α (0 : A) b = b := by
  intro b
  have h := congrArg (fun f : B →+ B => f b) (AutAction.id_action (α := α))
  simpa using h

omit [AddGroup A] [AutAction α] in
lemma apply_add : ∀ {a : A} {b b' : B}, α a (b + b') = α a b + α a b' := by
  simp_all

lemma compatibility' : ∀ {a a' : A} {b : B}, α a (α a' b) = α (a + a') b := by
  intro a a' b
  have h := congrArg (fun f : B →+ B => f b) (AutAction.compatibility (α := α) a a')
  simpa [AddMonoidHom.comp_apply] using h.symm

lemma act_neg_act {a : A} {b : B} : α a (α (-a) b) = b := by
  rw [compatibility']
  rw [add_neg_cancel, zero_apply]

omit [AddGroup A] [AutAction α] in
lemma apply_neg : ∀ {a : A} {b : B}, α a (-b) = -α a b := by
  simp_all

end AutAction


/-!
### Cocycles
-/

/--
A cocycle associated with a certain action of `Q` on `K` via automorphisms is a
function from `Q × Q` to `K` satisfying a certain requirement known as the "cocycle condition". -/
class Cocycle {Q K : Type _} [AddGroup Q] [AddGroup K] (c : Q → Q → K) where
  /-- An action of the quotient on the kernel by automorphisms. -/
  α : Q → (K →+ K)
  /-- A typeclass instance for the action by automorphisms. -/
  autAct : AutAction α
  /-- The value of the cocycle is zero when its inputs are zero, as a convention. -/
  cocycle_zero : c 0 0 = (0 : K)
  /-- The *cocycle condition*. -/
  cocycle_condition :
    ∀ q q' q'' : Q, c q q' + c (q + q') q'' = α q (c q' q'') + c q (q' + q'')


namespace Cocycle

/-!
A few deductions from the cocycle condition.
-/

variable {Q K : Type _} [AddGroup Q] [AddGroup K]
variable (c : Q → Q → K) [ccl : Cocycle c]


instance : AutAction ccl.α := ccl.autAct

lemma left_id {q : Q} : c 0 q = (0 : K) := by
  have := ccl.cocycle_condition 0 0 q
  simp only [ccl.cocycle_zero, AutAction.id_action, zero_add, add_zero,
    AddMonoidHom.id_apply] at this
  simp_all


lemma right_id {q : Q} : c q 0 = (0 : K) := by
  have := ccl.cocycle_condition q 0 0
  simp only [ccl.cocycle_zero, AutAction.apply_zero, zero_add, add_zero] at this
  simp_all

lemma inv_rel (q : Q) : c q (-q) = ccl.α q (c (-q) q) := by
  have := ccl.cocycle_condition q (-q) q
  simpa [left_id, right_id] using this

lemma inv_rel' (q : Q) : c (-q) q = ccl.α (-q) (c q (-q)) := by
  have := inv_rel c (-q)
  simp_all only [neg_neg]

end Cocycle

end LeanPool.Polylean

/-
Copyright (c) 2026 Siddhartha Gadgil, Anand Rao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Siddhartha Gadgil, Anand Rao
-/












/-!

## Metabelian groups

Metabelian groups are group extensions `1 → K → G → Q → 1` with both the kernel
and the quotient Abelian.
Such an extension is determined by data:

* a group action of `Q` on `K` by automorphisms
* a cocyle `c: Q → Q → K`

We define the cocycle condition and construct a group structure on a structure extending `K × Q`.
The main step is to show that the cocyle condition implies associativity.
-/



namespace LeanPool.Polylean


namespace MetabelianGroup

variable {Q K : Type _} [AddGroup Q] [AddCommGroup K]
variable (c : Q → Q → K) [ccl : Cocycle c]

/-- The multiplication operation defined using the cocycle.
The cocycle condition is crucially used in showing associativity and other properties. -/
@[reducible]
def mul : (K × Q) → (K × Q) → (K × Q)
  | (k, q), (k', q') => (k + ccl.α q k' + c q q', q + q')

/-- The identity element of the Metabelian group,
  which is the ordered pair of the identities of the individual groups. -/
@[reducible]
def e : K × Q := (0, 0)

/-- The inverse operation of the Metabelian group. -/
@[reducible]
def inv : K × Q → K × Q
  | (k, q) => (- (ccl.α (-q) (k + c q (-q))), -q)

/-!
Some of the standard lemmas to show that `K × Q` has the structure of a group with the
above operations.
-/

lemma left_id : ∀ (g : K × Q), mul c e g = g
  | (k, q) => by
    have : AutAction ccl.α := ccl.autAct
    simp [mul, Cocycle.left_id (c := c), AutAction.zero_apply]

lemma right_id : ∀ (g : K × Q), mul c g e = g
  | (k, q) => by
    have : AutAction ccl.α := ccl.autAct
    simp [mul, Cocycle.right_id (c := c), AutAction.apply_zero]

lemma left_inv : ∀ (g : K × Q), mul c (inv c g) g = e
  | (k , q) => by
    have := Cocycle.inv_rel' c q
    simp only [mul, e, Prod.mk.injEq, map_add, neg_add_cancel]
    constructor
    · rw [Cocycle.inv_rel' c q]
      abel
    · simp

lemma right_inv : ∀ (g : K × Q), mul c g (inv c g) = e
  | (k, q) => by
    simp only [mul, e, Prod.mk.injEq, map_neg, AutAction.act_neg_act, add_neg_cancel]
    constructor
    · abel
    · trivial

theorem mul_assoc : ∀ (g g' g'' : K × Q), mul c (mul c g g') g'' = mul c g (mul c g' g'')
  | (k, q), (k', q'), (k'', q'') => by
    simp only [mul, Prod.mk.injEq, map_add, AutAction.compatibility']
    constructor
    · simp only [add_assoc, add_left_cancel_iff]
      rw [add_left_comm, add_left_cancel_iff]
      exact ccl.cocycle_condition q q' q''
    · apply add_assoc

/-- A group structure on `K × Q` using the above multiplication operation. -/
@[reducible]
def metabelianGroup : Group (K × Q) :=
    {
      mul := mul c,
      one := e,
      inv := inv c,
      mul_one := right_id c,
      one_mul := left_id c,
      mul_assoc := mul_assoc c,
      inv_mul_cancel := left_inv c,
      div_eq_mul_inv := by intros; rfl
    }

end MetabelianGroup

end LeanPool.Polylean

/-
Copyright (c) 2026 Siddhartha Gadgil, Anand Rao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Siddhartha Gadgil, Anand Rao
-/














/-!
## The construction of the group `P`

We construct the group `P` (the *Promislow* or *Hantzsche–Wendt* group) as a Metabelian group.

This is done via the cocycle construction, using the explicit action and cocycle described in
Section 3.1 of Giles Gardam's paper (https: //arxiv.org/abs/2102.11818).
-/



namespace LeanPool.Polylean


/-!
### The components of the group `P`
The group `P` is constructed as a Metabelian group with kernel `K := ℤ³` and
quotient `Q := ℤ/2 × ℤ/2`.
-/

/-! The *kernel* group -/

/-- The *kernel* group - `ℤ³`, the free Abelian group on three generators. -/
abbrev K := ℤ × ℤ × ℤ

instance KGrp : AddCommGroup K := inferInstance

/-- Equality of endomorphisms of `K` is decidable, as `K` is a free group with
basis `Unit ⊕ Unit ⊕ Unit`. -/
instance : DecidableEq (K →+ K) := decideHomsEqual (X := Unit ⊕ Unit ⊕ Unit)


/-! The *quotient* group -/

/-- The *quotient* group - `ℤ/2 × ℤ/2`, the Klein Four group. -/
abbrev Q := Fin 2 × Fin 2

instance QGrp : AddCommGroup Q := inferInstance

/-!
### The group elements
-/

namespace K

/-! The generators of the free Abelian group `K`. -/

/-- The first generator of `K`. -/
abbrev x : K := (1, 0, 0)
/-- The second generator of `K`. -/
abbrev y : K := (0, 1, 0)
/-- The third generator of `K`. -/
abbrev z : K := (0, 0, 1)

end K


namespace Q

/-! The elements of the Klein Four group `Q`. -/

/-- The identity element of `Q`. -/
@[match_pattern]
def e : Q := (⟨0, by decide⟩, ⟨0, by decide⟩)
/-- The first generator of `Q`. -/
@[match_pattern]
def a : Q := (⟨1, by decide⟩, ⟨0, by decide⟩)
/-- The second generator of `Q`. -/
@[match_pattern]
def b : Q := (⟨0, by decide⟩, ⟨1, by decide⟩)
/-- The product of the first two generators of `Q`. -/
@[match_pattern]
def c : Q := (⟨1, by decide⟩, ⟨1, by decide⟩)

end Q


/-!
### The action of `Q` on `K` by automorphisms
The action of the group `Q` on the kernel `K` by automorphisms required for constructing `P`.
-/

/-- An abbreviation for the negation homomorphism on commutative groups. -/
abbrev neg (α : Type _) [SubtractionCommMonoid α] := negAddMonoidHom (α := α)



/-- The action of `Q` on `K` by automorphisms.
The action can be given a component-wise description in terms of `id` and `neg`, the
identity and negation homomorphisms. -/
@[reducible]
def action : Q → (K →+ K)
  | .e => (AddMonoidHom.id ℤ).prodMap ((AddMonoidHom.id ℤ).prodMap (.id ℤ))
  | .a => (AddMonoidHom.id ℤ).prodMap ((neg ℤ).prodMap (neg ℤ))
  | .b => (neg ℤ).prodMap ((AddMonoidHom.id ℤ).prodMap (neg ℤ))
  | .c => (neg ℤ).prodMap ((neg ℤ).prodMap (.id ℤ))

/-- A verification that the above action is indeed an action by automorphisms.
  This is done automatically with the machinery of decidable equality of homomorphisms
  on free groups. -/
instance : AutAction action :=
  { id_action := rfl
    compatibility := by decide }

/-! ### The cocycle -/

open K Q in
/-- The cocycle in the construction of `P`. -/
@[reducible]
def cocycle : Q → Q → K
  | a , a => x
  | a , c => x
  | b , b => y
  | c , b => -y
  | c , c => z
  | b , c => -x + -z
  | c , a => -y + z
  | b , a => -x + y + -z
  | _ , _ => 0

/-- A verification that the `cocycle` function indeed satisfies the cocycle condition.
  This check is performed fully automatically using previously defined decision procedures. -/
instance PCocycle : Cocycle cocycle :=
  { α := action
    autAct := inferInstance
    cocycle_zero := rfl
    cocycle_condition := by decide }

/-!
### The construction of `P`
The construction of the group `P` as a Metabelian group from the given action and cocycle.
-/

/-- the group `P` constructed via the cocycle construction -/
def P := K × Q

namespace P

instance (priority := high) PGrp : Group P := MetabelianGroup.metabelianGroup cocycle

/-- Multiplication for `P` coming from its metabelian group structure. -/
scoped instance (priority := high) : HMul (K × Q) (K × Q) (K × Q) := ⟨PGrp.mul⟩
/-- Multiplication for `P` coming from its metabelian group structure. -/
scoped instance (priority := high) : Mul (K × Q) := ⟨PGrp.mul⟩
@[reducible]
instance instPow : Pow (K × Q) ℕ :=
  ⟨fun p n => PGrp.toMonoid.npow n p⟩


instance : DecidableEq P := inferInstanceAs <| DecidableEq (K × Q)

/-- A confirmation that multiplication in `P` is as expected from the Metabelian
group structure. -/
@[simp]
theorem mul (k k' : K) (q q' : Q) :
    (k, q) * (k', q') = (k + action q k' + cocycle q q', q + q') := rfl

theorem one : (1 : P) = ((0, 0, 0), Q.e) := rfl

/-- Powers of kernel elements remain in the kernel. -/
theorem kernel_pow (k : K) (n : ℕ) : ((k, Q.e) : P) ^ n = (n • k, Q.e) := by
  induction n with
  | zero =>
      unfold HPow.hPow instHPow Pow.pow instPow
      simp
      rfl
  | succ n ih =>
      unfold HPow.hPow instHPow Pow.pow instPow
      change PGrp.toMonoid.npow (n + 1) ((k, Q.e) : P) = ((n + 1) • k, Q.e)
      have step :
          PGrp.toMonoid.npow (n + 1) ((k, Q.e) : P) =
            PGrp.toMonoid.mul (PGrp.toMonoid.npow n ((k, Q.e) : P)) ((k, Q.e) : P) :=
        PGrp.toMonoid.npow_succ n ((k, Q.e) : P)
      apply step.trans
      change ((k, Q.e) : P) ^ n * (k, Q.e) = ((n + 1) • k, Q.e)
      rw [ih, P.mul]
      simp only [AddMonoidHom.coe_prodMap, AddMonoidHom.coe_id, Prod.map_id, id_eq,
        Prod.mk.injEq, add_eq_left]
      constructor
      · ext <;> simp [cocycle] <;> ring_nf
      · rfl

end P

end LeanPool.Polylean

/-
Copyright (c) 2026 Siddhartha Gadgil, Anand Rao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Siddhartha Gadgil, Anand Rao
-/












/-!
## Torsion-freeness of `P`

This file contains a proof that the group `P` defined is in fact torsion-free.

Roughly, the steps are as follows (further details can be found in the corresponding
`.md` file):
1. Define a function `sq : P -> K` taking a group element `(q, k)` to its square. This
   element lies in the kernel as the group `ℤ/2 × ℤ/2` has exponent `2`.
2. Show that elements in `K`, which are integer triples of the form `(a, b, c)`, do not
   have torsion. This requires the fact that the group `ℤ`, and hence `ℤ³`, is
   torsion-free.
3. Show that no element of `P` has order precisely `2`. This is an argument by cases on
   the `Q` part of a general element of `P`.
4. Finally, show that if an element `g : G` of a group `G` satisfies `g ^ n = (1 : G)`,
   then it also satisfies `(g ^ 2) ^ n = (1 : G)`.
5. Together, these statements show that `P` is torsion-free.
-/



namespace LeanPool.Polylean

open scoped P

-- import Mathlib.Algebra.GroupPower.Basic


/-!
### Torsion-free groups
-/

/-- The definition of a torsion-free group. -/
class TorsionFree (G : Type _) [Group G] where
  /-- A group is *torsion-free* if the only element with non-trivial torsion is the
  identity element. -/
  torsionFree : ∀ g : G, ∀ n : ℕ, g ^ n.succ = 1 → g = 1

/-- The definition of torsion-free additive groups. -/
class AddTorsionFree (A : Type _) [AddGroup A] where
  /-- An additive group is *torsion-free* if the only element with non-trivial torsion is
  the identity element. -/
  torsionFree : ∀ a : A, ∀ n : ℕ, n.succ • a = 0 → a = 0

/-- ℤ is torsion-free, since it is an integral domain. -/
instance : AddTorsionFree ℤ where
  torsionFree := fun a n (h : n.succ * a = 0) => by
    cases Int.mul_eq_zero.mp h with
    | inl hyp => injection hyp; contradiction
    | inr h => exact h

/-- The product of torsion-free additive groups is torsion-free. -/
instance {A B : Type _} [AddGroup A] [AddGroup B] [AddTorsionFree A]
    [AddTorsionFree B] : AddTorsionFree (A × B) where
  torsionFree := fun (a, b) n h => by
    have h' : (n.succ • a, n.succ • b) = 0 := h
    simp only [Prod.mk.injEq, Prod.zero_eq_mk] at h'
    exact Prod.ext (AddTorsionFree.torsionFree a n h'.1) (AddTorsionFree.torsionFree b n h'.2)
/-! ### **Step 1:** Defining the square of an element of `P`. -/

/-- The function taking an element of `P` to its square, which lies in the kernel `K`. -/
@[reducible]
def _root_.LeanPool.Polylean.P.sq : P → K
  | ((p, q, r), .e) => (p + p, q + q, r + r)
  | ((_, q, _), .b) => (0, q + q + 1, 0)
  | ((p, _, _), .a) => (p + p + 1, 0, 0)
  | ((_, _, r), .c) => (0, 0, r + r + 1)

open P

/-- A proof that the function `sq` indeed takes an element of `P` to its square in `K`. -/
@[simp]
theorem sq_square : ∀ g : P, g * g = (P.sq g, .e)
    | ((p, q, r), .e) => by
        refine (P.mul (p, q, r) (p, q, r) Q.e Q.e).trans ?_
        simp [P.sq, Q.e, action, cocycle]
    | ((p, q, r), .a) => by
        refine (P.mul (p, q, r) (p, q, r) Q.a Q.a).trans ?_
        rw [show cocycle Q.a Q.a = K.x by rfl]
        simp [P.sq, Q.e, Q.a, K.x, action]
    | ((p, q, r), .b) => by
        refine (P.mul (p, q, r) (p, q, r) Q.b Q.b).trans ?_
        rw [show cocycle Q.b Q.b = K.y by rfl]
        simp [P.sq, Q.e, Q.b, K.y, action]
    | ((p, q, r), .c) => by
        refine (P.mul (p, q, r) (p, q, r) Q.c Q.c).trans ?_
        rw [show cocycle Q.c Q.c = K.z by rfl]
        simp [P.sq, Q.e, Q.c, K.z, action]

/-! ### **Step 2:** Proving that `K` (= `ℤ³`) is torsion-free. -/

/-- The kernel `ℤ³` is torsion-free. -/
instance _root_.LeanPool.Polylean.K.torsionFree : AddTorsionFree K := inferInstance

/-! ### **Step 3:** Showing that no element of `P` has order precisely two. -/

namespace IntegralCoordinate

/-! Some basic lemmas about integers needed to prove facts about `P`. -/

lemma add_twice_eq_mul_two {a : ℤ} : a + a = a * 2 := by
  rw [show (2 : ℤ) = 1 + 1 by rfl, mul_add, mul_one]

attribute [local simp] add_twice_eq_mul_two

/-- No odd integer is zero. -/
lemma odd_ne_zero : ∀ a : ℤ, ¬(a + a + 1 = 0) := by omega

/-- If the sum of an integer with itself is zero, then the integer is itself zero. -/
lemma zero_of_twice_zero : ∀ a : ℤ, a + a = 0 → a = 0 := by omega

end IntegralCoordinate

/-- The only element of `P` with order dividing `2` is the identity. -/
theorem square_free : ∀ {g : P}, g * g = (1 : P) → g = (1 : P)
  | ((p, q, r), .e) => by
      intro h
      let g : P := ((p, q, r), Q.e)
      have hg : g * g = 1 := h
      rw [sq_square] at hg
      change ((p + p, q + q, r + r), Q.e) = (((0, 0, 0) : K), Q.e) at hg
      injection hg with hk _
      injection hk with hp hqr
      injection hqr with hq hr
      have hp0 := IntegralCoordinate.zero_of_twice_zero p hp
      have hq0 := IntegralCoordinate.zero_of_twice_zero q hq
      have hr0 := IntegralCoordinate.zero_of_twice_zero r hr
      rw [P.one]
      simp [hp0, hq0, hr0]
      rfl
  | ((p, q, r), .a) => by
      intro h
      let g : P := ((p, q, r), Q.a)
      have hg : g * g = 1 := h
      rw [sq_square] at hg
      change ((p + p + 1, 0, 0), Q.e) = (((0, 0, 0) : K), Q.e) at hg
      injection hg with hk _
      injection hk with hp _
      exact False.elim (IntegralCoordinate.odd_ne_zero p hp)
  | ((p, q, r), .b) => by
      intro h
      let g : P := ((p, q, r), Q.b)
      have hg : g * g = 1 := h
      rw [sq_square] at hg
      change ((0, q + q + 1, 0), Q.e) = (((0, 0, 0) : K), Q.e) at hg
      injection hg with hk _
      injection hk with _ hqr
      injection hqr with hq _
      exact False.elim (IntegralCoordinate.odd_ne_zero q hq)
  | ((p, q, r), .c) => by
      intro h
      let g : P := ((p, q, r), Q.c)
      have hg : g * g = 1 := h
      rw [sq_square] at hg
      change ((0, 0, r + r + 1), Q.e) = (((0, 0, 0) : K), Q.e) at hg
      injection hg with hk _
      injection hk with _ hqr
      injection hqr with _ hr
      exact False.elim (IntegralCoordinate.odd_ne_zero r hr)


/-! ### **Step 4:** Showing square powers of torsion elements are trivial. -/

/-- If `g` is a torsion element of a group, then so is `g ^ 2`. -/
lemma torsion_implies_square_torsion {G : Type _} [Group G] (g : G) (n : ℕ)
    (g_tor : g ^ n = 1) : (g ^ 2) ^ n = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, g_tor, one_pow]

/-! ### **Step 5:** Putting the facts together. -/

/-- `P` is torsion-free. -/
instance _root_.LeanPool.Polylean.P.torsionFree : TorsionFree P where
  torsionFree := by
    intros g n g_tor -- assume `g` is a torsion element
    -- then `g ^ 2` is also a torsion element
    have square_tor : (g ^ 2) ^ n.succ = ((0, 0, 0), Q.e) :=
      torsion_implies_square_torsion g n.succ g_tor
    erw [pow_two, sq_square, P.kernel_pow, Prod.mk.injEq] at square_tor
    -- since `g ^ 2 = s g`, we have that `s g` is a torsion element
    have s_tor : n.succ • (P.sq g) = 0 := square_tor.left
    -- since `s g` lies in the kernel and the kernel is torsion-free, `s g = 0`
    have square_zero : (P.sq g, Q.e) = (0, Q.e) :=
      congrArg (·, Q.e) (K.torsionFree.torsionFree (P.sq g) n s_tor)
    rw [← sq_square] at square_zero
    -- this means `g ^ 2 = e`, and also `g = e` because `P` has no order 2 elements
    exact square_free square_zero

end LeanPool.Polylean

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-gardam-kaplansky-unit-counterexample/ (exclude .lake/) -/



open scoped Classical

open LeanPool.Polylean

namespace SharpBounds

/-- Grand Problem Specification — Gardam's Refutation of Kaplansky's Unit Conjecture in 𝔽₂[P] (21-Element Hantzsche–Wendt Nontrivial Unit) (`summit-gardam-kaplansky-unit-counterexample`):
    Giles Gardam (Annals of Mathematics 2021) refuted Kaplansky's 80-year-old Unit Conjecture by constructing an explicit 21-term nontrivial unit α · β = 1 in the group ring 𝔽₂[P] of the torsion-free Hantzsche–Wendt crystallographic group P = ⟨a, b | b⁻¹ a² b = a⁻², a⁻¹ b² a = b⁻²⟩!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-gardam-kaplansky-unit-counterexample/`. -/
def hwA (v : ℤ × ℤ × ℤ × Bool × Bool) : ℤ × ℤ × ℤ × Bool × Bool :=
  let (x, y, z, sx, sy) := v
  (x + (if sx then -1 else 1), -y, -z, sx, !sy)

def target_conjecture : Prop :=
  ∃ (G : Type) (_ : Group G),
    (∀ g : G, g ≠ 1 → ∀ n : ℕ, 1 ≤ n → g ^ n ≠ 1) ∧
    ∃ (S T : Finset G),
      2 ≤ S.card ∧ S.card ≤ 21 ∧
      ∀ h : G,
        (((S.product T).filter (fun p : G × G => p.1 * p.2 = h)).card % 2 =
          if h = 1 then 1 else 0)

private abbrev gx : P := (K.x, Q.e)
private abbrev gy : P := (K.y, Q.e)
private abbrev gz : P := (K.z, Q.e)
private abbrev ga : P := ((0, 0, 0), Q.a)
private abbrev gb : P := ((0, 0, 0), Q.b)

private def gardamP : List P :=
  [1, gx, gy, gx * gy, gz⁻¹, gx * gz⁻¹, gy * gz⁻¹, gx * gy * gz⁻¹]

private def gardamQ : List P := [gx⁻¹ * gy⁻¹, gx, gy⁻¹ * gz, gz]

private def gardamR : List P := [1, gx, gy⁻¹ * gz, gx * gy * gz]

private def gardamS : List P := [1, gx * gz⁻¹, gx⁻¹ * gz⁻¹, gy * gz⁻¹, gy⁻¹ * gz⁻¹]

private def support : List P :=
  gardamP ++ gardamQ.map (· * ga) ++ gardamR.map (· * gb) ++
    gardamS.map (fun g => g * ga * gb)

private def inverseSupport : List P :=
  gardamP.map (fun g => gx⁻¹ * (ga⁻¹ * g * ga)) ++
    gardamQ.map (fun g => gx⁻¹ * g * ga) ++
    gardamR.map (fun g => gy⁻¹ * g * gb) ++
    gardamS.map (fun g => gz⁻¹ * (ga⁻¹ * g * ga) * ga * gb)

private theorem support_nodup : support.Nodup := by decide +kernel
private theorem inverseSupport_nodup : inverseSupport.Nodup := by decide +kernel

private def oddOccurrences {A : Type} [DecidableEq A] : List A → List A
  | [] => []
  | x :: xs =>
    let ys := oddOccurrences xs
    if x ∈ ys then ys.erase x else x :: ys

private theorem count_oddOccurrences {A : Type} [DecidableEq A] (h : A) (xs : List A) :
    (oddOccurrences xs).count h = xs.count h % 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [oddOccurrences]
    by_cases hm : x ∈ oddOccurrences xs
    · rw [ite_eq_left hm]
      by_cases he : x = h
      · subst x
        have hp := List.count_pos_iff.mpr hm
        rw [List.count_erase_self, List.count_cons_self, ih]
        omega
      · rw [List.count_erase_of_ne (Ne.symm he), List.count_cons_of_ne he, ih]
    · rw [ite_eq_right hm]
      by_cases he : x = h
      · subst x
        have hz := List.count_eq_zero_of_not_mem hm
        rw [List.count_cons_self, List.count_cons_self, hz]
        omega
      · rw [List.count_cons_of_ne he, List.count_cons_of_ne he, ih]

private def productTerms : List P := (support.product inverseSupport).map (fun p => p.1 * p.2)

private theorem checked_product : oddOccurrences productTerms = [1] := by
  decide +kernel

private theorem finset_product_matches {A B : Type} [DecidableEq A] [DecidableEq B]
    (xs : List A) (ys : List B) :
    (xs.product ys).toFinset = xs.toFinset.product ys.toFinset := by
  ext p
  rcases p with ⟨a, b⟩
  rw [List.mem_toFinset]
  change (a, b) ∈ (xs ×ˢ ys) ↔ (a, b) ∈ (xs.toFinset ×ˢ ys.toFinset)
  simp only [List.mem_toFinset, List.mem_product, Finset.mem_product]

private theorem gardam_unit_parity (h : P) :
    (((support.toFinset.product inverseSupport.toFinset).filter
      (fun p : P × P => p.1 * p.2 = h)).card % 2 =
      if h = 1 then 1 else 0) := by
  rw [← finset_product_matches, List.filter_toFinset]
  have hnd : (support.product inverseSupport).Nodup :=
    List.Nodup.product support_nodup inverseSupport_nodup
  rw [List.toFinset_card_of_nodup (hnd.filter _)]
  have hcount : productTerms.count h = ((support.product inverseSupport).filter
      (fun p => decide (p.1 * p.2 = h))).length := by
    rw [productTerms, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    congr 1
  rw [← hcount, ← count_oddOccurrences, checked_product]
  by_cases he : h = 1
  · subst h
    simp
  · simp [he, List.count_cons_of_ne (Ne.symm he)]

theorem target_theorem : target_conjecture := by
  refine ⟨P, inferInstance, ?_, support.toFinset, inverseSupport.toFinset, ?_, ?_, ?_⟩
  · intro g hg n hn hpow
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m.succ := ⟨n - 1, by omega⟩
    exact hg (TorsionFree.torsionFree g m hpow)
  · rw [List.toFinset_card_of_nodup support_nodup]
    decide
  · rw [List.toFinset_card_of_nodup support_nodup]
    decide
  · intro h
    convert gardam_unit_parity h using 2 <;> congr

end SharpBounds

noncomputable instance (priority := low) crowdSharpGroupDecEq (G : Type) [Group G] : DecidableEq G := Classical.decEq G

#print axioms SharpBounds.target_theorem
