import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Gardam Torsion-Free Group-Ring Nontrivial Unit Support Size Ceiling (min |supp(α)| ≤ C) (`gardam-hantzsche-wendt-unit-support-cap`):
    Certified upper bound C ≥ 3 on the support cardinality of a nontrivial unit in 𝔽₂[G] for a torsion-free group G. -/
def GardamHantzscheWendtUnitSupportBound (C : ℝ) : Prop :=
  3 ≤ C ∧
  ∃ (G : Type) (_ : Group G) (_ : DecidableEq G),
    (∀ g : G, g ≠ 1 → ∀ n : ℕ, 1 ≤ n → g ^ n ≠ 1) ∧
    ∃ (S T : Finset G),
      2 ≤ S.card ∧ (S.card : ℝ) ≤ C ∧
      ∀ h : G,
        (((S.product T).filter (fun p : G × G => p.1 * p.2 = h)).card % 2 =
          if h = 1 then 1 else 0)

end SharpBounds

namespace SharpBounds
@[ext] structure Lattice where
  x : ℤ
  y : ℤ
  z : ℤ
  yz : y%2=z%2
  deriving DecidableEq

private def turn (a b : ℤ) := if a%2=0 then b else -b

private theorem turnMod (a b : ℤ) : turn a b % 2=b%2 := by
  unfold turn
  split <;> omega

private theorem turnAdd (a b c : ℤ) : turn a (b+c)=turn a b+turn a c := by
  by_cases h : a%2=0 <;> simp [turn,h,add_comm]

private theorem turnSum (a b c : ℤ) : turn (a+b) c=turn a (turn b c) := by
  unfold turn
  split_ifs <;> omega

private theorem turnCong {a b : ℤ} (h : a%2=b%2) (v : ℤ) : turn a v=turn b v := by
  simp only [turn,h]

private instance : One Lattice := ⟨⟨0,0,0,rfl⟩⟩
private instance : Mul Lattice := ⟨fun a b =>
  ⟨a.x + turn a.y b.x, a.y + turn a.x b.y, a.z + turn (a.x+a.y) b.z, by
    have := turnMod a.x b.y
    have := turnMod (a.x+a.y) b.z
    have := a.yz
    have := b.yz
    omega⟩⟩
private instance : Inv Lattice := ⟨fun a =>
  ⟨-turn a.y a.x,-turn a.x a.y,-turn (a.x+a.y) a.z,by
    have := turnMod a.x a.y
    have := turnMod (a.x+a.y) a.z
    have := a.yz
    omega⟩⟩

private theorem assocL (a b c : Lattice) : a*b*c=a*(b*c) := by
  have hx := turnMod a.y b.x
  have hy := turnMod a.x b.y
  apply Lattice.ext
  · change (a.x+turn a.y b.x)+turn (a.y+turn a.x b.y) c.x= a.x+turn a.y (b.x+turn b.y c.x)
    rw [turnCong (a:=a.y+turn a.x b.y) (b:=a.y+b.y) (by omega),turnSum,turnAdd,add_assoc]
  · change (a.y+turn a.x b.y)+turn (a.x+turn a.y b.x) c.y= a.y+turn a.x (b.y+turn b.x c.y)
    rw [turnCong (a:=a.x+turn a.y b.x) (b:=a.x+b.x) (by omega),turnSum,turnAdd,add_assoc]
  · change (a.z+turn (a.x+a.y) b.z)+turn ((a.x+turn a.y b.x)+(a.y+turn a.x b.y)) c.z= a.z+turn (a.x+a.y) (b.z+turn (b.x+b.y) c.z)
    rw [turnCong (a:=(a.x+turn a.y b.x)+(a.y+turn a.x b.y)) (b:=(a.x+a.y)+(b.x+b.y)) (by omega),turnSum (a.x+a.y) (b.x+b.y),turnAdd,add_assoc]

private theorem invL (a : Lattice) : a⁻¹*a=1 := by
  have hx := turnMod a.y a.x
  have hy := turnMod a.x a.y
  apply Lattice.ext
  · change -turn a.y a.x+turn (-turn a.x a.y) a.x=0
    rw [turnCong (a:= -turn a.x a.y) (b:=a.y) (by omega),neg_add_cancel]
  · change -turn a.x a.y+turn (-turn a.y a.x) a.y=0
    rw [turnCong (a:= -turn a.y a.x) (b:=a.x) (by omega),neg_add_cancel]
  · change -turn (a.x+a.y) a.z+turn (-turn a.y a.x+-turn a.x a.y) a.z=0
    rw [turnCong (a:= -turn a.y a.x+-turn a.x a.y) (b:=a.x+a.y) (by omega),neg_add_cancel]

private instance : Group Lattice := Group.ofLeftAxioms assocL
  (fun a => by
    apply Lattice.ext
    · change (0:ℤ)+turn 0 a.x=a.x
      simp [turn]
    · change (0:ℤ)+turn 0 a.y=a.y
      simp [turn]
    · change (0:ℤ)+turn (0+0) a.z=a.z
      simp [turn]) invL

private theorem fixedCoordinate (g : Lattice) (f : Lattice → ℤ)
    (h1 : f 1=0) (hm : ∀ v, f (g*v)=f g+f v) (n : ℕ) :
    f (g^n)=(n:ℤ)*f g := by
  induction n with
  | zero => simp [h1]
  | succ n ih => rw [pow_succ',hm,ih,Nat.cast_succ,add_mul,one_mul,add_comm]

private theorem freeL (g : Lattice) (hg : g ≠ 1) (n : ℕ) (hn : 1 ≤ n) (he : g^n=1) : False := by
  have hn' : (n:ℤ) ≠ 0 := by omega
  have zeroCoord (f : Lattice → ℤ) (h1 : f 1=0) (hm : ∀ v, f (g*v)=f g+f v) : f g=0 := by
    have eqn := fixedCoordinate g f h1 hm n
    rw [he,h1] at eqn
    exact (mul_eq_zero.mp eqn.symm).resolve_left hn'
  have hx (hy : g.y%2=0) : g.x=0 :=
    zeroCoord Lattice.x rfl fun v => by change g.x+turn g.y v.x=_; simp [turn,hy]
  have hy (hx : g.x%2=0) : g.y=0 :=
    zeroCoord Lattice.y rfl fun v => by change g.y+turn g.x v.y=_; simp [turn,hx]
  have hz (hp : (g.x+g.y)%2=0) : g.z=0 :=
    zeroCoord Lattice.z rfl fun v => by change g.z+turn (g.x+g.y) v.z=_; simp [turn,hp]
  have evenY : g.y%2=0 := by
    by_contra ho
    have hodd : g.x%2≠0 := fun h => ho (by rw [hy h]; decide)
    have z0 := hz (by omega)
    have := g.yz
    omega
  have x0 := hx evenY
  have y0 := hy (by rw [x0]; decide)
  exact hg (Lattice.ext x0 y0 (hz (by rw [x0,y0]; decide)))

private def leftL : List Lattice := [
  ⟨0,0,0,by decide⟩,
  ⟨0,0,2,by decide⟩,
  ⟨0,2,0,by decide⟩,
  ⟨0,2,2,by decide⟩,
  ⟨2,0,0,by decide⟩,
  ⟨2,0,2,by decide⟩,
  ⟨2,2,0,by decide⟩,
  ⟨2,2,2,by decide⟩,
  ⟨-1,-2,0,by decide⟩,
  ⟨3,0,0,by decide⟩,
  ⟨1,-2,-2,by decide⟩,
  ⟨1,0,-2,by decide⟩,
  ⟨0,1,1,by decide⟩,
  ⟨2,1,1,by decide⟩,
  ⟨0,-1,-1,by decide⟩,
  ⟨2,3,-1,by decide⟩,
  ⟨1,-1,-1,by decide⟩,
  ⟨3,-1,1,by decide⟩,
  ⟨-1,-1,1,by decide⟩,
  ⟨1,1,1,by decide⟩,
  ⟨1,-3,1,by decide⟩]
private def rightL : List Lattice := [
  ⟨-3,-2,0,by decide⟩,
  ⟨-2,-2,-2,by decide⟩,
  ⟨-2,-2,0,by decide⟩,
  ⟨-2,0,-2,by decide⟩,
  ⟨-2,0,0,by decide⟩,
  ⟨-1,-2,-2,by decide⟩,
  ⟨-1,-1,-1,by decide⟩,
  ⟨-1,0,-2,by decide⟩,
  ⟨0,-3,-1,by decide⟩,
  ⟨0,-2,-2,by decide⟩,
  ⟨0,-2,0,by decide⟩,
  ⟨0,-1,1,by decide⟩,
  ⟨0,0,-2,by decide⟩,
  ⟨0,0,0,by decide⟩,
  ⟨1,-3,-1,by decide⟩,
  ⟨1,-1,1,by decide⟩,
  ⟨1,0,0,by decide⟩,
  ⟨1,1,-1,by decide⟩,
  ⟨2,-1,1,by decide⟩,
  ⟨2,1,-1,by decide⟩,
  ⟨3,-1,-1,by decide⟩]
private def pairedL : List Lattice := [
  ⟨-4,0,0,by decide⟩,
  ⟨-3,-2,0,by decide⟩,
  ⟨-3,-2,0,by decide⟩,
  ⟨-3,-2,2,by decide⟩,
  ⟨-3,0,0,by decide⟩,
  ⟨-3,0,2,by decide⟩,
  ⟨-3,0,2,by decide⟩,
  ⟨-2,-2,-2,by decide⟩,
  ⟨-2,-2,0,by decide⟩,
  ⟨-2,-2,0,by decide⟩,
  ⟨-2,-2,2,by decide⟩,
  ⟨-2,-1,1,by decide⟩,
  ⟨-2,0,-2,by decide⟩,
  ⟨-2,0,-2,by decide⟩,
  ⟨-2,0,0,by decide⟩,
  ⟨-2,0,0,by decide⟩,
  ⟨-2,0,0,by decide⟩,
  ⟨-2,0,2,by decide⟩,
  ⟨-2,0,2,by decide⟩,
  ⟨-2,2,-2,by decide⟩,
  ⟨-2,2,0,by decide⟩,
  ⟨-2,2,0,by decide⟩,
  ⟨-2,2,2,by decide⟩,
  ⟨-1,-4,0,by decide⟩,
  ⟨-1,-2,-2,by decide⟩,
  ⟨-1,-2,-2,by decide⟩,
  ⟨-1,-2,0,by decide⟩,
  ⟨-1,-2,0,by decide⟩,
  ⟨-1,-2,2,by decide⟩,
  ⟨-1,-2,2,by decide⟩,
  ⟨-1,-1,-1,by decide⟩,
  ⟨-1,-1,-1,by decide⟩,
  ⟨-1,-1,1,by decide⟩,
  ⟨-1,0,-2,by decide⟩,
  ⟨-1,0,-2,by decide⟩,
  ⟨-1,0,0,by decide⟩,
  ⟨-1,0,0,by decide⟩,
  ⟨-1,0,0,by decide⟩,
  ⟨-1,0,0,by decide⟩,
  ⟨-1,0,0,by decide⟩,
  ⟨-1,0,2,by decide⟩,
  ⟨-1,0,2,by decide⟩,
  ⟨-1,1,-1,by decide⟩,
  ⟨-1,1,1,by decide⟩,
  ⟨-1,1,1,by decide⟩,
  ⟨-1,2,-2,by decide⟩,
  ⟨-1,2,0,by decide⟩,
  ⟨-1,2,0,by decide⟩,
  ⟨-1,2,2,by decide⟩,
  ⟨0,-4,0,by decide⟩,
  ⟨0,-3,-1,by decide⟩,
  ⟨0,-3,1,by decide⟩,
  ⟨0,-3,1,by decide⟩,
  ⟨0,-2,-2,by decide⟩,
  ⟨0,-2,-2,by decide⟩,
  ⟨0,-2,0,by decide⟩,
  ⟨0,-2,0,by decide⟩,
  ⟨0,-2,0,by decide⟩,
  ⟨0,-2,2,by decide⟩,
  ⟨0,-2,2,by decide⟩,
  ⟨0,-1,-1,by decide⟩,
  ⟨0,-1,-1,by decide⟩,
  ⟨0,-1,-1,by decide⟩,
  ⟨0,-1,1,by decide⟩,
  ⟨0,-1,1,by decide⟩,
  ⟨0,-1,3,by decide⟩,
  ⟨0,0,-2,by decide⟩,
  ⟨0,0,-2,by decide⟩,
  ⟨0,0,0,by decide⟩,
  ⟨0,0,0,by decide⟩,
  ⟨0,0,0,by decide⟩,
  ⟨0,0,0,by decide⟩,
  ⟨0,0,0,by decide⟩,
  ⟨0,0,0,by decide⟩,
  ⟨0,0,0,by decide⟩,
  ⟨0,0,0,by decide⟩,
  ⟨0,0,2,by decide⟩,
  ⟨0,0,2,by decide⟩,
  ⟨0,1,-1,by decide⟩,
  ⟨0,1,1,by decide⟩,
  ⟨0,1,1,by decide⟩,
  ⟨0,1,3,by decide⟩,
  ⟨0,2,-2,by decide⟩,
  ⟨0,2,-2,by decide⟩,
  ⟨0,2,0,by decide⟩,
  ⟨0,2,0,by decide⟩,
  ⟨0,2,0,by decide⟩,
  ⟨0,2,2,by decide⟩,
  ⟨0,2,2,by decide⟩,
  ⟨0,4,0,by decide⟩,
  ⟨1,-3,-1,by decide⟩,
  ⟨1,-3,1,by decide⟩,
  ⟨1,-3,1,by decide⟩,
  ⟨1,-2,-2,by decide⟩,
  ⟨1,-2,0,by decide⟩,
  ⟨1,-2,0,by decide⟩,
  ⟨1,-2,2,by decide⟩,
  ⟨1,-1,-3,by decide⟩,
  ⟨1,-1,-1,by decide⟩,
  ⟨1,-1,-1,by decide⟩,
  ⟨1,-1,-1,by decide⟩,
  ⟨1,-1,1,by decide⟩,
  ⟨1,-1,1,by decide⟩,
  ⟨1,-1,1,by decide⟩,
  ⟨1,-1,3,by decide⟩,
  ⟨1,0,-2,by decide⟩,
  ⟨1,0,-2,by decide⟩,
  ⟨1,0,0,by decide⟩,
  ⟨1,0,0,by decide⟩,
  ⟨1,0,0,by decide⟩,
  ⟨1,0,0,by decide⟩,
  ⟨1,0,0,by decide⟩,
  ⟨1,0,2,by decide⟩,
  ⟨1,0,2,by decide⟩,
  ⟨1,1,-3,by decide⟩,
  ⟨1,1,-1,by decide⟩,
  ⟨1,1,-1,by decide⟩,
  ⟨1,1,-1,by decide⟩,
  ⟨1,1,1,by decide⟩,
  ⟨1,1,1,by decide⟩,
  ⟨1,1,1,by decide⟩,
  ⟨1,1,3,by decide⟩,
  ⟨1,2,-2,by decide⟩,
  ⟨1,2,-2,by decide⟩,
  ⟨1,2,0,by decide⟩,
  ⟨1,2,0,by decide⟩,
  ⟨1,2,2,by decide⟩,
  ⟨1,2,2,by decide⟩,
  ⟨1,3,-1,by decide⟩,
  ⟨1,3,-1,by decide⟩,
  ⟨1,3,1,by decide⟩,
  ⟨1,4,0,by decide⟩,
  ⟨2,-3,-1,by decide⟩,
  ⟨2,-3,-1,by decide⟩,
  ⟨2,-3,1,by decide⟩,
  ⟨2,-2,-2,by decide⟩,
  ⟨2,-2,0,by decide⟩,
  ⟨2,-2,0,by decide⟩,
  ⟨2,-2,2,by decide⟩,
  ⟨2,-1,-3,by decide⟩,
  ⟨2,-1,-1,by decide⟩,
  ⟨2,-1,-1,by decide⟩,
  ⟨2,-1,1,by decide⟩,
  ⟨2,-1,1,by decide⟩,
  ⟨2,-1,1,by decide⟩,
  ⟨2,-1,1,by decide⟩,
  ⟨2,-1,3,by decide⟩,
  ⟨2,-1,3,by decide⟩,
  ⟨2,0,-2,by decide⟩,
  ⟨2,0,-2,by decide⟩,
  ⟨2,0,0,by decide⟩,
  ⟨2,0,0,by decide⟩,
  ⟨2,0,0,by decide⟩,
  ⟨2,0,2,by decide⟩,
  ⟨2,0,2,by decide⟩,
  ⟨2,1,-3,by decide⟩,
  ⟨2,1,-1,by decide⟩,
  ⟨2,1,-1,by decide⟩,
  ⟨2,1,1,by decide⟩,
  ⟨2,1,1,by decide⟩,
  ⟨2,1,1,by decide⟩,
  ⟨2,1,1,by decide⟩,
  ⟨2,1,3,by decide⟩,
  ⟨2,1,3,by decide⟩,
  ⟨2,2,-2,by decide⟩,
  ⟨2,2,0,by decide⟩,
  ⟨2,2,0,by decide⟩,
  ⟨2,2,2,by decide⟩,
  ⟨2,3,-1,by decide⟩,
  ⟨2,3,-1,by decide⟩,
  ⟨2,3,1,by decide⟩,
  ⟨3,-3,-1,by decide⟩,
  ⟨3,-3,-1,by decide⟩,
  ⟨3,-3,1,by decide⟩,
  ⟨3,-1,-3,by decide⟩,
  ⟨3,-1,-1,by decide⟩,
  ⟨3,-1,-1,by decide⟩,
  ⟨3,-1,-1,by decide⟩,
  ⟨3,-1,1,by decide⟩,
  ⟨3,-1,1,by decide⟩,
  ⟨3,-1,1,by decide⟩,
  ⟨3,-1,3,by decide⟩,
  ⟨3,0,0,by decide⟩,
  ⟨3,0,2,by decide⟩,
  ⟨3,0,2,by decide⟩,
  ⟨3,1,-3,by decide⟩,
  ⟨3,1,-1,by decide⟩,
  ⟨3,1,-1,by decide⟩,
  ⟨3,1,-1,by decide⟩,
  ⟨3,1,1,by decide⟩,
  ⟨3,1,1,by decide⟩,
  ⟨3,1,1,by decide⟩,
  ⟨3,1,3,by decide⟩,
  ⟨3,2,0,by decide⟩,
  ⟨3,2,0,by decide⟩,
  ⟨3,2,2,by decide⟩,
  ⟨3,3,-1,by decide⟩,
  ⟨3,3,1,by decide⟩,
  ⟨3,3,1,by decide⟩,
  ⟨4,-1,-1,by decide⟩,
  ⟨4,-1,1,by decide⟩,
  ⟨4,-1,1,by decide⟩,
  ⟨4,-1,3,by decide⟩,
  ⟨4,0,0,by decide⟩,
  ⟨4,1,-1,by decide⟩,
  ⟨4,1,-1,by decide⟩,
  ⟨4,1,-1,by decide⟩,
  ⟨4,1,1,by decide⟩,
  ⟨4,1,1,by decide⟩,
  ⟨4,1,3,by decide⟩,
  ⟨4,3,-1,by decide⟩,
  ⟨4,3,1,by decide⟩,
  ⟨4,3,1,by decide⟩,
  ⟨5,-1,-1,by decide⟩,
  ⟨5,-1,1,by decide⟩,
  ⟨5,-1,1,by decide⟩,
  ⟨5,1,-1,by decide⟩,
  ⟨5,1,-1,by decide⟩,
  ⟨5,1,1,by decide⟩,
  ⟨6,1,1,by decide⟩]

private def valuesL := (leftL.product rightL).map fun p => p.1*p.2
private def route (tests : List (Lattice → Bool)) (xs : List Lattice) : List Lattice :=
  match tests with
  | [] => xs
  | p::ps =>
    match xs with
    | [] => []
    | _::_ => route ps (xs.filter p) ++ route ps (xs.filter fun u => !p u)

private theorem routePerm (ps : List (Lattice → Bool)) (xs : List Lattice) : (route ps xs).Perm xs := by
  induction ps generalizing xs with
  | nil => exact List.Perm.refl _
  | cons p ps ih =>
    cases xs with
    | nil => exact List.Perm.refl _
    | cons a xs =>
      exact ((ih _).append (ih _)).trans (List.filter_append_perm p (a::xs))

private def bitKey (f : Lattice → ℤ) (n : ℕ) (a : Lattice) : Bool :=
  (f a+8).toNat.testBit n

private def testsL : List (Lattice → Bool) := [
bitKey Lattice.x 3, bitKey Lattice.x 2, bitKey Lattice.x 1, bitKey Lattice.x 0, bitKey Lattice.y 3, bitKey Lattice.y 2, bitKey Lattice.y 1, bitKey Lattice.y 0, bitKey Lattice.z 3, bitKey Lattice.z 2, bitKey Lattice.z 1, bitKey Lattice.z 0]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem sortedCertificate :
    route testsL valuesL = route testsL ((1:Lattice)::(pairedL++pairedL)) := by rfl

private theorem parityL (h : Lattice) : valuesL.count h % 2=if h=1 then 1 else 0 := by
  have p := (routePerm testsL valuesL).symm
  rw [sortedCertificate] at p
  have hcount := (p.trans (routePerm _ _)).count_eq h
  rw [hcount]
  by_cases e : h=1
  · subst h
    simp [List.count_cons,List.count_append]
    omega
  · simp [List.count_cons,List.count_append,e,Ne.symm e]
    omega

theorem target_bound : GardamHantzscheWendtUnitSupportBound (21) := by
  refine ⟨by norm_num, Lattice, inferInstance, inferInstance, freeL, leftL.toFinset, rightL.toFinset, ?_, ?_, ?_⟩
  · have hn : leftL.Nodup := by decide
    rw [List.toFinset_card_of_nodup hn]
    decide
  · have hn : leftL.Nodup := by decide
    rw [List.toFinset_card_of_nodup hn]
    norm_num [leftL]
  · intro h
    have hp : leftL.toFinset.product rightL.toFinset=(leftL.product rightL).toFinset := by
      ext ⟨a,b⟩
      simp [List.mem_product]
    have hnd : (leftL.product rightL).Nodup := List.Nodup.product (show leftL.Nodup by decide) (show rightL.Nodup by decide)
    rw [hp, hnd.card_eq_countP]
    have eqCount : valuesL.count h=(leftL.product rightL).countP (fun p => decide (p.1*p.2=h)) := by
      rw [List.count_eq_countP,valuesL,List.countP_map]
      rfl
    rw [← eqCount]
    exact parityL h
end SharpBounds

#print axioms SharpBounds.target_bound
