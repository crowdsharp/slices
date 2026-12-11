import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Positivity.Core

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Vdw3x3DoublyStochasticPermFloorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Vdw3x3DoublyStochasticPermFloorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/vdw-3x3-doubly-stochastic-perm-floor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 3×3 Doubly Stochastic Matrix Van der Waerden Permanent Floor (perm(M) ≥ C = 2/9) (`vdw-3x3-doubly-stochastic-perm-floor`):
    Exact sharp minimum permanent C = 2/9 over all 3x3 doubly stochastic matrices. -/
def Vdw3x3DoublyStochasticPermFloorBound (C : ℝ) : Prop :=
  ∀ M : Fin 3 → Fin 3 → ℝ,
    (∀ i j : Fin 3, 0 ≤ M i j) →
    (∀ i : Fin 3, ∑ j : Fin 3, M i j = 1) →
    (∀ j : Fin 3, ∑ i : Fin 3, M i j = 1) →
    C ≤ ∑ σ : Equiv.Perm (Fin 3), ∏ i : Fin 3, M i (σ i)

private theorem cubicOrdered (a b c : ℝ) (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) :
    (2/9:ℝ)*(a+b+c)^3 ≤ a^3+b^3+c^3+3*a*b*c := by
  let x := a-b
  let y := b-c
  have hx : 0 ≤ x := sub_nonneg.mpr hba
  have hy : 0 ≤ y := sub_nonneg.mpr hcb
  have h :
      9*(a^3+b^3+c^3+3*a*b*c) - 2*(a+b+c)^3 =
        7*x^3+2*y^3+15*x^2*y+3*x*y^2+9*x^2*c+9*x*y*c+9*y^2*c := by
    dsimp only [x,y]
    ring
  have hp : 0 ≤ 7*x^3+2*y^3+15*x^2*y+3*x*y^2+9*x^2*c+9*x*y*c+9*y^2*c := by positivity
  linarith

private theorem cubicTriple (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (2/9:ℝ)*(a+b+c)^3 ≤ a^3+b^3+c^3+3*a*b*c := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · nlinarith only [cubicOrdered c b a ha hab hbc]
    · rcases le_total a c with hac | hca
      · nlinarith only [cubicOrdered b c a ha hac hcb]
      · nlinarith only [cubicOrdered b a c hc hca hab]
  · rcases le_total a c with hac | hca
    · nlinarith only [cubicOrdered c a b hb hba hac]
    · rcases le_total b c with hbc | hcb
      · nlinarith only [cubicOrdered a c b hb hbc hca]
      · exact cubicOrdered a b c hc hcb hba

private theorem gridPermanent (a b c d e f : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hs : (a+b+c)+(d+e+f)=1) :
    (2/9:ℝ) ≤
      (a+d)*(a+e)*(a+f)+(b+d)*(b+e)*(b+f)+(c+d)*(c+e)*(c+f) +
      (a+d)*(b+d)*(c+d)+(a+e)*(b+e)*(c+e)+(a+f)*(b+f)*(c+f) := by
  have h₁ := cubicTriple a b c ha hb hc
  have h₂ := cubicTriple d e f hd he hf
  have h₃ : 0 ≤ a^2+b^2+c^2-(a+b+c)^2/3 := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]
  have h₄ : 0 ≤ d^2+e^2+f^2-(d+e+f)^2/3 := by
    nlinarith [sq_nonneg (d-e),sq_nonneg (e-f),sq_nonneg (d-f)]
  have h₅ := mul_nonneg (show 0 ≤ d+e+f by positivity) h₃
  have h₆ := mul_nonneg (show 0 ≤ a+b+c by positivity) h₄
  have h7 : (2/9:ℝ)*((a+b+c)+(d+e+f))^3 = 2/9 := by rw [hs]; norm_num
  nlinarith only [h₁,h₂,h₅,h₆,h7]

private theorem permThreeFormula (M : Fin 3 → Fin 3 → ℝ) :
    (∑ σ : Equiv.Perm (Fin 3), ∏ i : Fin 3, M i (σ i)) = M 0 0*M 1 1*M 2 2+(M 0 1*M 1 2*M 2 0+(M 0 2*M 1 0*M 2 1+(M 0 0*M 1 2*M 2 1+(M 0 1*M 1 0*M 2 2+(M 0 2*M 1 1*M 2 0))))) := by
  let p0 : Equiv.Perm (Fin 3) := Equiv.refl _
  let p1 : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
  let p2 : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  let p3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let p4 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let p5 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {p0,p1,p2,p3,p4,p5} := by decide +revert
  rw [h, Finset.sum_insert (show p0 ∉ ({p1,p2,p3,p4,p5} : Finset (Equiv.Perm (Fin 3))) by decide +revert),
    Finset.sum_insert (show p1 ∉ ({p2,p3,p4,p5} : Finset (Equiv.Perm (Fin 3))) by decide +revert),
    Finset.sum_insert (show p2 ∉ ({p3,p4,p5} : Finset (Equiv.Perm (Fin 3))) by decide +revert),
    Finset.sum_insert (show p3 ∉ ({p4,p5} : Finset (Equiv.Perm (Fin 3))) by decide +revert),
    Finset.sum_pair (show p4 ≠ p5 by decide +revert)]
  simp only [Fin.prod_univ_three]
  rfl

theorem target_bound : Vdw3x3DoublyStochasticPermFloorBound (2/9) := by
  intro M hnonneg hr hc
  have r0 := hr 0
  have r1 := hr 1
  have r2 := hr 2
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  simp only [Fin.sum_univ_three] at r0 r1 r2 c0 c1 c2
  let k := min (M 0 0) (min (M 1 2) (M 2 1))
  let a := M 0 0 - k
  let b := M 1 2 - k
  let c := M 2 1 - k
  let d := k
  let e := M 2 2 - M 0 0 + k
  let f := M 1 1 - M 0 0 + k
  have ha : 0 ≤ a := sub_nonneg.mpr (min_le_left _ _)
  have hb : 0 ≤ b := sub_nonneg.mpr ((min_le_right _ _).trans (min_le_left _ _))
  have hc' : 0 ≤ c := sub_nonneg.mpr ((min_le_right _ _).trans (min_le_right _ _))
  have hd : 0 ≤ d := le_min (hnonneg 0 0) (le_min (hnonneg 1 2) (hnonneg 2 1))
  have h00 : M 0 0 = a+d := by dsimp only [a,b,c,d,e,f]; linarith only [r0,r1,r2,c0,c1,c2]
  have h01 : M 0 1 = b+e := by dsimp only [a,b,c,d,e,f]; linarith only [r0,r1,r2,c0,c1,c2]
  have h02 : M 0 2 = c+f := by dsimp only [a,b,c,d,e,f]; linarith only [r0,r1,r2,c0,c1,c2]
  have h10 : M 1 0 = c+e := by dsimp only [a,b,c,d,e,f]; linarith only [r0,r1,r2,c0,c1,c2]
  have h11 : M 1 1 = a+f := by dsimp only [a,b,c,d,e,f]; linarith only [r0,r1,r2,c0,c1,c2]
  have h12 : M 1 2 = b+d := by dsimp only [a,b,c,d,e,f]; linarith only [r0,r1,r2,c0,c1,c2]
  have h20 : M 2 0 = b+f := by dsimp only [a,b,c,d,e,f]; linarith only [r0,r1,r2,c0,c1,c2]
  have h21 : M 2 1 = c+d := by dsimp only [a,b,c,d,e,f]; linarith only [r0,r1,r2,c0,c1,c2]
  have h22 : M 2 2 = a+e := by dsimp only [a,b,c,d,e,f]; linarith only [r0,r1,r2,c0,c1,c2]
  have hcases : k = M 0 0 ∨ k = M 1 2 ∨ k = M 2 1 := by
    dsimp only [k]
    rcases min_cases (M 0 0) (min (M 1 2) (M 2 1)) with h | h
    · exact Or.inl h.1
    · rcases min_cases (M 1 2) (M 2 1) with hh | hh
      · exact Or.inr (Or.inl (h.1.trans hh.1))
      · exact Or.inr (Or.inr (h.1.trans hh.1))
  have he : 0 ≤ e := by
    rcases hcases with h | h | h
    · dsimp only [e]; rw [h]; linarith [hnonneg 2 2]
    · have hb0 : b=0 := by dsimp only [b]; rw [h,sub_self]
      linarith [h01,hnonneg 0 1]
    · have hc0 : c=0 := by dsimp only [c]; rw [h,sub_self]
      linarith [h10,hnonneg 1 0]
  have hf : 0 ≤ f := by
    rcases hcases with h | h | h
    · dsimp only [f]; rw [h]; linarith [hnonneg 1 1]
    · have hb0 : b=0 := by dsimp only [b]; rw [h,sub_self]
      linarith [h20,hnonneg 2 0]
    · have hc0 : c=0 := by dsimp only [c]; rw [h,sub_self]
      linarith [h02,hnonneg 0 2]
  have hs : (a+b+c)+(d+e+f)=1 := by linarith only [r0,h00,h01,h02]
  rw [permThreeFormula, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  nlinarith only [gridPermanent a b c d e f ha hb hc' hd he hf hs]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
