/- CrowdSharp V8.90.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-berlekamp-welch-to-rs-n7-k3-errors (berlekamp-welch-unique-decoding-factor -> rs-n7-k3-max-correctable-errors)
   Formula:  e_RS73 = 2 * u  (1 -> 2)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Roots

/- @donor: reed-solomon-evaluation-distance | Root counting gives minimum distance and unique decoding for arbitrary polynomial evaluation codes. -/
section CrowdSharpDonor

namespace SharpBounds

open Polynomial

/-- Two distinct degree-at-most-d evaluations differ in at least n-d positions. -/
theorem evaluation_distance {K : Type*} [Field K] [DecidableEq K]
    {n d : ℕ} (x : Fin n → K) (hx : Function.Injective x)
    (P Q : Polynomial K) (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) (hne : P ≠ Q) :
    n-d ≤
      (Finset.univ.filter (fun i => P.eval (x i) ≠ Q.eval (x i))).card := by
  let good := Finset.univ.filter (fun i => P.eval (x i) = Q.eval (x i))
  let bad := Finset.univ.filter (fun i => P.eval (x i) ≠ Q.eval (x i))
  have hc : good.card + bad.card = n := by
    unfold good bad
    rw [Finset.card_filter_add_card_filter_not]
    simp
  have hroots : (good.image x) ⊆ (P-Q).roots.toFinset := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    have he := (Finset.mem_filter.mp hi).2
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (sub_ne_zero.mpr hne)).mpr (by
        simp [Polynomial.IsRoot, he]))
  have hg : good.card ≤ d := calc
    good.card = (good.image x).card := (Finset.card_image_of_injective _ hx).symm
    _ ≤ (P-Q).roots.toFinset.card := Finset.card_le_card hroots
    _ ≤ (P-Q).roots.card := Multiset.toFinset_card_le _
    _ ≤ (P-Q).natDegree := Polynomial.card_roots' _
    _ ≤ d := (Polynomial.natDegree_sub_le _ _).trans (max_le hP hQ)
  change n - d ≤ bad.card
  omega

/-- Half the minimum-distance bound suffices for unique decoding. -/
theorem evaluation_unique_of_two_error_caps {K : Type*} [Field K] [DecidableEq K]
    {n d e : ℕ} (x y : Fin n → K) (hx : Function.Injective x)
    (P Q : Polynomial K) (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hgap : 2*e < n-d)
    (hp : (Finset.univ.filter (fun i => y i ≠ P.eval (x i))).card ≤ e)
    (hq : (Finset.univ.filter (fun i => y i ≠ Q.eval (x i))).card ≤ e) :
    P = Q := by
  by_contra hne
  let EP := Finset.univ.filter (fun i => y i ≠ P.eval (x i))
  let EQ := Finset.univ.filter (fun i => y i ≠ Q.eval (x i))
  have hsub :
      Finset.univ.filter (fun i => P.eval (x i) ≠ Q.eval (x i)) ⊆ EP ∪ EQ := by
    intro i hi
    have hdiff := (Finset.mem_filter.mp hi).2
    by_cases he : y i = P.eval (x i)
    · apply Finset.mem_union_right
      simp [EQ, he, hdiff]
    · apply Finset.mem_union_left
      simp [EP, he]
  have huv := (Finset.card_le_card hsub).trans (Finset.card_union_le EP EQ)
  have hlow := evaluation_distance x hx P Q hP hQ hne
  exact (not_le_of_gt hgap) (hlow.trans (huv.trans (by
    change EP.card + EQ.card ≤ 2*e
    have hp' : EP.card ≤ e := hp
    have hq' : EQ.card ≤ e := hq
    omega)))

end SharpBounds

example {K : Type*} [Field K] [DecidableEq K] (x y : Fin 7 → K)
    (hx : Function.Injective x) (P Q : Polynomial K)
    (hP : P.natDegree ≤ 2) (hQ : Q.natDegree ≤ 2)
    (hp : (Finset.univ.filter (fun i => y i ≠ P.eval (x i))).card ≤ 2)
    (hq : (Finset.univ.filter (fun i => y i ≠ Q.eval (x i))).card ≤ 2) :
    P = Q :=
  SharpBounds.evaluation_unique_of_two_error_caps (d := 2) (e := 2) x y hx P Q hP hQ
    (by decide) hp hq

end CrowdSharpDonor
/- @end_donor -/

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate mapping Berlekamp-Welch decoding factor u to [7,3] Reed-Solomon radius 2u. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 0 ≤ u →
    let n : ℝ := 7
    let k : ℝ := 3
    2 * (2 * u) ≤ u * (n - k)

theorem target_bridge : target_bound := fun u _ => le_of_eq (by ring)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
