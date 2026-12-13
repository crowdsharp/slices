/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-shamir-secret-sharing-perfect`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-shamir-secret-sharing-perfect/ (exclude .lake/) -/

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Vandermonde

/- @donor: finite-field-polynomial-share-fibers | Injective Vandermonde evaluation and singleton affine share fibers at distinct nonzero points -/
section CrowdSharpDonor

namespace ShareEvaluation

theorem coefficient_injective {K : Type*} [Field K] {m : ℕ} (x : Fin m → K)
    (hx : Function.Injective x) :
    Function.Injective (fun (a : Fin m → K) (i : Fin m) => ∑ k, a k * x i ^ k.val) := by
  have hv := Matrix.mulVec_injective_of_det_ne_zero ((Matrix.det_vandermonde_ne_zero_iff).2 hx)
  intro a b h
  apply hv
  funext i
  simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde, mul_comm] using congrFun h i

theorem affine_fiber_card {K : Type*} [Field K] [Fintype K] [DecidableEq K] {m : ℕ}
    (x y : Fin m → K) (s : K) (h0 : ∀ i, x i ≠ 0) (hx : Function.Injective x) :
    (Finset.univ.filter (fun a : Fin m → K =>
      ∀ i, s + (∑ k, a k * x i ^ (k.val + 1)) = y i)).card = 1 := by
  let share (a : Fin m → K) (i : Fin m) := s + (∑ k, a k * x i ^ (k.val + 1))
  have hout (a : Fin m → K) (i : Fin m) :
      share a i = s + (∑ k, a k * x i ^ k.val) * x i := by
    simp [share, pow_succ, Finset.sum_mul, mul_assoc]
  have hinj : Function.Injective share := by
    intro a b h
    apply coefficient_injective x hx
    funext i
    have hi := congrFun h i
    rw [hout, hout] at hi
    exact mul_right_cancel₀ (h0 i) (add_left_cancel hi)
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hinj y
  have hsingleton : Finset.univ.filter (fun b : Fin m → K =>
      ∀ i, s + (∑ k, b k * x i ^ (k.val + 1)) = y i) = {a} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hb
      exact hinj ((funext hb : share b = y).trans ha.symm)
    · rintro rfl i
      exact congrFun ha i
  simp [hsingleton]

example (x y : Fin 1 → ZMod 2) (s : ZMod 2) (h : ∀ i, x i ≠ 0) :
    (Finset.univ.filter (fun a : Fin 1 → ZMod 2 =>
      ∀ i, s + (∑ k, a k * x i ^ (k.val + 1)) = y i)).card = 1 :=
  affine_fiber_card x y s h (fun _ _ _ => Subsingleton.elim _ _)

end ShareEvaluation

end CrowdSharpDonor
/- @end_donor -/


namespace SharpBounds

/-- Grand Problem Specification — Shamir (t, n)-Threshold Secret Sharing Perfect Secrecy & Unique Reconstruction (`summit-shamir-secret-sharing-perfect`):
    Decomposed into degree-(< t) polynomial interpolation uniqueness + (t − 1)-point Vandermonde bijection over ZMod p: 0 leakage below t shares.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-shamir-secret-sharing-perfect/`. -/
def target_conjecture : Prop :=
  ∀ (p t : ℕ) [Fact (Nat.Prime p)],
    (ht : 1 ≤ t) →
    (∀ (c₁ c₂ : Fin t → ZMod p) (x : Fin t → ZMod p),
      Function.Injective x →
      (∀ i : Fin t, (∑ k : Fin t, c₁ k * (x i) ^ k.val) = (∑ k : Fin t, c₂ k * (x i) ^ k.val)) →
      c₁ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one ht⟩ = c₂ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one ht⟩) ∧
    (∀ (x : Fin (t - 1) → ZMod p) (y : Fin (t - 1) → ZMod p) (s₀ s₁ : ZMod p),
      (∀ i : Fin (t - 1), x i ≠ 0) →
      Function.Injective x →
      ((Finset.univ.filter (fun a : (Fin (t - 1) → ZMod p) =>
        ∀ i : Fin (t - 1), s₀ + (∑ k : Fin (t - 1), a k * (x i) ^ (k.val + 1)) = y i)).card) =
      ((Finset.univ.filter (fun a : (Fin (t - 1) → ZMod p) =>
        ∀ i : Fin (t - 1), s₁ + (∑ k : Fin (t - 1), a k * (x i) ^ (k.val + 1)) = y i)).card))

theorem target_theorem : target_conjecture := by
  intro p t _ ht
  constructor
  · intro c₁ c₂ x hx h
    exact congrFun (ShareEvaluation.coefficient_injective x hx (funext h)) _
  · intro x y s₀ s₁ h0 hx
    rw [ShareEvaluation.affine_fiber_card x y s₀ h0 hx,
      ShareEvaluation.affine_fiber_card x y s₁ h0 hx]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
