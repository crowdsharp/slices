/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-berlekamp-welch-reed-solomon-decoding`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-berlekamp-welch-reed-solomon-decoding/ (exclude .lake/) -/

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Berlekamp–Welch Error-Locator Polynomial Unique Reed–Solomon Decoding Theorem (`summit-berlekamp-welch-reed-solomon-decoding`):
    For n distinct evaluation nodes x₁..x_n ∈ ℝ, a message polynomial P of degree < k, and a corrupted received vector y differing from P(x_i) in at most e < (n − k + 1)/2 positions, ANY non-zero pair (E, Q) with deg(E) ≤ e, deg(Q) < k + e, and Q(x_i) = y_i E(x_i) satisfies Q = P · E — recovering P = Q / E uniquely by linear algebra!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-berlekamp-welch-reed-solomon-decoding/`. -/
def target_conjecture : Prop :=
  ∀ (n k e : ℕ) (x y : Fin n → ℝ) (P E Q : Polynomial ℝ),
    1 ≤ k → 2 * e + k ≤ n →
    Function.Injective x →
    P.natDegree < k → E ≠ 0 → E.natDegree ≤ e → (Q = 0 ∨ Q.natDegree < k + e) →
    (Finset.univ.filter (fun i : Fin n => y i ≠ P.eval (x i))).card ≤ e →
    (∀ i : Fin n, Q.eval (x i) = (y i) * (E.eval (x i))) →
    Q = P * E

theorem target_theorem : target_conjecture := by
  intro n k e x y P E Q hk hdeg hx hp hE he hQ herrors hvalues
  classical
  let A := Finset.univ.filter (fun i : Fin n => y i = P.eval (x i))
  let B := Finset.univ.filter (fun i : Fin n => y i ≠ P.eval (x i))
  have hcard : A.card + B.card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => y i = P.eval (x i))
    simpa only [Finset.card_univ, Fintype.card_fin, A, B] using h
  have hb : B.card ≤ e := herrors
  have hPE : (P*E).natDegree < k+e := by
    have h := Polynomial.natDegree_mul_le (p := P) (q := E)
    omega
  have hQ' : Q.natDegree < k+e := by
    rcases hQ with rfl | h
    · simp
      omega
    · exact h
  have hsub := Polynomial.natDegree_sub_le Q (P*E)
  have hQPE : Q-P*E = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (f := fun i : {i // i ∈ A} => x i.val) _
      (fun a b h => Subtype.ext (hx h))
    · intro i
      have hi := (Finset.mem_filter.mp i.property).2
      rw [Polynomial.eval_sub, Polynomial.eval_mul, hvalues, hi, sub_self]
    · rw [Fintype.card_coe]
      omega
  exact sub_eq_zero.mp hQPE

#print axioms target_theorem

end SharpBounds
