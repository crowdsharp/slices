/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-berlekamp-welch-reed-solomon-decoding`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-berlekamp-welch-reed-solomon-decoding/ (exclude .lake/) -/

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card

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
  classical
  intro n k e x y P E Q hk hn hx hP hE hdegE hQ herrors heval
  by_contra hne
  let R := Q - P * E
  have hR : R ≠ 0 := sub_ne_zero.mpr hne
  have hpe : (P * E).natDegree < k + e :=
    lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
  have hq : Q.natDegree < k + e := by
    rcases hQ with rfl | h
    · simp
      omega
    · exact h
  have hbound : R.natDegree < k + e :=
    lt_of_le_of_lt (Polynomial.natDegree_sub_le ..) (max_lt hq hpe)
  let good := Finset.univ.filter (fun i : Fin n => y i = P.eval (x i))
  have hcount : good.card + (Finset.univ.filter (fun i : Fin n => y i ≠ P.eval (x i))).card = n := by
    simpa [good] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i => y i = P.eval (x i))
  have hsub : good.image x ⊆ R.roots.toFinset := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have h := (Finset.mem_filter.mp hi).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR, Polynomial.IsRoot.def]
    simp [R, Polynomial.eval_sub, Polynomial.eval_mul, heval i, h]
  have hsize : good.card ≤ R.natDegree := by
    rw [← Finset.card_image_of_injective good hx]
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' R))
  omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
