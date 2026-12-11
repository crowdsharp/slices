/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-welch-equiangular-frame-coherence`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-welch-equiangular-frame-coherence/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Welch Unit-Norm Frame Coherence Lower Bound & Equiangular Tight Frame Optimality Theorem (`summit-welch-equiangular-frame-coherence`):
    For any N ≥ d unit vectors v₁..v_N ∈ ℝ^d, the Frobenius Gram-norm inequality ∑_{i,j} ⟨v_i, v_j⟩² ≥ N² / d forces max_{i ≠ j} |⟨v_i, v_j⟩| ≥ √((N − d)/(d(N − 1))).
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-welch-equiangular-frame-coherence/`. -/
def target_conjecture : Prop :=
  ∀ (d N : ℕ) (v : Fin N → Fin d → ℝ),
    1 ≤ d → d < N →
    (∀ i : Fin N, ∑ a : Fin d, (v i a) ^ 2 = 1) →
    ∃ (i j : Fin N), i ≠ j ∧
      (((N : ℝ) - (d : ℝ)) / ((d : ℝ) * ((N : ℝ) - 1))) ≤ (∑ a : Fin d, v i a * v j a) ^ 2

/- Reuses the CrowdSharp Gram Frobenius and off-diagonal lemmas by ChubbyChaCha. -/
private def lemma_welch_gram_frobenius_lower_spec : Prop :=
  ∀ (d N : ℕ) (v : Fin N → Fin d → ℝ),
    1 ≤ d →
    (∀ i : Fin N, ∑ a : Fin d, (v i a) ^ 2 = 1) →
    (((N : ℝ) ^ 2) / (d : ℝ)) ≤
      ∑ i : Fin N, ∑ j : Fin N, (∑ a : Fin d, v i a * v j a) ^ 2

private theorem gramLower : lemma_welch_gram_frobenius_lower_spec := by
  classical
  intro d M v hd hv
  let A : Matrix (Fin M) (Fin d) ℝ := Matrix.of v
  let S := A.transpose * A
  let G := A * A.transpose
  have symG (i j : Fin M) : G i j = G j i := by simp [G,Matrix.mul_apply,mul_comm]
  have symS (i j : Fin d) : S i j = S j i := by simp [S,Matrix.mul_apply,mul_comm]
  have tr : ∑ k, S k k = (M:ℝ) := by
    change S.trace = _
    rw [show S.trace = G.trace from Matrix.trace_mul_comm _ _]
    have diag (i : Fin M) : G i i = 1 := by simpa [G,A,Matrix.mul_apply,sq] using hv i
    simp [Matrix.trace, Matrix.diag, diag]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun k => S k k)
  rw [tr] at hcs
  simp only [Finset.card_univ,Fintype.card_fin] at hcs
  have diagLe : ∑ k, S k k ^ 2 ≤ (S*S).trace := by
    apply Finset.sum_le_sum
    intro k _
    change S k k ^ 2 ≤ ∑ j, S k j * S j k
    have each (j : Fin d) : S k j * S j k = S k j ^ 2 := by rw [← symS k j, sq]
    simp_rw [each]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (S k i)) (Finset.mem_univ k)
  have swap : (S*S).trace = (G*G).trace := by
    dsimp [S,G]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm A.transpose]
    simp only [Matrix.mul_assoc]
  rw [swap] at diagLe
  have geom : (G*G).trace = ∑ i, ∑ j, (∑ k, v i k*v j k)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    change (∑ j, G i j * G j i) = _
    apply Finset.sum_congr rfl
    intro j _
    rw [← symG i j, ← sq]
    rfl
  rw [geom] at diagLe
  apply (div_le_iff₀ (by exact_mod_cast (show 0 < d by omega))).2
  simpa [mul_comm] using hcs.trans (mul_le_mul_of_nonneg_left diagLe (Nat.cast_nonneg d))

private def lemma_welch_offdiag_extraction_spec : Prop :=
  ∀ (d N : ℕ) (G2 : Fin N → Fin N → ℝ),
    1 ≤ d → d < N →
    (∀ i : Fin N, G2 i i = 1) →
    (((N : ℝ) ^ 2) / (d : ℝ) ≤ ∑ i : Fin N, ∑ j : Fin N, G2 i j) →
    ∃ (i j : Fin N), i ≠ j ∧ (((N : ℝ) - (d : ℝ)) / ((d : ℝ) * ((N : ℝ) - 1))) ≤ G2 i j

private theorem extractOffDiagonal : lemma_welch_offdiag_extraction_spec := by
  classical
  intro d N F hd hN diag bound
  have nd : (d:ℝ) < N := by exact_mod_cast hN
  have dp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have np : 1<(N:ℝ) := by exact_mod_cast (show 1<N by omega)
  let q : ℝ := ((N:ℝ)-d)/(d*((N:ℝ)-1))
  by_contra! fail
  have row (i : Fin N) : ∑ j, F i j < 1+((N:ℝ)-1)*q := by
    let t := (Finset.univ : Finset (Fin N)).erase i
    have hcard : (t.card:ℝ) = (N:ℝ)-1 := by
      simp [t,Finset.card_erase_of_mem,Nat.cast_sub (by omega : 1 ≤ N)]
    have ne : t.Nonempty := Finset.card_pos.mp (by exact_mod_cast (show (0:ℝ)<t.card by linarith))
    have hh : (∑ j∈t,F i j) < ∑ _j∈t,q :=
      Finset.sum_lt_sum_of_nonempty ne (fun j hj => fail i j (Finset.ne_of_mem_erase hj).symm)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),diag]
    simpa [Finset.sum_const,nsmul_eq_mul,t,Nat.cast_sub (by omega : 1 ≤ N)] using add_lt_add_left hh 1
  have un : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  have total := Finset.sum_lt_sum_of_nonempty un (fun i _ => row i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  have eq : (N:ℝ)*(1+(N-1)*q)=N^2/d := by
    dsimp [q]
    field_simp [ne_of_gt dp,ne_of_gt (sub_pos.mpr np)]
    <;> ring
  linarith

theorem target_theorem : target_conjecture := by
  intro d N v hd hN hv
  let G (i j : Fin N) := (∑ a : Fin d, v i a * v j a)^2
  have hdiag (i : Fin N) : G i i = 1 := by
    simp [G, ← pow_two, hv i]
  exact extractOffDiagonal d N G hd hN hdiag (gramLower d N v hd hv)

#print axioms target_theorem

end SharpBounds
