/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b32-bessel-orthogonality-const-1/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Exact discrete Parseval constant `C` (`C = 1` exact) for Fourier sums on `Fin N`. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (N : ℕ) (a : Fin N → ℂ), 1 ≤ N →
    (∑ k : Fin N, ‖∑ n : Fin N, a n * Complex.exp (2 * Real.pi * Complex.I * ((k.1 * n.1 : ℕ) : ℝ) / (N : ℝ))‖ ^ 2) ≤
      C * (N : ℝ) * (∑ n : Fin N, ‖a n‖ ^ 2)

private theorem char_orthogonal {N : ℕ} [NeZero N] (t : ZMod N) :
    (∑ k : ZMod N, ZMod.stdAddChar (t * k)) = if t = 0 then (N : ℂ) else 0 := by
  by_cases ht : t = 0
  · simp [ht, AddChar.map_zero_eq_one]
  · rw [ite_eq_right ht]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N ht)

private theorem char_conj {N : ℕ} [NeZero N] (t : ZMod N) :
    star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  have ht : ‖ZMod.stdAddChar t‖ = 1 := Circle.norm_coe (ZMod.toCircle t)
  have h1 : ZMod.stdAddChar (-t) * ZMod.stdAddChar t = 1 := by
    rw [← ZMod.stdAddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
  have h2 : star (ZMod.stdAddChar t) * ZMod.stdAddChar t = 1 := by
    rw [mul_comm]
    change ZMod.stdAddChar t * (starRingEnd ℂ (ZMod.stdAddChar t)) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ht, one_pow, Complex.ofReal_one]
  exact (eq_inv_of_mul_eq_one_left h2).trans (eq_inv_of_mul_eq_one_left h1).symm

private theorem parseval {N : ℕ} [NeZero N] (a : ZMod N → ℂ) :
    (∑ k : ZMod N, ‖∑ n : ZMod N, a n * ZMod.stdAddChar (k*n)‖ ^ 2) =
      (N : ℝ) * ∑ n : ZMod N, ‖a n‖ ^ 2 := by
  let F : ZMod N → ℂ := fun k => ∑ n, a n * ZMod.stdAddChar (k*n)
  have hterm (k : ZMod N) : F k * star (F k) =
      ∑ i : ZMod N, ∑ j : ZMod N, (a i * star (a j)) * ZMod.stdAddChar ((i-j)*k) := by
    simp only [F, star_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [star_mul, char_conj]
    calc
      _ = (a i * star (a j)) * (ZMod.stdAddChar (k * i) * ZMod.stdAddChar (-(k*j))) := by ring
      _ = _ := by
        rw [← ZMod.stdAddChar.map_add_eq_mul]
        congr 2
        ring
  have hs : (∑ k, F k * star (F k)) = (N : ℂ) * ∑ n : ZMod N, a n * star (a n) := by
    simp only [hterm]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, char_orthogonal, sub_eq_zero]
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have h_sq (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℝ) := by
    simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj z
  simp only [h_sq, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul] at hs
  exact Complex.ofReal_injective hs

theorem target_bound : target_pred 1 := by
  refine ⟨by norm_num, ?_⟩
  intro N a hN
  cases N with
  | zero => omega
  | succ N =>
      let g : ZMod (N+1) → ℂ := a
      have h := parseval g
      have hchar (k n : Fin (N+1)) :
          ZMod.stdAddChar ((show ZMod (N+1) from k) * (show ZMod (N+1) from n)) =
            Complex.exp (2 * Real.pi * Complex.I * ((k.val * n.val : ℕ) : ℝ) / (N + 1 : ℝ)) := by
        have hk : (k.val : ZMod (N+1)) = k := ZMod.natCast_zmod_val (n := N+1) k
        have hn : (n.val : ZMod (N+1)) = n := ZMod.natCast_zmod_val (n := N+1) n
        have hmul : ((k.val * n.val : ℕ) : ZMod (N+1)) =
            (show ZMod (N+1) from k) * (show ZMod (N+1) from n) := by
          rw [Nat.cast_mul, hk, hn]
        rw [← hmul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
        push_cast
        rfl
      change (∑ k : Fin (N+1), ‖∑ n : Fin (N+1), a n *
        ZMod.stdAddChar ((show ZMod (N+1) from k) * (show ZMod (N+1) from n))‖ ^ 2) =
          (N + 1 : ℕ) * (∑ n : Fin (N+1), ‖a n‖ ^ 2) at h
      simpa only [hchar, Nat.cast_succ, one_mul] using h.le

#print axioms target_bound

end SharpBounds
