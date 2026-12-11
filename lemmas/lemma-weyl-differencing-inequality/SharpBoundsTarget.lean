import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-weyl-differencing-inequality/ -/



namespace CrowdSharp.Lemmas

/-- Base Weyl squaring step (k = 2): |∑_{n=1}^N e(f(n))|² ≤ N + 2 ∑_{h=1}^{N-1} |∑_{n=1}^{N-h} e(f(n+h)-f(n))|. -/
def weyl_differencing_step_spec : Prop :=
  ∀ (f : ℕ → ℝ) (N : ℕ), 1 ≤ N →
    ‖∑ n ∈ Finset.Icc 1 N, Complex.exp (2 * Real.pi * Complex.I * (f n : ℂ))‖ ^ 2 ≤
      (N : ℝ) +
      2 * ∑ h ∈ Finset.Icc 1 (N - 1),
        ‖∑ n ∈ Finset.Icc 1 (N - h),
          Complex.exp (2 * Real.pi * Complex.I * ((f (n + h) - f n : ℝ) : ℂ))‖

theorem target_lemma : weyl_differencing_step_spec := by
  classical
  intro f N hN
  let a (n : ℕ) := Complex.exp (2 * Real.pi * Complex.I * (f n : ℂ))
  let b (i j : ℕ) := a i * starRingEnd ℂ (a j)
  have ha (i : ℕ) : ‖a i‖ = 1 := by
    unfold a
    convert Complex.norm_exp_ofReal_mul_I (2 * Real.pi * f i) using 2
    push_cast
    ring
  have hb (i j : ℕ) : b i j =
      Complex.exp (2 * Real.pi * Complex.I * ((f i - f j : ℝ) : ℂ)) := by
    unfold b a
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
    ring
  have hexpansion (m : ℕ) :
      ‖∑ i ∈ Finset.Icc 1 m, a i‖ ^ 2 =
        (m : ℝ) + 2 * ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 (i - 1), (b i j).re := by
    induction m with
    | zero =>
        simp only [Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty,
          norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Nat.cast_zero, mul_zero, add_zero]
    | succ m ih =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ m.zero_le) a,
          Finset.sum_Icc_succ_top (Nat.succ_le_succ m.zero_le), Nat.add_sub_cancel, Nat.cast_succ]
        rw [add_comm (∑ i ∈ Finset.Icc 1 m, a i), Complex.sq_norm, Complex.normSq_add,
          ← Complex.sq_norm, ← Complex.sq_norm, ha, ih]
        have hre : (a (m + 1) * starRingEnd ℂ (∑ j ∈ Finset.Icc 1 m, a j)).re =
            ∑ j ∈ Finset.Icc 1 m, (b (m + 1) j).re := by
          rw [map_sum, Finset.mul_sum]
          exact map_sum Complex.reAddGroupHom _ _
        rw [hre]
        ring
  have hshift :
      (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (i - 1), (b i j).re) =
        ∑ h ∈ Finset.Icc 1 (N - 1), ∑ j ∈ Finset.Icc 1 (N - h), (b (j + h) j).re := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x ↦ ⟨x.1 - x.2, x.2⟩) (fun x ↦ ⟨x.2 + x.1, x.2⟩)
      ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Finset.mem_sigma, Finset.mem_Icc, Sigma.forall]
    · omega
    · omega
    · intro i j hj
      have : j + (i - j) = i := by omega
      rw [this]
    · intro h j _
      rw [Nat.add_sub_cancel_left]
    · intro i j hj
      have : j + (i - j) = i := by omega
      rw [this]
  change ‖∑ n ∈ Finset.Icc 1 N, a n‖ ^ 2 ≤ _
  rw [hexpansion, hshift]
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro h _
  have hre : (∑ j ∈ Finset.Icc 1 (N - h), b (j + h) j).re =
      ∑ j ∈ Finset.Icc 1 (N - h), (b (j + h) j).re :=
    map_sum Complex.reAddGroupHom _ _
  rw [← hre]
  simpa only [hb] using Complex.re_le_norm (∑ j ∈ Finset.Icc 1 (N - h), b (j + h) j)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
