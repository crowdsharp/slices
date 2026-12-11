/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cm/b42-cm-discrepancy1-max-length-9/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Maximum Prefix Length N ≤ C of a Completely Multiplicative ±1 Sequence with |∑_{n≤m} f(n)| ≤ 1 (`max{N >= 1 : exists f : N -> {-1, 1} completely mult, forall m <= N, |sum_{n=1..m} f(n)| <= 1} <= C  (11 -> 9)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → (∃ f : ℕ → ℤ, f 1 = 1 ∧ (∀ n ∈ Finset.Icc 1 N, f n = 1 ∨ f n = -1) ∧ (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a * b ≤ N → f (a * b) = f a * f b) ∧ (∀ m ∈ Finset.Icc 1 N, ((Finset.Icc 1 m).sum f).natAbs ≤ 1)) → (N : ℝ) ≤ C

private theorem even_prefix_zero (f : ℕ → ℤ) (m : ℕ)
    (hs : ∀ t, 1 ≤ t → t ≤ m → f t = 1 ∨ f t = -1)
    (hd : |∑ k ∈ Finset.Icc 1 m, f k| ≤ 1) (he : m % 2 = 0) :
    (∑ k ∈ Finset.Icc 1 m, f k) = 0 := by
  have parity (t : ℕ) (ht : t ≤ m) :
      (∑ k ∈ Finset.Icc 1 t, f k) % 2 = (t : ℤ) % 2 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Int.add_emod, ih (by omega), Nat.cast_succ]
      rcases hs (t + 1) (by omega) ht with hp | hp <;> rw [hp] <;> omega
  have hp := parity m le_rfl
  have he' : (m : ℤ) % 2 = 0 := by exact_mod_cast he
  have habs := abs_le.mp hd
  omega

theorem target_bound : target_pred 9 := by
  intro N _ hex
  by_contra! hN
  have hn : 10 ≤ N := by
    have hh : 9 < N := by exact_mod_cast hN
    omega
  obtain ⟨f, hf₁, hs, hm, hp⟩ := hex
  have hEven (m : ℕ) (hm₁ : 1 ≤ m) (hm₁₀ : m ≤ 10) (he : m % 2 = 0) :
      (∑ k ∈ Finset.Icc 1 m, f k) = 0 := by
    apply even_prefix_zero f m _ _ he
    · intro t ht ht'
      exact hs t (Finset.mem_Icc.mpr ⟨ht, ht'.trans (hm₁₀.trans hn)⟩)
    · rw [← Int.natCast_natAbs]
      exact_mod_cast (hp m (Finset.mem_Icc.mpr ⟨hm₁, hm₁₀.trans hn⟩))
  have e2 := hEven 2 (by decide) (by decide) (by decide)
  have e4 := hEven 4 (by decide) (by decide) (by decide)
  have e6 := hEven 6 (by decide) (by decide) (by decide)
  have e8 := hEven 8 (by decide) (by decide) (by decide)
  have e10 := hEven 10 (by decide) (by decide) (by decide)
  have e44 := hm 2 2 (by decide) (by decide) (by omega)
  have e66 := hm 2 3 (by decide) (by decide) (by omega)
  have e99 := hm 3 3 (by decide) (by decide) (by omega)
  have e1010 := hm 2 5 (by decide) (by decide) (by omega)
  norm_num only [Nat.reduceMul] at e44 e66 e99 e1010
  have i2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide +kernel
  have i4 : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide +kernel
  have i6 : Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide +kernel
  have i8 : Finset.Icc 1 8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by decide +kernel
  have i10 : Finset.Icc 1 10 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ) := by decide +kernel
  norm_num [i2, i4, i6, i8, i10, Finset.sum_insert] at e2 e4 e6 e8 e10
  have h2 : f 2 = -1 := by omega
  rw [h2] at e44 e66 e1010
  have h4 : f 4 = 1 := by omega
  have h3 : f 3 = -1 := by omega
  rw [h3] at e66 e99
  have h6 : f 6 = 1 := by omega
  have h5 : f 5 = -1 := by omega
  rw [h5] at e1010
  omega

#print axioms target_bound

end SharpBounds
