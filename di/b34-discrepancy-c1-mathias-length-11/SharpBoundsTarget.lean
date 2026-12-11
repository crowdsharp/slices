/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b34-discrepancy-c1-mathias-length-11/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Exact Erdős Discrepancy Horizon L(1) = 11: Longest ±1 Sequence With All Homogeneous Sums |∑_{j≤k} f(jd)| ≤ 1 (`max {L : exists f : [1..L] -> {-1, +1}, forall kd <= L, |sum_{j=1}^k f(j*d)| <= 1} = C = 11`). -/
def target_pred (C : ℝ) : Prop :=
  (∃ f : ℕ → ℤ, (∀ n ∈ Finset.Icc 1 11, f n = 1 ∨ f n = -1) ∧ (∀ d ∈ Finset.Icc 1 11, ∀ k ∈ Finset.Icc 1 11, k * d ≤ 11 → |(Finset.Icc 1 k).sum (fun j => f (j * d))| ≤ 1) ∧ (11 : ℝ) ≤ C) ∧ (∀ L : ℕ, C < (L : ℝ) → L ≤ 12 → ¬ (∃ f : ℕ → ℤ, (∀ n ∈ Finset.Icc 1 L, f n = 1 ∨ f n = -1) ∧ ∀ d ∈ Finset.Icc 1 L, ∀ k ∈ Finset.Icc 1 L, k * d ≤ L → |(Finset.Icc 1 k).sum (fun j => f (j * d))| ≤ 1))

private def sign11 (n : ℕ) : ℤ :=
  ([0, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1] : List ℤ)[n]?.getD 1

private theorem sign11_values (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 11) :
    sign11 n = 1 ∨ sign11 n = -1 := by
  have hfin : ∀ i : Fin 12, 1 ≤ i.val → sign11 i.val = 1 ∨ sign11 i.val = -1 := by
    decide +kernel
  exact hfin ⟨n, by omega⟩ hn

private theorem sign11_bound (d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) (hb : m * d ≤ 11) :
    |∑ k ∈ Finset.Icc 1 m, sign11 (k * d)| ≤ 1 := by
  have hfin : ∀ d m : Fin 12, 1 ≤ d.val → 1 ≤ m.val → m.val * d.val ≤ 11 →
      |∑ k ∈ Finset.Icc 1 m.val, sign11 (k * d.val)| ≤ 1 := by
    decide +kernel
  have hd' : d < 12 := by
    have h := Nat.mul_le_mul_right d hm
    simp only [Nat.one_mul] at h
    omega
  have hm' : m < 12 := by
    have h := Nat.mul_le_mul_left m hd
    simp only [Nat.mul_one] at h
    omega
  exact hfin ⟨d, hd'⟩ ⟨m, hm'⟩ hd hm hb

private theorem discrepancy_one_contradiction (f : ℕ → ℤ)
    (hs : ∀ n, 1 ≤ n → n ≤ 12 → f n = 1 ∨ f n = -1)
    (hd : ∀ d m : ℕ, 1 ≤ d → 1 ≤ m → m * d ≤ 12 →
      |∑ k ∈ Finset.Icc 1 m, f (k * d)| ≤ 1) : False := by
  have even_zero (d m : ℕ) (hd₀ : 1 ≤ d) (hm₀ : 1 ≤ m)
      (hm : m * d ≤ 12) (he : m % 2 = 0) : (∑ k ∈ Finset.Icc 1 m, f (k * d)) = 0 := by
    have parity (t : ℕ) (ht : t ≤ m) :
        (∑ k ∈ Finset.Icc 1 t, f (k * d)) % 2 = (t : ℤ) % 2 := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_Icc_succ_top (by omega), Int.add_emod, ih (by omega), Nat.cast_succ]
        have hpos : 1 ≤ (t + 1) * d := Nat.succ_le_iff.mpr (Nat.mul_pos (by omega) (by omega))
        have htop := (Nat.mul_le_mul_right d ht).trans hm
        rcases hs ((t + 1) * d) hpos htop with hp | hp <;> rw [hp] <;> omega
    have hp := parity m le_rfl
    have he' : (m : ℤ) % 2 = 0 := by exact_mod_cast he
    have habs := abs_le.mp (hd d m hd₀ hm₀ hm)
    omega
  have i2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide +kernel
  have i4 : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide +kernel
  have i6 : Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide +kernel
  have i8 : Finset.Icc 1 8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by decide +kernel
  have i10 : Finset.Icc 1 10 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ) := by decide +kernel
  have h₁ := even_zero 1 2 (by decide) (by decide) (by decide) (by decide)
  have h₂ := even_zero 2 2 (by decide) (by decide) (by decide) (by decide)
  have h₃ := even_zero 3 2 (by decide) (by decide) (by decide) (by decide)
  have h₄ := even_zero 6 2 (by decide) (by decide) (by decide) (by decide)
  have h₅ := even_zero 1 4 (by decide) (by decide) (by decide) (by decide)
  have h₆ := even_zero 2 4 (by decide) (by decide) (by decide) (by decide)
  have h₇ := even_zero 3 4 (by decide) (by decide) (by decide) (by decide)
  have h₈ := even_zero 2 6 (by decide) (by decide) (by decide) (by decide)
  have h₉ := even_zero 1 8 (by decide) (by decide) (by decide) (by decide)
  have h₁₀ := even_zero 1 10 (by decide) (by decide) (by decide) (by decide)
  norm_num [i2, i4, i6, i8, i10, Finset.sum_insert] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  have hf := hs 1 (by decide) (by decide)
  rcases hf with hf | hf <;> omega

private theorem discrepancy_one_fails (f : ℕ → ℤ)
    (hs : ∀ n, 1 ≤ n → n ≤ 12 → f n = 1 ∨ f n = -1) :
    ∃ d m : ℕ, 1 ≤ d ∧ 1 ≤ m ∧ m * d ≤ 12 ∧
      2 ≤ |∑ k ∈ Finset.Icc 1 m, f (k * d)| := by
  by_contra! h
  apply discrepancy_one_contradiction f hs
  intro d m hd hm hdm
  have hh := h d m hd hm hdm
  omega

theorem target_bound : target_pred 11 := by
  constructor
  · refine ⟨sign11, ?_, ?_, by norm_num⟩
    · intro n hn
      exact sign11_values n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
    · intro d hd m hm hb
      exact sign11_bound d m (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hm).1 hb
  · intro L hC hL hex
    have h12 : L = 12 := by
      have h' : 11 < L := by exact_mod_cast hC
      omega
    subst L
    obtain ⟨f,hf,hb⟩ := hex
    apply discrepancy_one_contradiction f
    · exact fun n hn hn' => hf n (Finset.mem_Icc.mpr ⟨hn, hn'⟩)
    · intro d m hd hm hdm
      have hd' : d ≤ 12 := by
        have h := Nat.mul_le_mul_right d hm
        simp only [Nat.one_mul] at h
        omega
      have hm' : m ≤ 12 := by
        have h := Nat.mul_le_mul_left m hd
        simp only [Nat.mul_one] at h
        omega
      exact hb d (Finset.mem_Icc.mpr ⟨hd, hd'⟩) m (Finset.mem_Icc.mpr ⟨hm, hm'⟩) hdm

#print axioms target_bound

end SharpBounds
