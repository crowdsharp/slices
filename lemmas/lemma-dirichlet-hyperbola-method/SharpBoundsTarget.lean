/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-dirichlet-hyperbola-method/ -/

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

open Finset

private theorem sum_up_to (N u : ℕ) (hu : u ≤ N) (f : ℕ → ℝ) :
    ∑ a ∈ Icc 1 u, f a = ∑ a ∈ Icc 1 N, if a ≤ u then f a else 0 := by
  rw [← sum_filter]
  congr 1
  ext a
  simp only [mem_filter, mem_Icc]
  omega

private theorem strip (N u : ℕ) (hu : u ≤ N) (f g : ℕ → ℝ) :
    (∑ a ∈ Icc 1 u, f a * ∑ b ∈ Icc 1 (N / a), g b) =
    ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, if a ≤ u ∧ a*b ≤ N then f a * g b else 0 := by
  rw [sum_up_to N u hu]
  apply sum_congr rfl
  intro a ha
  rw [sum_up_to N (N/a) (Nat.div_le_self ..), mul_sum]
  by_cases h : a ≤ u
  · simp only [h, true_and, ite_true]
    apply sum_congr rfl
    intro b _
    by_cases hb : b ≤ N / a
    · have hmul := (Nat.le_div_iff_mul_le (mem_Icc.mp ha).1).1 hb
      simp [hb, Nat.mul_comm a b, hmul]
    · have hmul : ¬ a*b ≤ N := fun hh => hb ((Nat.le_div_iff_mul_le (mem_Icc.mp ha).1).2 (Nat.mul_comm a b ▸ hh))
      simp [hb, hmul]
  · simp [h]

private theorem full_strip (N : ℕ) (f g : ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f d * g (n/d)) =
    ∑ a ∈ Icc 1 N, f a * ∑ b ∈ Icc 1 (N/a), g b := by
  let F (v : ℕ → ℝ) : ArithmeticFunction ℝ := ⟨fun i => if i = 0 then 0 else v i, by simp⟩
  have hF (v : ℕ → ℝ) {i : ℕ} (hi : i ≠ 0) : F v i = v i := by simp [F, hi]
  have hI (m : ℕ) : Ioc 0 m = Icc 1 m := by ext; simp; omega
  have eqn := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum (F f) (F g) N
  simp only [hI] at eqn
  refine Eq.trans ?_ (eqn.trans ?_)
  · apply sum_congr rfl
    intro n hn
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => F f a * F g b)]
    apply sum_congr rfl
    intro d hd
    have hdv := Nat.dvd_of_mem_divisors hd
    have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
    rw [hF _ (Nat.pos_of_mem_divisors hd).ne', hF _ (by
      intro hz
      have hh := Nat.div_mul_cancel hdv
      exact hn0 (by simpa [hz] using hh.symm))]
  · apply sum_congr rfl
    intro a ha
    rw [hF _ (by have := (mem_Icc.mp ha).1; omega)]
    congr 1
    apply sum_congr rfl
    intro b hb
    exact hF _ (by have := (mem_Icc.mp hb).1; omega)


/-- Exact finite Dirichlet hyperbola identity for any two arithmetic functions f, g and split 1 ≤ y ≤ N. -/
def dirichlet_hyperbola_spec : Prop :=
  ∀ (f g : ℕ → ℝ) (N y : ℕ),
    1 ≤ y → y ≤ N →
    (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d * g (n / d)) =
      (∑ a ∈ Finset.Icc 1 y, f a * (∑ b ∈ Finset.Icc 1 (N / a), g b)) +
      (∑ b ∈ Finset.Icc 1 (N / y), g b * (∑ a ∈ Finset.Icc 1 (N / b), f a)) -
      (∑ a ∈ Finset.Icc 1 y, f a) * (∑ b ∈ Finset.Icc 1 (N / y), g b)

theorem target_lemma : dirichlet_hyperbola_spec := by
  intro f g N y hy hyN
  have hD := Nat.div_le_self N y
  rw [full_strip, strip N N le_rfl, strip N y hyN, strip N (N/y) hD]
  rw [Finset.sum_comm (f := fun b a => if b ≤ N/y ∧ b*a ≤ N then g b * f a else 0)]
  have rect : (∑ a ∈ Finset.Icc 1 y, f a) * (∑ b ∈ Finset.Icc 1 (N/y), g b) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        if a ≤ y ∧ b ≤ N/y then f a * g b else 0 := by
    rw [sum_up_to N y hyN, sum_up_to N (N/y) hD, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases ha : a ≤ y <;> by_cases hb : b ≤ N/y <;> simp [ha, hb]
  rw [rect, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  have hab : a ≤ y → b ≤ N/y → a*b ≤ N := fun h k =>
    (Nat.mul_le_mul h k).trans (Nat.mul_div_le N y)
  have cover : a*b ≤ N → a ≤ y ∨ b ≤ N/y := by
    intro h
    by_cases k : a ≤ y
    · exact Or.inl k
    · exact Or.inr ((Nat.le_div_iff_mul_le hy).2 (by
        rw [Nat.mul_comm]; exact (Nat.mul_le_mul_right b (by omega : y ≤ a)).trans h))
  have haN := (Finset.mem_Icc.mp ha).2
  by_cases h : a*b ≤ N <;> by_cases k : a ≤ y <;> by_cases l : b ≤ N/y <;>
    simp [haN, Nat.mul_comm b a, mul_comm (g b) (f a), h, k, l] <;> grind

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
