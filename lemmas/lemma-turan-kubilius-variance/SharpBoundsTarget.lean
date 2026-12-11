/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-turan-kubilius-variance/ -/

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace CrowdSharp.Lemmas

/-- Exact first-moment identity underlying Turán–Kubilius: ∑_{n ≤ N} ω(n) = ∑_{p ≤ N} ⌊N / p⌋. -/
def turan_kubilius_first_moment_spec : Prop :=
  ∀ N : ℕ,
    (∑ n ∈ Finset.Icc 1 N, n.primeFactors.card) =
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, N / p

private theorem sumOnes {α : Type*} (s : Finset α) : (∑ _ ∈ s, (1:ℕ)) = s.card := by simp

private theorem multiples_card (N p : ℕ) (hp : 0 < p) :
    ((Finset.Icc 1 N).filter (fun n => p ∣ n)).card = N/p := by
  have hset : (Finset.Icc 1 (N/p)).image (fun a => p*a) =
      (Finset.Icc 1 N).filter (fun n => p ∣ n) := by
    ext n
    constructor
    · rintro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha₁,ha₂⟩ := Finset.mem_Icc.mp ha
      have hpos : 0 < p*a := Nat.mul_pos hp ha₁
      have hle : p*a ≤ N := by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp ha₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos,hle⟩,⟨a,rfl⟩⟩
    · intro h
      obtain ⟨hn,⟨a,rfl⟩⟩ := Finset.mem_filter.mp h
      obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
      have ha₁ : 1 ≤ a := by
        by_contra! ha
        have he : a=0 := by omega
        simp [he] at hn₁
      have ha₂ : a ≤ N/p := (Nat.le_div_iff_mul_le hp).2 (by simpa only [Nat.mul_comm] using hn₂)
      exact Finset.mem_image.mpr ⟨a,Finset.mem_Icc.mpr ⟨ha₁,ha₂⟩,rfl⟩
  rw [← hset,Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hp h)]
  simp only [Nat.card_Icc,Nat.add_sub_cancel]

theorem target_lemma : turan_kubilius_first_moment_spec := by
  intro N
  let S := (Finset.Icc 1 N).filter Nat.Prime
  have factors (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      n.primeFactors = S.filter (fun p => p ∣ n) := by
    obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    ext p
    constructor
    · intro he
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp he
      have hpN := (Nat.le_of_dvd hn₁ hd).trans hn₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le,hpN⟩,hp⟩,hd⟩
    · intro he
      obtain ⟨hs,hd⟩ := Finset.mem_filter.mp he
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hs).2,hd,hn0⟩
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ S, if p ∣ n then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [factors n hn,← sumOnes,Finset.sum_filter]
    _ = ∑ p ∈ S, ∑ n ∈ Finset.Icc 1 N, if p ∣ n then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.sum_filter,sumOnes]
      exact multiples_card N p ((Finset.mem_filter.mp hp).2.pos)

#print axioms target_lemma

end CrowdSharp.Lemmas
