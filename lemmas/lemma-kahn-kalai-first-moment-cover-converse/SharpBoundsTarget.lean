import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_kahn_kalai_first_moment_cover_converse/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Kahn–Kalai First-Moment Cover Inequality (∑_{B ∈ 𝒢} p^{|B|} ≤ 1/2 & ℋ ⊆ ↑𝒢 ⟹ Pr_p[S ∈ ↑ℋ] ≤ 1/2) (`lemma-kahn-kalai-first-moment-cover-converse`): Proves the universal first-moment lower bound q(ℱ) ≤ p_c(ℱ): whenever a witness family 𝒢 covers ℋ and has expected count ∑_{B ∈ 𝒢} p^{|B|} ≤ 1/2 under p-biased product measure on {0, 1}ⁿ, the hitting probability of ↑ℋ is at most 1/2. -/
def lemma_kahn_kalai_first_moment_cover_converse_spec : Prop :=
  ∀ (n : ℕ) (H G : Finset (Finset (Fin n))) (p : ℝ),
    0 ≤ p → p ≤ 1 →
    (∀ A ∈ H, ∃ B ∈ G, B ⊆ A) →
    (Finset.univ.filter (fun S : Finset (Fin n) => ∃ A ∈ H, A ⊆ S)).sum
      (fun S => p ^ S.card * (1 - p) ^ (n - S.card)) ≤
      G.sum (fun B => p ^ B.card)

private theorem biased_mass_supersets {n : ℕ} (B : Finset (Fin n)) (p : ℝ) :
    (∑ S : Finset (Fin n), if B ⊆ S then p ^ S.card * (1 - p) ^ (n - S.card) else 0) =
      p ^ B.card := by
  classical
  let g (i : Fin n) : ℝ := if i ∈ B then 0 else 1 - p
  have hprod : (∏ i : Fin n, (p + g i)) = p ^ B.card := by
    calc
      _ = ∏ i : Fin n, (if i ∈ B then p else 1) := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases h : i ∈ B
        · simp only [g, ite_eq_left h, add_zero]
        · simp only [g, ite_eq_right h, add_sub_cancel]
      _ = _ := by
        rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
  rw [← hprod, Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : B ⊆ S
  · rw [ite_eq_left h, Finset.prod_const]
    congr 1
    have hcard : Sᶜ.card = n - S.card := by simp only [Finset.card_compl, Fintype.card_fin]
    rw [← hcard, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    have hnot : i ∉ B := fun hib => (Finset.mem_compl.mp hi) (h hib)
    exact (ite_eq_right hnot).symm
  · rw [ite_eq_right h]
    obtain ⟨i, hiB, hiS⟩ := Finset.not_subset.mp h
    have hz : ∏ j ∈ Sᶜ, g j = 0 := Finset.prod_eq_zero (Finset.mem_compl.mpr hiS) (ite_eq_left hiB)
    rw [hz, mul_zero]

private theorem biased_mass_cover {n : ℕ} (H G : Finset (Finset (Fin n))) (p : ℝ)
    (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hcover : ∀ A ∈ H, ∃ B ∈ G, B ⊆ A) :
    (Finset.univ.filter (fun S : Finset (Fin n) => ∃ A ∈ H, A ⊆ S)).sum
      (fun S => p ^ S.card * (1 - p) ^ (n - S.card)) ≤ G.sum (fun B => p ^ B.card) := by
  classical
  let mass (S : Finset (Fin n)) := p ^ S.card * (1 - p) ^ (n - S.card)
  have hmass (S) : 0 ≤ mass S := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp₁) _)
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ S : Finset (Fin n), ∑ B ∈ G, if B ⊆ S then mass S else 0 := by
      apply Finset.sum_le_sum
      intro S _
      split
      · rename_i hS
        obtain ⟨A, hAH, hAS⟩ := hS
        obtain ⟨B, hBG, hBA⟩ := hcover A hAH
        change mass S ≤ _
        calc
          mass S = (if B ⊆ S then mass S else 0) := (ite_eq_left (hBA.trans hAS)).symm
          _ ≤ ∑ T ∈ G, if T ⊆ S then mass S else 0 := by
            apply Finset.single_le_sum _ hBG
            intro T _
            split
            · exact hmass S
            · exact le_rfl
      · exact Finset.sum_nonneg fun T _ => by split; exact hmass S; exact le_rfl
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun B _ => biased_mass_supersets B p

theorem target_lemma : lemma_kahn_kalai_first_moment_cover_converse_spec := by
  intro n H G p hp hp₁ hcover
  exact biased_mass_cover H G p hp hp₁ hcover

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
