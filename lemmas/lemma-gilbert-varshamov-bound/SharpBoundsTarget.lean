/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma_gilbert_varshamov_bound/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

namespace CrowdSharp.Lemmas

/-- Gilbert–Varshamov Existence Bound: A(n, d) · ∑_{k=0}^{d-1} C(n, k) ≥ 2^n -/
noncomputable def lemma_gilbert_varshamov_bound_spec : Prop :=
  ∀ (n d : ℕ), 1 ≤ d →
    ∃ C : Finset (Fin n → Bool),
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card) ∧
      2 ^ n ≤ C.card * (∑ k ∈ Finset.range d, Nat.choose n k)

open Finset

private def supportDiff {n : ℕ} (a b : Fin n → Bool) : Finset (Fin n) :=
  univ.filter (fun i => a i ≠ b i)

private theorem supportDiff_symm {n : ℕ} (a b : Fin n → Bool) :
    supportDiff a b = supportDiff b a := by
  ext i
  simp [supportDiff, ne_comm]

set_option maxHeartbeats 800000 in
theorem target_lemma : lemma_gilbert_varshamov_bound_spec := by
  classical
  intro n d hd
  let separate (C : Finset (Fin n → Bool)) :=
    ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ (supportDiff u v).card
  let candidates := (univ : Finset (Fin n → Bool)).powerset.filter separate
  have hnonempty : candidates.Nonempty := ⟨∅, by simp [candidates, separate]⟩
  obtain ⟨C, hC, hmax⟩ := exists_max_image candidates Finset.card hnonempty
  have hsep := (mem_filter.mp hC).2
  refine ⟨C, hsep, ?_⟩
  have hcover (w : Fin n → Bool) : ∃ u ∈ C, (supportDiff u w).card < d := by
    by_contra! h
    have hw : w ∉ C := by
      intro hm
      have hwself : supportDiff w w = ∅ := by simp [supportDiff]
      specialize h w hm
      rw [hwself, card_empty] at h
      omega
    have hinsert : insert w C ∈ candidates := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩
      intro u hu v hv huv
      rcases mem_insert.mp hu with heu | huC
      · rcases mem_insert.mp hv with hev | hvC
        · exact (huv (heu.trans hev.symm)).elim
        · rw [heu, supportDiff_symm]
          exact h v hvC
      · rcases mem_insert.mp hv with hev | hvC
        · rw [hev]
          exact h u huC
        · exact hsep u huC v hvC huv
    have hcard := hmax (insert w C) hinsert
    rw [card_insert_of_notMem hw] at hcard
    omega
  let masks := (range d).biUnion (fun k => (univ : Finset (Fin n)).powersetCard k)
  let decode (um : (Fin n → Bool) × Finset (Fin n)) : Fin n → Bool :=
    fun i => if i ∈ um.2 then !um.1 i else um.1 i
  have hall : (C ×ˢ masks).image decode = univ := by
    ext w
    simp only [mem_univ, iff_true]
    obtain ⟨u, hu, hud⟩ := hcover w
    refine mem_image.mpr ⟨(u, supportDiff u w), mem_product.mpr ⟨hu, ?_⟩, ?_⟩
    · exact mem_biUnion.mpr ⟨_, mem_range.mpr hud,
        mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
    · funext i
      simp only [decode, supportDiff, mem_filter, mem_univ, true_and]
      cases u i <;> cases w i <;> decide
  have hcounts : 2 ^ n ≤ (C ×ˢ masks).card := by
    have hcard := card_image_le (s := C ×ˢ masks) (f := decode)
    rw [hall] at hcard
    simpa [Fintype.card_fun] using hcard
  have hmasks : masks.card ≤ ∑ k ∈ range d, Nat.choose n k := by
    simpa [masks, card_powersetCard] using
      (card_biUnion_le (s := range d) (t := fun k => (univ : Finset (Fin n)).powersetCard k))
  rw [card_product] at hcounts
  exact hcounts.trans (Nat.mul_le_mul_left _ hmasks)

#print axioms target_lemma

end CrowdSharp.Lemmas
