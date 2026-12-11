import Mathlib.Algebra.Group.End
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_tutte_odd_component_easy_necessity/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Tutte–Berge Odd-Component Parity Necessity (Perfect Matching ⇒ odd(G \ U) ≤ |U|) (`lemma-tutte-odd-component-easy-necessity`): A fixed-point-free involution σ cannot map an odd-sized isolated set C_i ⊆ V \ U entirely into itself, so each odd component C_i sends ≥ 1 distinct partner σ(x_i) into U, proving #{odd C_i} ≤ |U|. -/
def lemma_tutte_odd_component_easy_necessity_spec : Prop :=
  ∀ (N : ℕ) (adj : Fin N → Fin N → Bool) (σ : Equiv.Perm (Fin N))
    (U : Finset (Fin N)) (k : ℕ) (part : Fin k → Finset (Fin N)),
    (∀ u : Fin N, σ (σ u) = u ∧ u ≠ σ u ∧ adj u (σ u) = true) →
    (∀ i : Fin k, Disjoint (part i) U) →
    (∀ i j : Fin k, i ≠ j → Disjoint (part i) (part j)) →
    (∀ i : Fin k, ∀ x ∈ part i, ∀ y : Fin N, y ∉ U → y ∉ part i → adj x y = false) →
    (Finset.univ.filter (fun i : Fin k => (part i).card % 2 = 1)).card ≤ U.card

private theorem oddOrbitExit {N : ℕ} (σ : Fin N → Fin N) (hσ : Function.Involutive σ)
    (T : Finset (Fin N)) (hodd : T.card % 2 = 1) :
    ∃ x ∈ T, σ x ∉ T ∨ σ x = x := by
  classical
  by_contra! h
  let L := T.filter (fun x => x < σ x)
  let R := T.filter (fun x => σ x < x)
  have hLR : L.image σ = R := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hx, hxlt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(h x hx).1, by rwa [hσ x]⟩
    · intro hy
      obtain ⟨hy, hylt⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_image.mpr ⟨σ y, Finset.mem_filter.mpr ⟨(h y hy).1, by rwa [hσ y]⟩, hσ y⟩
  have hEq : L.card = R.card := by rw [← hLR, Finset.card_image_of_injective _ hσ.injective]
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact lt_asymm (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hUnion : L ∪ R = T := by
    ext x
    simp only [L, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
    · intro hx
      rcases lt_or_gt_of_ne (h x hx).2.symm with hh | hh
      · exact Or.inl ⟨hx, hh⟩
      · exact Or.inr ⟨hx, hh⟩
  rw [← hUnion, Finset.card_union_of_disjoint hdisj, hEq] at hodd
  omega

private theorem chargeOdd {N k : ℕ} (σ : Fin N → Fin N) (hσ : Function.Involutive σ)
    (U : Finset (Fin N)) (part : Fin k → Finset (Fin N))
    (hdisj : ∀ i j, i ≠ j → Disjoint (part i) (part j))
    (hexit : ∀ i, ∀ x ∈ part i, σ x ∉ part i → σ x ∈ U) :
    (Finset.univ.filter (fun i : Fin k => (part i).card % 2 = 1)).card ≤
      (U ∪ Finset.univ.filter (fun x => σ x = x)).card := by
  classical
  let Odd := Finset.univ.filter (fun i : Fin k => (part i).card % 2 = 1)
  let exit (i : Odd) := oddOrbitExit σ hσ (part i) (Finset.mem_filter.mp i.property).2
  let witness (i : Odd) : Fin N := Classical.choose (exit i)
  have hw (i : Odd) := Classical.choose_spec (exit i)
  let charge (i : Odd) := σ (witness i)
  have hinj : Function.Injective charge := by
    intro i j hij
    apply Subtype.ext
    by_contra hn
    have he : witness i = witness j := hσ.injective hij
    have hmem : witness i ∈ part j := by rw [he]; exact (hw j).1
    exact Finset.disjoint_left.mp (hdisj i j hn) (hw i).1 hmem
  have hsub : Finset.univ.image charge ⊆ U ∪ Finset.univ.filter (fun x => σ x = x) := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_union.mpr
    rcases (hw i).2 with he | he
    · exact Or.inl (hexit i _ (hw i).1 he)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change σ (σ (witness i)) = σ (witness i); rw [hσ]; exact he.symm⟩)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe] at hc
  exact hc

theorem target_lemma : lemma_tutte_odd_component_easy_necessity_spec := by
  intro N adj σ U k part hσ hu hd hsep
  have hc := chargeOdd σ (fun x => (hσ x).1) U part hd (by
    intro i x hx hxi
    by_contra hxU
    exact Bool.false_ne_true ((hsep i x hx (σ x) hxU hxi).symm.trans (hσ x).2.2))
  have he : (Finset.univ.filter (fun x => σ x = x)) = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
    (hσ x).2.1 (Finset.mem_filter.mp hx).2.symm
  rwa [he, Finset.union_empty] at hc

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
