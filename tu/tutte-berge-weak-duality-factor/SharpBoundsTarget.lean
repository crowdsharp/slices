import Mathlib.Algebra.Group.End
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.TutteBergeWeakDualityFactorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : TutteBergeWeakDualityFactorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/tu/tutte-berge-weak-duality-factor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Tutte–Berge Odd-Component Deficiency Weak-Duality Ratio (2 |M| ≤ C · (|V| + |U| − odd(G \ U))) (`tutte-berge-weak-duality-factor`):
    Exact sharp constant C = 1 in Berge's 1958 matching deficiency bound 2|M| <= C * (|V| + |U| - odd(G \ U)). -/
def TutteBergeWeakDualityFactorBound (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∀ (N m : ℕ) (adj : Fin N → Fin N → Bool) (eL eR : Fin m → Fin N)
    (U : Finset (Fin N)) (k : ℕ) (part : Fin k → Finset (Fin N)),
    (∀ r : Fin m, eL r ≠ eR r ∧ adj (eL r) (eR r) = true) →
    (∀ r s : Fin m, r ≠ s → eL r ≠ eL s ∧ eL r ≠ eR s ∧ eR r ≠ eR s) →
    (∀ u v : Fin N, adj u v = adj v u) →
    (∀ i : Fin k, Disjoint (part i) U) →
    (∀ i j : Fin k, i ≠ j → Disjoint (part i) (part j)) →
    (∀ i : Fin k, ∀ x ∈ part i, ∀ y : Fin N, y ∉ U → y ∉ part i → adj x y = false) →
    ((2 * m : ℕ) : ℝ) ≤
      C * (((N + U.card : ℕ) : ℝ) - ((Finset.univ.filter (fun i : Fin k => (part i).card % 2 = 1)).card : ℝ))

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

theorem target_bound : TutteBergeWeakDualityFactorBound (1) := by
  refine ⟨le_rfl, ?_⟩
  intro N m adj eL eR U k part hE hPair hSym hU hdisj hsep
  classical
  have hL : Function.Injective eL := by
    intro r s he
    by_contra hne
    exact (hPair r s hne).1 he
  have hR : Function.Injective eR := by
    intro r s he
    by_contra hne
    exact (hPair r s hne).2.2 he
  have hLR (r s : Fin m) : eL r ≠ eR s := by
    by_cases h : r = s
    · subst s
      exact (hE r).1
    · exact (hPair r s h).2.1
  let σ (x : Fin N) :=
    if hl : ∃ r, eL r = x then eR (Classical.choose hl)
    else if hr : ∃ r, eR r = x then eL (Classical.choose hr)
    else x
  have hσL (r : Fin m) : σ (eL r) = eR r := by
    dsimp only [σ]
    have hh : ∃ s, eL s = eL r := ⟨r, rfl⟩
    rw [dite_eq_left hh]
    congr 1
    exact hL (Classical.choose_spec hh)
  have hσR (r : Fin m) : σ (eR r) = eL r := by
    dsimp only [σ]
    have hh : ∃ s, eR s = eR r := ⟨r,rfl⟩
    rw [dite_eq_right (show ¬ ∃ s, eL s = eR r from fun ⟨s,hs⟩ => hLR s r hs), dite_eq_left hh]
    congr 1
    exact hR (Classical.choose_spec hh)
  have hfixed (x : Fin N) (hl : ¬ ∃ r, eL r = x) (hr : ¬ ∃ r, eR r = x) :
      σ x = x := by simp only [σ, hl, hr, dite_false]
  have hσ : Function.Involutive σ := by
    intro x
    by_cases hl : ∃ r, eL r = x
    · obtain ⟨r, rfl⟩ := hl
      rw [hσL, hσR]
    · by_cases hr : ∃ r, eR r = x
      · obtain ⟨r, rfl⟩ := hr
        rw [hσR, hσL]
      · rw [hfixed x hl hr, hfixed x hl hr]
  have hEdge (x : Fin N) (hne : σ x ≠ x) : adj x (σ x) = true := by
    by_cases hl : ∃ r, eL r = x
    · obtain ⟨r, rfl⟩ := hl
      rw [hσL]
      exact (hE r).2
    · by_cases hr : ∃ r, eR r = x
      · obtain ⟨r, rfl⟩ := hr
        rw [hσR, hSym]
        exact (hE r).2
      · exact (hne (hfixed x hl hr)).elim
  have ho := chargeOdd σ hσ U part hdisj (by
    intro i x hx hxi
    by_contra hxU
    have hn : σ x ≠ x := fun he => hxi (he.symm ▸ hx)
    have ha := hEdge x hn
    rw [hsep i x hx (σ x) hxU hxi] at ha
    exact Bool.false_ne_true ha)
  let L := Finset.univ.image eL
  let R := Finset.univ.image eR
  have hLRd : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hy
    exact hLR r s hs.symm
  have hcard : (L ∪ R).card = 2 * m := by
    rw [Finset.card_union_of_disjoint hLRd]
    simp only [L, R, Finset.card_image_of_injective _ hL, Finset.card_image_of_injective _ hR,
      Finset.card_univ, Fintype.card_fin, two_mul]
  have hsf : (Finset.univ.filter (fun x => σ x = x)) ⊆ (Finset.univ : Finset (Fin N)) \ (L ∪ R) := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, fun hm => ?_⟩
    rcases Finset.mem_union.mp hm with h | h
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp h
      exact (hE r).1 ((hσL r).symm.trans hx').symm
    · obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp h
      exact (hE r).1 ((hσR r).symm.trans hx')
  have hb := Finset.card_le_card hsf
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard] at hb
  have hm := Finset.card_le_card (Finset.subset_univ (L ∪ R))
  rw [hcard, Finset.card_univ, Fintype.card_fin] at hm
  have h := ho.trans (Finset.card_union_le _ _)
  have hin : 2*m + (Finset.univ.filter (fun i : Fin k => (part i).card % 2 = 1)).card ≤ N + U.card := by omega
  rw [one_mul, le_sub_iff_add_le]
  exact_mod_cast hin

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
