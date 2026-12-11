/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-gale-shapley-stable-matching`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-gale-shapley-stable-matching/ (exclude .lake/) -/

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/- @donor: finite-stable-matching | A maximal consistent proposal history yields a stable bijection for arbitrary finite rank tables. -/
section CrowdSharpDonor
namespace CrowdSharpMatching

private def best {n : ℕ} (rank : Fin n → Fin n → ℕ)
    (T : Finset (Fin n × Fin n)) (w u : Fin n) : Prop :=
  (u,w) ∈ T ∧ ∀ a : Fin n, (a,w) ∈ T → rank w u ≤ rank w a

theorem stable_exists {n : ℕ} (prefP prefR : Fin n → Fin n → ℕ)
    (hR : ∀ w, Function.Injective (prefR w)) :
    ∃ μ : Fin n → Fin n, Function.Bijective μ ∧
      ¬ ∃ (u v u' : Fin n), μ u' = v ∧ prefP u v < prefP u (μ u) ∧ prefR v u < prefR v u' := by
  classical
  let Hist := Finset (Fin n × Fin n)
  let Holds : Hist → Fin n → Fin n → Prop := best prefR
  let Prefix (T : Hist) : Prop :=
    ∀ u v w : Fin n, (u,v) ∈ T → prefP u w < prefP u v → (u,w) ∈ T
  let Unique (T : Hist) : Prop :=
    ∀ u v w : Fin n, Holds T v u → Holds T w u → v = w
  let valid : Finset Hist := Finset.univ.filter fun T => Prefix T ∧ Unique T
  have hEmpty : (∅ : Hist) ∈ valid := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro u v w h _
      exact (Finset.notMem_empty _ h).elim
    · intro u v w h _
      exact (Finset.notMem_empty _ h.1).elim
  obtain ⟨T,hT,hMax⟩ := Finset.exists_max_image valid Finset.card ⟨∅,hEmpty⟩
  obtain ⟨hPref, hUniq⟩ := (Finset.mem_filter.mp hT).2

  have existsBest (w : Fin n) (h : ∃ u : Fin n, (u,w) ∈ T) : ∃ u, Holds T w u := by
    let candidates := Finset.univ.filter fun u : Fin n => (u,w) ∈ T
    obtain ⟨u,hu⟩ := h
    have hNonempty : candidates.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩
    obtain ⟨a,ha,hBest⟩ := Finset.exists_min_image candidates (prefR w) hNonempty
    refine ⟨a, (Finset.mem_filter.mp ha).2, ?_⟩
    intro other hOther
    exact hBest other (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hOther⟩)

  have everyProposerHeld (u : Fin n) : ∃ w, Holds T w u := by
    by_contra! missing
    have hAvailable : ∃ w : Fin n, (u,w) ∉ T := by
      by_contra! allProposed
      choose holder hHolder using fun w => existsBest w ⟨u, allProposed w⟩
      have hInj : Function.Injective holder := by
        intro v w h
        exact hUniq (holder v) v w (hHolder v) (h.symm ▸ hHolder w)
      obtain ⟨w,hw⟩ := Finite.surjective_of_injective hInj u
      exact missing w (hw ▸ hHolder w)
    let available := Finset.univ.filter fun w : Fin n => (u,w) ∉ T
    obtain ⟨first, hFirst⟩ := hAvailable
    have hSome : available.Nonempty := ⟨first, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hFirst⟩⟩
    obtain ⟨v,hv,hPreferred⟩ := Finset.exists_min_image available (prefP u) hSome
    have hNew : (u,v) ∉ T := (Finset.mem_filter.mp hv).2
    let larger : Hist := insert (u,v) T
    have hLargerPref : Prefix larger := by
      intro a b c hProposal hRank
      rcases Finset.mem_insert.mp hProposal with he | hOld
      · have ha : a = u := congrArg Prod.fst he
        have hb : b = v := congrArg Prod.snd he
        subst a
        subst b
        apply Finset.mem_insert_of_mem
        by_contra hn
        exact (not_le_of_gt hRank) (hPreferred c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
      · exact Finset.mem_insert_of_mem (hPref a b c hOld hRank)
    have oldOrNew {a w : Fin n} (h : Holds larger w a) : Holds T w a ∨ (a = u ∧ w = v) := by
      rcases Finset.mem_insert.mp h.1 with he | hOld
      · exact Or.inr ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
      · exact Or.inl ⟨hOld, fun b hb => h.2 b (Finset.mem_insert_of_mem hb)⟩
    have hLargerUniq : Unique larger := by
      intro a b c hb hc
      rcases oldOrNew hb with hB | ⟨rfl,rfl⟩
      · rcases oldOrNew hc with hC | ⟨rfl,rfl⟩
        · exact hUniq a b c hB hC
        · exact (missing b hB).elim
      · rcases oldOrNew hc with hC | ⟨_,rfl⟩
        · exact (missing c hC).elim
        · rfl
    have hValid : larger ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hLargerPref,hLargerUniq⟩
    have hCard := hMax larger hValid
    rw [show larger.card = T.card + 1 by exact Finset.card_insert_of_notMem hNew] at hCard
    omega

  choose μ hHeld using everyProposerHeld
  have hInjective : Function.Injective μ := by
    intro u a h
    have hu := hHeld u
    have ha := hHeld a
    rw [h] at hu
    exact hR (μ a) (le_antisymm (hu.2 a ha.1) (ha.2 u hu.1))
  refine ⟨μ, hInjective.bijective_of_finite, ?_⟩
  rintro ⟨u,v,a,rfl,hProposer,hReceiver⟩
  have hProposal := hPref u (μ u) (μ a) (hHeld u).1 hProposer
  exact (not_le_of_gt hReceiver) ((hHeld a).2 u hProposal)

example : ∃ μ : Fin 1 → Fin 1, Function.Bijective μ ∧
    ¬ ∃ (u v u' : Fin 1), μ u' = v ∧ v.val < (μ u).val ∧ u.val < u'.val :=
  stable_exists (fun _ v => v.val) (fun _ u => u.val) (fun _ _ _ h => Fin.ext h)

end CrowdSharpMatching
end CrowdSharpDonor
/- @end_donor -/


namespace SharpBounds

/-- Grand Problem Specification — Gale–Shapley Stable Matching Theorem (`summit-gale-shapley-stable-matching`):
    For every `n` and strict preference rank tables `prefP, prefR : Fin n → Fin n → ℕ` (smaller rank = strictly preferred),
    there exists a bijection `μ : Fin n → Fin n` with no blocking pair `(u, v)`.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-gale-shapley-stable-matching/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (prefP prefR : Fin n → Fin n → ℕ),
    (∀ u : Fin n, Function.Injective (prefP u)) →
    (∀ v : Fin n, Function.Injective (prefR v)) →
    ∃ μ : Fin n → Fin n,
      Function.Bijective μ ∧
      ¬ ∃ (u v u' : Fin n), μ u' = v ∧ prefP u v < prefP u (μ u) ∧ prefR v u < prefR v u'

theorem target_theorem : target_conjecture := by
  intro n scoreP scoreR _ hR
  exact CrowdSharpMatching.stable_exists scoreP scoreR hR

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
