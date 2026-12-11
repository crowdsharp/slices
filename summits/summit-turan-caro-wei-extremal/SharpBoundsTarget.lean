/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-turan-caro-wei-extremal`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-turan-caro-wei-extremal/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Grand Problem Specification — Caro–Wei Degree-Weighted Independence & General K_{r+1}-Free Turán Theorem (`summit-turan-caro-wei-extremal`):
    Decomposed into Caro–Wei greedy/random-ordering α(G) ≥ ∑ 1/(d(v)+1) + Cauchy–Schwarz complement duality: 2 r |E(G)| ≤ (r − 1) n².
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-turan-caro-wei-extremal/`. -/
def target_conjecture : Prop :=
  (∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    ∃ I : Finset (Fin n),
      (∀ u ∈ I, ∀ v ∈ I, adj u v = false) ∧
      (∑ u : Fin n, (1 : ℝ) / (((Finset.univ.filter (fun v : Fin n => adj u v = true)).card : ℝ) + 1)) ≤ (I.card : ℝ)) ∧
  (∀ (r n : ℕ) (adj : Fin n → Fin n → Bool),
    1 ≤ r →
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (¬ ∃ K : Finset (Fin n), K.card = r + 1 ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → adj u v = true) →
    r * ((Finset.univ.filter (fun e : Fin n × Fin n => adj e.1 e.2 = true)).card) ≤ (r - 1) * (n ^ 2))

private def caroWeiSpec : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    ∃ I : Finset (Fin n),
      (∀ u ∈ I, ∀ v ∈ I, adj u v = false) ∧
      (∑ u : Fin n, (1 : ℝ) / (((Finset.univ.filter (fun v : Fin n => adj u v = true)).card : ℝ) + 1)) ≤ (I.card : ℝ)

private theorem caroWei : caroWeiSpec := by
  classical
  intro n adj hloop hsym
  let deg (u : Fin n) := (Finset.univ.filter fun v : Fin n => adj u v = true).card
  let w (u : Fin n) : ℝ := 1 / ((deg u : ℝ) + 1)
  have select (s : Finset (Fin n)) : ∃ I : Finset (Fin n), I ⊆ s ∧
      (∀ u ∈ I, ∀ v ∈ I, adj u v = false) ∧ (∑ u ∈ s, w u) ≤ (I.card : ℝ) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨v, hvs, hvmin⟩ := Finset.exists_min_image s deg hs
        let hood := s.filter (fun u => u = v ∨ adj v u = true)
        have hhood : hood ⊆ s := Finset.filter_subset _ _
        have hvhood : v ∈ hood := Finset.mem_filter.mpr ⟨hvs, Or.inl rfl⟩
        obtain ⟨I, hI, hind, hwI⟩ := ih (s \ hood) (Finset.sdiff_ssubset hhood ⟨v, hvhood⟩)
        have hvI : v ∉ I := fun h => (Finset.mem_sdiff.mp (hI h)).2 hvhood
        have hcross (u : Fin n) (hu : u ∈ I) : adj v u = false := by
          obtain ⟨hus, hun⟩ := Finset.mem_sdiff.mp (hI hu)
          cases ha : adj v u with
          | false => rfl
          | true => exact False.elim (hun (Finset.mem_filter.mpr ⟨hus, Or.inr ha⟩))
        have hcard : hood.card ≤ deg v + 1 := by
          let nbrs := Finset.univ.filter (fun u : Fin n => adj v u = true)
          have hsub : hood ⊆ insert v nbrs := by
            intro u hu
            rcases (Finset.mem_filter.mp hu).2 with rfl | ha
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
          have hvnot : v ∉ nbrs := by
            intro h
            have bad := (Finset.mem_filter.mp h).2
            rw [hloop] at bad
            contradiction
          simpa only [Finset.card_insert_of_notMem hvnot] using Finset.card_le_card hsub
        have hden : (0 : ℝ) < (deg v : ℝ) + 1 := by positivity
        have hw_nonneg : 0 ≤ w v := div_nonneg (by norm_num) hden.le
        have hwhood : (∑ u ∈ hood, w u) ≤ 1 := calc
          _ ≤ ∑ _u ∈ hood, w v := by
            apply Finset.sum_le_sum
            intro u hu
            have hreal : (deg v : ℝ) ≤ (deg u : ℝ) := by exact_mod_cast hvmin u (hhood hu)
            exact one_div_le_one_div_of_le hden (by linarith only [hreal])
          _ = (hood.card : ℝ) * w v := by simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((deg v : ℝ) + 1) * w v := by
            apply mul_le_mul_of_nonneg_right _ hw_nonneg
            exact_mod_cast hcard
          _ = 1 := by simp only [w, one_div, mul_inv_cancel₀ hden.ne']
        refine ⟨insert v I, ?_, ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hvs
          · exact (Finset.mem_sdiff.mp (hI hu)).1
        · intro u hu x hx
          rcases Finset.mem_insert.mp hu with huv | huI
          · rcases Finset.mem_insert.mp hx with hxv | hxI
            · rw [huv, hxv]
              exact hloop v
            · rw [huv]
              exact hcross x hxI
          · rcases Finset.mem_insert.mp hx with hxv | hxI
            · rw [hxv]
              exact (hsym u v).trans (hcross u huI)
            · exact hind u huI x hxI
        · have hsplit := Finset.sum_sdiff (f := w) hhood
          rw [Finset.card_insert_of_notMem hvI, Nat.cast_add, Nat.cast_one]
          linarith only [hsplit, hwhood, hwI]
      · have hempty := Finset.not_nonempty_iff_eq_empty.mp hs
        subst s
        exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
  obtain ⟨I, _, hind, hw⟩ := select Finset.univ
  exact ⟨I, hind, hw⟩

private def turanFromDegreeSpec : Prop :=
  ∀ (r n : ℕ) (d : Fin n → ℕ),
    1 ≤ r →
    (∀ u : Fin n, d u < n) →
    (∑ u : Fin n, (1 : ℝ) / ((n : ℝ) - (d u : ℝ))) ≤ (r : ℝ) →
    r * (∑ u : Fin n, d u) ≤ (r - 1) * (n ^ 2)

private theorem turanFromDegree : turanFromDegreeSpec := by
  intro r n d hr hd hsum
  by_cases hn : n=0
  · subst n
    simp
  let g (i : Fin n) := (n : ℝ) - (d i : ℝ)
  have hpos (i : Fin n) : 0 < g i := sub_pos.mpr (by exact_mod_cast hd i)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
  have hG : 0 < ∑ i, g i := Finset.sum_pos (fun i _ => hpos i) hne
  have h :=
    Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun _ : Fin n => (1 : ℝ))
      (fun i _ => hpos i)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one, one_pow] at h
  have hb := (div_le_iff₀ hG).mp (h.trans hsum)
  have he : (∑ i, g i) = (n : ℝ)^2 - ∑ i, (d i : ℝ) := by
    simp [g, Finset.sum_sub_distrib, nsmul_eq_mul, pow_two]
  rw [he] at hb
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast [Nat.cast_sub hr]
  nlinarith only [hb]

theorem target_theorem : target_conjecture := by
  constructor
  · exact caroWei
  · intro r n A hr hloop hsym hfree
    classical
    let B (u v : Fin n) := if u = v then false else !A u v
    have hBl (u : Fin n) : B u u = false := by simp [B]
    have hBs (u v : Fin n) : B u v = B v u := by
      by_cases huv : u=v
      · subst v
        rfl
      · simp [B, huv, Ne.symm huv, hsym u v]
    obtain ⟨I, hind, hsum⟩ := caroWei n B hBl hBs
    have hclique {u v : Fin n} (hu : u ∈ I) (hv : v ∈ I) (hne : u ≠ v) : A u v = true := by
      have h := hind u hu v hv
      simpa [B, hne] using h
    have hI : I.card ≤ r := by
      by_contra! h
      obtain ⟨J,hJ,hJcard⟩ := Finset.exists_subset_card_eq (show r+1 ≤ I.card by omega)
      exact hfree ⟨J,hJcard,fun u hu v hv hn => hclique (hJ hu) (hJ hv) hn⟩
    let deg (u : Fin n) := (Finset.univ.filter fun v => A u v = true).card
    have hd (u : Fin n) :
        (Finset.univ.filter fun v => B u v = true).card + 1 + deg u = n := by
      let E := (Finset.univ : Finset (Fin n)).erase u
      have hA : (Finset.univ.filter fun v => A u v = true) = E.filter (fun v => A u v = true) := by
        ext v
        by_cases h : v=u
        · subst v
          simp [E, hloop]
        · simp [E,h]
      have hB : (Finset.univ.filter fun v => B u v = true) = E.filter (fun v => ¬ A u v = true) := by
        ext v
        by_cases h : v=u
        · subst v
          simp [E,B]
        · simp [E,B,h,Ne.symm h]
      have h := Finset.card_filter_add_card_filter_not (s := E) (fun v => A u v = true)
      have hE := Finset.card_erase_add_one (s := (Finset.univ : Finset (Fin n))) (Finset.mem_univ u)
      simp only [Finset.card_univ, Fintype.card_fin] at hE
      change E.card + 1 = n at hE
      rw [hB, show deg u = _ from congrArg Finset.card hA]
      omega
    have hlt (u : Fin n) : deg u < n := by have := hd u; omega
    have hdenom (u : Fin n) :
        ((Finset.univ.filter fun v => B u v = true).card : ℝ) + 1 =
          (n : ℝ) - (deg u : ℝ) := by
      have h : ((Finset.univ.filter fun v => B u v = true).card : ℝ) + 1 +
          (deg u : ℝ) = n := by exact_mod_cast hd u
      linarith
    simp_rw [hdenom] at hsum
    have hsumR : (∑ u, (1:ℝ) / ((n:ℝ) - (deg u : ℝ))) ≤ r :=
      hsum.trans (by exact_mod_cast hI)
    have hcount :
        (Finset.univ.filter (fun e : Fin n × Fin n => A e.1 e.2 = true)).card = ∑ u, deg u := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type, deg]
    rw [hcount]
    exact turanFromDegree r n deg hr hlt hsumR

#print axioms target_theorem

end SharpBounds
