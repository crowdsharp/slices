import CerecedaRecoloringDag.Specs
import Mathlib.Logic.Function.Basic

namespace CerecedaRecoloringDag.GenerousPaletteTwoDPlusTwoEliminator

open Specs

private def later {n : ℕ} (adj : Fin n → Fin n → Bool) (r : Fin n → ℕ) (u : Fin n) :=
  Finset.univ.filter fun v => r u < r v ∧ adj u v = true

private theorem rank_exists {n d : ℕ} (adj : Fin n → Fin n → Bool)
    (hdeg : ∀ S : Finset (Fin n), S.Nonempty →
      ∃ u ∈ S, (S.filter (fun v => adj u v = true)).card ≤ d) :
    ∃ r : Fin n → ℕ, (∀ u, r u < n) ∧ Function.Injective r ∧
      ∀ u, (later adj r u).card ≤ d := by
  classical
  have aux (S : Finset (Fin n)) : ∃ r : Fin n → ℕ, (∀ u ∈ S, r u < S.card) ∧
      (∀ u ∈ S, ∀ v ∈ S, r u = r v → u = v) ∧
      ∀ u ∈ S, (S.filter fun v => r u < r v ∧ adj u v = true).card ≤ d := by
    refine Finset.strongInductionOn S ?_
    intro S ih
    by_cases hS : S.Nonempty
    · obtain ⟨a, ha, hdeg_a⟩ := hdeg S hS
      obtain ⟨r, hr, hri, hrd⟩ := ih (S.erase a) (Finset.erase_ssubset ha)
      let r' (u : Fin n) := if u = a then 0 else r u + 1
      have hcard := Finset.card_erase_of_mem ha
      refine ⟨r', ?_, ?_, ?_⟩
      · intro u hu
        by_cases h : u = a
        · simp [r', h, Finset.card_pos.mpr hS]
        · have hc := hr u (Finset.mem_erase.mpr ⟨h, hu⟩)
          simp only [r', ite_eq_right h]
          omega
      · intro u hu v hv he
        by_cases hua : u = a <;> by_cases hva : v = a
        · exact hua.trans hva.symm
        · simp [r', hua, hva] at he
        · simp [r', hua, hva] at he
        · exact hri u (Finset.mem_erase.mpr ⟨hua, hu⟩) v
            (Finset.mem_erase.mpr ⟨hva, hv⟩) (by simpa [r', hua, hva] using he)
      · intro u hu
        by_cases h : u = a
        · subst u
          apply (Finset.card_le_card ?_).trans hdeg_a
          intro v hv
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2.2⟩
        · apply (Finset.card_le_card ?_).trans (hrd u (Finset.mem_erase.mpr ⟨h, hu⟩))
          intro v hv
          obtain ⟨hvS, hlt, ha_uv⟩ := Finset.mem_filter.mp hv
          have hvn : v ≠ a := by
            rintro rfl
            simp [r'] at hlt
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvn, hvS⟩, ?_, ha_uv⟩
          simpa [r', h, hvn] using hlt
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  obtain ⟨r, h₁, h₂, h₃⟩ := aux Finset.univ
  exact ⟨r, fun u => by simpa only [Finset.card_univ, Fintype.card_fin] using h₁ u (Finset.mem_univ _),
    fun u v h => h₂ u (Finset.mem_univ _) v (Finset.mem_univ _) h,
    fun u => h₃ u (Finset.mem_univ _)⟩

private def orderedOK {n k : ℕ} (adj : Fin n → Fin n → Bool) (r : Fin n → ℕ)
    (a b : Fin n → Fin k) (cut : ℕ) : Prop :=
  ∀ u v, cut ≤ r u → r u < r v → adj u v = true → b u ≠ b v ∧ b u ≠ a v

private theorem extend_down {n k d : ℕ} {adj : Fin n → Fin n → Bool} {r : Fin n → ℕ}
    (hinj : Function.Injective r) (hdeg : ∀ u, (later adj r u).card ≤ d)
    (hk : 2 * d + 2 ≤ k) (a : Fin n → Fin k) (cut : ℕ) :
    ∀ f : Fin n → Fin k, orderedOK adj r a f cut →
      ∃ g, orderedOK adj r a g 0 ∧ ∀ v, cut ≤ r v → g v = f v := by
  classical
  induction cut with
  | zero => exact fun f hf => ⟨f, hf, fun _ _ => rfl⟩
  | succ m ih =>
      intro f hf
      by_cases hm : ∃ u, r u = m
      · obtain ⟨u, hu⟩ := hm
        let S := later adj r u
        let used := (S.image a) ∪ (S.image f)
        have hsize : used.card ≤ 2 * d := by
          have ha : (S.image a).card ≤ d := Finset.card_image_le.trans (hdeg u)
          have hb : (S.image f).card ≤ d := Finset.card_image_le.trans (hdeg u)
          exact (Finset.card_union_le _ _).trans (by omega)
        have hlt : used.card < (Finset.univ : Finset (Fin k)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        let f' (v : Fin n) := if v = u then b else f v
        have hf' : orderedOK adj r a f' m := by
          intro v w hv hvw he
          have hwu : w ≠ u := by rintro rfl; omega
          by_cases h : v = u
          · subst v
            have hw : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw, he⟩
            simp only [f', ite_eq_left rfl, ite_eq_right hwu]
            exact ⟨fun hb' => hb (hb'.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem f hw)),
              fun hb' => hb (hb'.symm ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem a hw))⟩
          · have hv' : m + 1 ≤ r v := by
              have hn : r v ≠ m := fun hh => h (hinj (hh.trans hu.symm))
              omega
            simpa only [f', ite_eq_right h, ite_eq_right hwu] using hf v w hv' hvw he
        obtain ⟨g, hg, heq⟩ := ih f' hf'
        refine ⟨g, hg, fun v hv => (heq v (by omega)).trans ?_⟩
        have huv : v ≠ u := by rintro rfl; omega
        simp only [f', ite_eq_right huv]
      · have hf' : orderedOK adj r a f m := by
          intro u v hu huv he
          exact hf u v (by have hh : r u ≠ m := fun hr => hm ⟨u, hr⟩; omega) huv he
        obtain ⟨g, hg, heq⟩ := ih f hf'
        exact ⟨g, hg, fun v hv => heq v (by omega)⟩

private def moves {n k : ℕ} (a b : Fin n → Fin k) :=
  Finset.univ.filter fun u => a u ≠ b u

private inductive Route {n k : ℕ} (Good : (Fin n → Fin k) → Prop) :
    (Fin n → Fin k) → (Fin n → Fin k) → ℕ → Prop
  | nil {a} (ha : Good a) : Route Good a a 0
  | step {a b c T} (ha : Good a) (hab : (moves a b).card ≤ 1)
      (r : Route Good b c T) : Route Good a c (T + 1)

private theorem append_route {n k : ℕ} {Good : (Fin n → Fin k) → Prop}
    {a b c : Fin n → Fin k} {T U : ℕ} (r : Route Good a b T)
    (s : Route Good b c U) : Route Good a c (T + U) := by
  induction r with
  | nil ha => simpa using s
  | step ha hab r ih =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Route.step ha hab (ih s)

private theorem route_of_seq {n k : ℕ} {Good : (Fin n → Fin k) → Prop} (T : ℕ)
    (seq : ℕ → Fin n → Fin k) (hg : ∀ t, Good (seq t))
    (hm : ∀ t, (moves (seq t) (seq (t + 1))).card ≤ 1) :
    Route Good (seq 0) (seq T) T := by
  induction T generalizing seq with
  | zero => exact .nil (hg 0)
  | succ T ih =>
      exact .step (hg 0) (hm 0) (ih (fun t => seq (t + 1)) (fun t => hg (t + 1))
        (fun t => hm (t + 1)))

private theorem seq_of_route {n k : ℕ} {Good : (Fin n → Fin k) → Prop}
    {a b : Fin n → Fin k} {T : ℕ} (rt : Route Good a b T) :
    ∃ seq : ℕ → Fin n → Fin k, seq 0 = a ∧ seq T = b ∧
      (∀ t, t ≤ T → Good (seq t)) ∧ ∀ t, t < T → (moves (seq t) (seq (t + 1))).card ≤ 1 := by
  induction rt with
  | nil ha =>
      exact ⟨fun _ => _, rfl, rfl, fun _ _ => ha, fun t ht => (Nat.not_lt_zero t ht).elim⟩
  | @step a c b T ha hc rt ih =>
      obtain ⟨tail, hstart, hend, hgood, hstep⟩ := ih
      let seq (t : ℕ) := match t with
        | 0 => a
        | j + 1 => tail j
      refine ⟨seq, rfl, hend, ?_, ?_⟩
      · intro t ht
        cases t with
        | zero => exact ha
        | succ j => exact hgood j (by omega)
      · intro t ht
        cases t with
        | zero => simpa only [seq, hstart] using hc
        | succ j => exact hstep j (by omega)

private def proper {n k : ℕ} (adj : Fin n → Fin n → Bool) (a : Fin n → Fin k) : Prop :=
  ∀ u v, adj u v = true → a u ≠ a v

private theorem sweep_route {n k : ℕ} {adj : Fin n → Fin n → Bool} {r : Fin n → ℕ}
    (hbound : ∀ u, r u < n) (hinj : Function.Injective r)
    (hsym : ∀ u v, adj u v = adj v u) (hloop : ∀ u, adj u u = false)
    {a b : Fin n → Fin k} (ha : proper adj a) (hab : orderedOK adj r a b 0) :
    Route (proper adj) a b n := by
  classical
  let seq (t : ℕ) (u : Fin n) := if r u < t then b u else a u
  have hstart : seq 0 = a := by funext u; simp [seq]
  have hend : seq n = b := by funext u; simp [seq, hbound u]
  rw [← hstart, ← hend]
  refine route_of_seq n seq ?_ ?_
  · intro t u v he
    have ordered (i j : Fin n) (h : r i < r j) (hij : adj i j = true) : seq t i ≠ seq t j := by
      have hc := hab i j (Nat.zero_le _) h hij
      by_cases hi : r i < t <;> by_cases hj : r j < t
      · simpa [seq, hi, hj] using hc.1
      · simpa [seq, hi, hj] using hc.2
      · omega
      · simpa [seq, hi, hj] using ha i j hij
    have hne : r u ≠ r v := by
      intro hh
      have hv := hinj hh
      subst v
      simp [hloop] at he
    rcases lt_or_gt_of_ne hne with huv | hvu
    · exact ordered u v huv he
    · exact (ordered v u hvu ((hsym v u).trans he)).symm
  · intro t
    let S := moves (seq t) (seq (t + 1))
    by_contra hh
    have hS : 1 < S.card := by dsimp [S]; omega
    obtain ⟨i, j, hi, hj, hij⟩ := Finset.one_lt_card_iff.mp hS
    have hstep : ∀ v ∈ S, r v = t := by
      intro v hv
      have hc := (Finset.mem_filter.mp hv).2
      by_contra hn
      have he : (r v < t) = (r v < t + 1) := propext (by omega)
      apply hc
      simp only [seq, he]
    exact hij (hinj ((hstep i hi).trans (hstep j hj).symm))

theorem palette_2d2_cereceda_ok : GenerousPaletteTwoDPlusTwoEliminatorSpec := by
  intro d n k adj _ hk hloop hsym hdeg α β hα hβ
  obtain ⟨r, hr, hri, hrd⟩ := rank_exists adj hdeg
  have hroute (m : ℕ) : ∀ a, proper adj a → (∀ u, m ≤ r u → a u = β u) →
      Route (proper adj) a β (n * m) := by
    induction m with
    | zero =>
        intro a ha hagree
        have he : a = β := funext fun u => hagree u (Nat.zero_le _)
        subst a
        simpa only [Nat.mul_zero] using (Route.nil hβ)
    | succ m ih =>
        intro a ha hagree
        have hf : orderedOK adj r a β m := by
          intro u v hu huv he
          exact ⟨hβ u v he, fun hf => hβ u v he (hf.trans (hagree v (by omega)))⟩
        obtain ⟨b, hb, hfix⟩ := extend_down hri hrd hk a m β hf
        have hbGood : proper adj b := by
          intro u v he
          have hne : r u ≠ r v := by
            intro hh
            have heq := hri hh
            subst v
            simp [hloop] at he
          rcases lt_or_gt_of_ne hne with huv | hvu
          · exact (hb u v (Nat.zero_le _) huv he).1
          · exact (hb v u (Nat.zero_le _) hvu ((hsym v u).trans he)).1.symm
        simpa only [Nat.mul_succ, Nat.add_comm] using
          append_route (sweep_route hr hri hsym hloop ha hb) (ih b hbGood hfix)
  have rt := hroute n α hα (by intro u hu; exact (not_le_of_gt (hr u) hu).elim)
  obtain ⟨seq, hstart, hend, hgood, hstep⟩ := seq_of_route rt
  refine ⟨n * n, seq, ?_, hstart, hend, hgood, hstep⟩
  rw [← pow_two]
  exact Nat.le_mul_of_pos_left _ (by decide)

#print axioms palette_2d2_cereceda_ok

end CerecedaRecoloringDag.GenerousPaletteTwoDPlusTwoEliminator
