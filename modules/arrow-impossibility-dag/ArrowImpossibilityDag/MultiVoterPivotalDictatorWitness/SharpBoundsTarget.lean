import ArrowImpossibilityDag.Specs
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Nat.Find

namespace ArrowImpossibilityDag.MultiVoterPivotalDictatorWitness

private abbrev Ranking (m : ℕ) := {r : Fin m → Fin m // Function.Bijective r}

private theorem orderedTriple {m : ℕ} (hm : 3 ≤ m)
    {a b c : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ r : Ranking m, r.1 a < r.1 b ∧ r.1 b < r.1 c := by
  let u : Fin m := ⟨0, by omega⟩
  let v : Fin m := ⟨1, by omega⟩
  let w : Fin m := ⟨2, by omega⟩
  let f := Equiv.swap a u
  let g := f.trans (Equiv.swap (f b) v)
  let r := g.trans (Equiv.swap (g c) w)
  have ha₀ : f a = u := Equiv.swap_apply_left ..
  have ha : g a = u := by
    change Equiv.swap (f b) v (f a) = u
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => hab (f.injective h)) (by
      rw [ha₀]; exact ne_of_lt (show u < v from by change (0 : ℕ) < 1; decide))]
    exact ha₀
  have hb : g b = v := Equiv.swap_apply_left ..
  have ha' : r a = u := by
    change Equiv.swap (g c) w (g a) = u
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => hac (g.injective h)) (by
      rw [ha]; exact ne_of_lt (show u < w from by change (0 : ℕ) < 2; decide))]
    exact ha
  have hb' : r b = v := by
    change Equiv.swap (g c) w (g b) = v
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => hbc (g.injective h)) (by
      rw [hb]; exact ne_of_lt (show v < w from by change (1 : ℕ) < 2; decide))]
    exact hb
  have hc' : r c = w := Equiv.swap_apply_left ..
  refine ⟨⟨r, r.bijective⟩, ?_⟩
  change r a < r b ∧ r b < r c
  rw [ha', hb', hc']
  exact ⟨by change (0 : ℕ) < 1; decide, by change (1 : ℕ) < 2; decide⟩

private theorem third {m : ℕ} (hm : 3 ≤ m) {a b : Fin m} (hab : a ≠ b) :
    ∃ c : Fin m, a ≠ c ∧ b ≠ c := by
  classical
  by_contra hn
  have hs : (Finset.univ : Finset (Fin m)) ⊆ {a, b} := by
    intro x _
    by_cases h : x = a
    · simp [h]
    · have h' : x = b := by
        by_contra h'
        exact hn ⟨x, Ne.symm h, Ne.symm h'⟩
      simp [h']
  have hs' := Finset.card_le_card hs
  simp [hab] at hs'
  omega

theorem multi_voter_pivotal_dictator_ok : Specs.MultiVoterPivotalDictatorWitnessSpec := by
  classical
  intro n m F _ hm unanimity iia
  let Wins (S : Finset (Fin n)) (a b : Fin m) : Prop :=
    ∀ p : Fin n → Ranking m, (∀ i, (p i).1 a < (p i).1 b ↔ i ∈ S) →
      (F p).1 a < (F p).1 b
  let Win (S : Finset (Fin n)) : Prop := ∀ a b, a ≠ b → Wins S a b
  have outTotal (p : Fin n → Ranking m) {a b : Fin m} (hab : a ≠ b) :
      (F p).1 a < (F p).1 b ∨ (F p).1 b < (F p).1 a :=
    lt_or_gt_of_ne fun h => hab ((F p).2.1 h)
  have winsOf {S : Finset (Fin n)} {a b : Fin m} {p : Fin n → Ranking m}
      (hp : ∀ i, (p i).1 a < (p i).1 b ↔ i ∈ S)
      (hw : (F p).1 a < (F p).1 b) : Wins S a b := by
    intro q hq
    exact (iia p q a b (fun i => (hp i).trans (hq i).symm)).mp hw
  have right {S : Finset (Fin n)} {a b c : Fin m}
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : Wins S a b) : Wins S a c := by
    obtain ⟨r, hr, hr'⟩ := orderedTriple hm hab hac hbc
    obtain ⟨s, hs, hs'⟩ := orderedTriple hm hbc hab.symm hac.symm
    let p (i : Fin n) := if i ∈ S then r else s
    have h₁ : ∀ i, (p i).1 a < (p i).1 b ↔ i ∈ S := by
      intro i
      by_cases hi : i ∈ S
      · simp [p, hi, hr]
      · simp [p, hi, (hs.trans hs').not_gt]
    have h₂ : ∀ i, (p i).1 a < (p i).1 c ↔ i ∈ S := by
      intro i
      by_cases hi : i ∈ S
      · simp [p, hi, hr.trans hr']
      · simp [p, hi, hs'.not_gt]
    have h₃ : ∀ i, (p i).1 b < (p i).1 c := by
      intro i
      by_cases hi : i ∈ S <;> simp [p, hi, hr', hs]
    exact winsOf h₂ ((h p h₁).trans (unanimity p b c h₃))
  have left {S : Finset (Fin n)} {a b c : Fin m}
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : Wins S a b) : Wins S c b := by
    obtain ⟨r, hr, hr'⟩ := orderedTriple hm hac.symm hbc.symm hab
    obtain ⟨s, hs, hs'⟩ := orderedTriple hm hbc hab.symm hac.symm
    let p (i : Fin n) := if i ∈ S then r else s
    have h₁ : ∀ i, (p i).1 a < (p i).1 b ↔ i ∈ S := by
      intro i
      by_cases hi : i ∈ S
      · simp [p, hi, hr']
      · simp [p, hi, (hs.trans hs').not_gt]
    have h₂ : ∀ i, (p i).1 c < (p i).1 b ↔ i ∈ S := by
      intro i
      by_cases hi : i ∈ S
      · simp [p, hi, hr.trans hr']
      · simp [p, hi, hs.not_gt]
    have h₃ : ∀ i, (p i).1 c < (p i).1 a := by
      intro i
      by_cases hi : i ∈ S <;> simp [p, hi, hr, hs']
    exact winsOf h₂ ((unanimity p c a h₃).trans (h p h₁))
  have universal {S} {a b : Fin m} (hab : a ≠ b) (h : Wins S a b) : Win S := by
    obtain ⟨c, hac, hbc⟩ := third hm hab
    have hrev : Wins S b a :=
      right hbc hab.symm hac.symm (left hac hab hbc.symm (right hab hac hbc h))
    intro x y hxy
    by_cases hxb : x = b
    · subst x
      by_cases hya : y = a
      · simpa [hya] using hrev
      · exact right hab.symm hxy (Ne.symm hya) hrev
    · have hw : Wins S x b := by
        by_cases hxa : x = a
        · simpa [hxa] using h
        · exact left hab (Ne.symm hxa) (Ne.symm hxb) h
      by_cases hyb : y = b
      · simpa [hyb] using hw
      · exact right hxb hxy (Ne.symm hyb) hw
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  have hab : a ≠ b := ne_of_lt (show a < b from by change (0 : ℕ) < 1; decide)
  obtain ⟨c, hac, hbc⟩ := third hm hab
  obtain ⟨abc, hab₁, hbc₁⟩ := orderedTriple hm hab hac hbc
  obtain ⟨cab, hca₂, hab₂⟩ := orderedTriple hm hac.symm hbc.symm hab
  obtain ⟨bca, hbc₃, hca₃⟩ := orderedTriple hm hbc hab.symm hac.symm
  obtain ⟨cba, hcb₄, hba₄⟩ := orderedTriple hm hbc.symm hac.symm hab.symm
  have disj (S : Finset (Fin n)) : Win S ∨ Win Sᶜ := by
    let p (i : Fin n) := if i ∈ S then abc else cba
    have h₁ : ∀ i, (p i).1 a < (p i).1 b ↔ i ∈ S := by
      intro i
      by_cases hi : i ∈ S <;> simp [p, hi, hab₁, hba₄.not_gt]
    have h₂ : ∀ i, (p i).1 b < (p i).1 a ↔ i ∈ Sᶜ := by
      intro i
      by_cases hi : i ∈ S <;> simp [p, hi, hab₁.not_gt, hba₄]
    exact (outTotal p hab).imp (fun h => universal hab (winsOf h₁ h))
      (fun h => universal hab.symm (winsOf h₂ h))
  have inter {S T} (hS : Win S) (hT : Win T) : Win (S ∩ T) := by
    let p (i : Fin n) := if i ∈ S then (if i ∈ T then abc else cab)
                         else (if i ∈ T then bca else cba)
    have h₁ : ∀ i, (p i).1 a < (p i).1 b ↔ i ∈ S := by
      intro i
      by_cases hi : i ∈ S <;> by_cases hj : i ∈ T <;>
        simp [p, hi, hj, hab₁, hab₂, (hbc₃.trans hca₃).not_gt, hba₄.not_gt]
    have h₂ : ∀ i, (p i).1 b < (p i).1 c ↔ i ∈ T := by
      intro i
      by_cases hi : i ∈ S <;> by_cases hj : i ∈ T <;>
        simp [p, hi, hj, hbc₁, (hca₂.trans hab₂).not_gt, hbc₃, hcb₄.not_gt]
    have h₃ : ∀ i, (p i).1 a < (p i).1 c ↔ i ∈ S ∩ T := by
      intro i
      by_cases hi : i ∈ S <;> by_cases hj : i ∈ T <;>
        simp [p, hi, hj, hab₁.trans hbc₁, hca₂.not_gt, hca₃.not_gt, (hcb₄.trans hba₄).not_gt]
    exact universal hac (winsOf h₃ ((hS a b hab p h₁).trans (hT b c hbc p h₂)))
  have hempty : ¬ Win (∅ : Finset (Fin n)) := by
    intro h
    exact (unanimity (fun _ => cba) b a (fun _ => hba₄)).not_gt
      (h a b hab (fun _ => cba) (fun _ => by simp [hba₄.not_gt]))
  have huniv : Win (Finset.univ : Finset (Fin n)) := by
    intro x y _ p hp
    exact unanimity p x y fun i => (hp i).mpr (Finset.mem_univ _)
  have hex : ∃ k : ℕ, ∃ S : Finset (Fin n), S.card = k ∧ Win S :=
    ⟨_, Finset.univ, rfl, huniv⟩
  obtain ⟨S, hcard, hS⟩ := Nat.find_spec hex
  have hmin {T : Finset (Fin n)} (hT : Win T) : S.card ≤ T.card :=
    hcard ▸ Nat.find_min' hex ⟨T, rfl, hT⟩
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hempty (h ▸ hS))
  obtain ⟨d, hd⟩ := hne
  have hdWin : Win ({d} : Finset (Fin n)) := by
    rcases disj {d} with h | h
    · exact h
    · have hinter := hmin (inter hS h)
      have heq : S ∩ ({d} : Finset (Fin n))ᶜ = S.erase d := by
        ext i
        simp [and_comm]
      rw [heq] at hinter
      exact (not_lt_of_ge hinter (Finset.card_erase_lt_of_mem hd)).elim
  refine ⟨d, ?_⟩
  intro p x y hdxy
  let T := Finset.univ.filter fun i : Fin n => (p i).1 x < (p i).1 y
  have hT : Win T := by
    rcases disj T with h | h
    · exact h
    · have heq : ({d} : Finset (Fin n)) ∩ Tᶜ = ∅ := by
        ext i
        by_cases hi : i = d
        · subst i
          simp [T, hdxy]
        · simp [hi]
      exact (hempty (heq ▸ inter hdWin h)).elim
  exact hT x y (fun h => (ne_of_lt hdxy) (congrArg (p d).1 h)) p (by intro i; simp [T])

#print axioms multi_voter_pivotal_dictator_ok
end ArrowImpossibilityDag.MultiVoterPivotalDictatorWitness
