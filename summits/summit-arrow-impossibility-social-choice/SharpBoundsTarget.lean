import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-arrow-impossibility-social-choice/ (exclude .lake/) -/


namespace SharpBounds

/-- Grand Problem Specification — Arrow's Impossibility Theorem (`summit-arrow-impossibility-social-choice`):
    For `n ≥ 1` voters and `m ≥ 3` alternatives (strict linear orders encoded as rank bijections `r : Fin m → Fin m`),
    every social welfare function `F` satisfying Unanimity and Independence of Irrelevant Alternatives has a dictator `d`.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). -/
def target_conjecture : Prop :=
  ∀ (n m : ℕ)
    (F : (Fin n → { r : Fin m → Fin m // Function.Bijective r }) → { r : Fin m → Fin m // Function.Bijective r }),
    1 ≤ n → 3 ≤ m →
    (∀ prof (a b : Fin m), (∀ i : Fin n, (prof i).1 a < (prof i).1 b) → (F prof).1 a < (F prof).1 b) →
    (∀ prof₁ prof₂ (a b : Fin m),
      (∀ i : Fin n, ((prof₁ i).1 a < (prof₁ i).1 b ↔ (prof₂ i).1 a < (prof₂ i).1 b)) →
      ((F prof₁).1 a < (F prof₁).1 b ↔ (F prof₂).1 a < (F prof₂).1 b)) →
    ∃ d : Fin n, ∀ prof (a b : Fin m), (prof d).1 a < (prof d).1 b → (F prof).1 a < (F prof).1 b

private abbrev ArrowOrder (m : ℕ) := {r : Fin m → Fin m // Function.Bijective r}

private abbrev ArrowRule (n m : ℕ) := (Fin n → ArrowOrder m) → ArrowOrder m

private def ArrowIIA {n m : ℕ} (F : ArrowRule n m) : Prop :=
  ∀ p q a b, (∀ i : Fin n, ((p i).1 a < (p i).1 b ↔ (q i).1 a < (q i).1 b)) →
    ((F p).1 a < (F p).1 b ↔ (F q).1 a < (F q).1 b)

private def ArrowUnanimous {n m : ℕ} (F : ArrowRule n m) : Prop :=
  ∀ p a b, (∀ i : Fin n, (p i).1 a < (p i).1 b) → (F p).1 a < (F p).1 b

/-- A polarized profile has exactly the members of the coalition favoring the first alternative. -/
private def ArrowDecision {n m : ℕ} (F : ArrowRule n m) (S : Finset (Fin n)) (a b : Fin m) : Prop :=
  ∀ p, (∀ i : Fin n, ((p i).1 a < (p i).1 b ↔ i ∈ S)) → (F p).1 a < (F p).1 b

private theorem arrow_third {m : ℕ} (hm : 3 ≤ m) (a b : Fin m) :
    ∃ c : Fin m, c ≠ a ∧ c ≠ b := by
  let T : Finset (Fin m) := {a,b}
  have ht : T.card ≤ 2 := by
    simpa [T] using Finset.card_insert_le a ({b} : Finset (Fin m))
  obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := T) (t := Finset.univ) (by rw [Finset.card_univ,Fintype.card_fin]; omega)
  exact ⟨c, fun h => hc (by simp [T, h]), fun h => hc (by simp [T, h])⟩

/-- Extend any specified ordering of three distinct alternatives to a rank permutation. -/
private theorem arrow_three_ranks {m : ℕ} (hm : 3 ≤ m) {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ r : ArrowOrder m, r.1 a < r.1 b ∧ r.1 b < r.1 c := by
  let z : Fin m := ⟨0,by omega⟩
  let o : Fin m := ⟨1,by omega⟩
  let t : Fin m := ⟨2,by omega⟩
  have hzo : z < o := by change (0 : ℕ) < 1; decide
  have hot : o < t := by change (1 : ℕ) < 2; decide
  let p := Equiv.swap a z
  have ha : p a = z := Equiv.swap_apply_left _ _
  have hb : z ≠ p b := fun h => hab (p.injective (ha.trans h))
  let q := p.trans (Equiv.swap (p b) o)
  have hqa : q a = z := by
    change Equiv.swap (p b) o (p a) = z
    rw [ha, Equiv.swap_apply_of_ne_of_ne hb hzo.ne]
  have hqb : q b = o := Equiv.swap_apply_left _ _
  have hc0 : z ≠ q c := fun h => hac (q.injective (hqa.trans h))
  have hc1 : o ≠ q c := fun h => hbc (q.injective (hqb.trans h))
  let e := q.trans (Equiv.swap (q c) t)
  have hea : e a = z := by
    change Equiv.swap (q c) t (q a) = z
    rw [hqa, Equiv.swap_apply_of_ne_of_ne hc0 (hzo.trans hot).ne]
  have heb : e b = o := by
    change Equiv.swap (q c) t (q b) = o
    rw [hqb, Equiv.swap_apply_of_ne_of_ne hc1 hot.ne]
  have hec : e c = t := Equiv.swap_apply_left _ _
  refine ⟨⟨e, e.bijective⟩, ?_⟩
  change e a < e b ∧ e b < e c
  rw [hea, heb, hec]
  exact ⟨hzo, hot⟩

private theorem arrow_of_profile {n m : ℕ} {F : ArrowRule n m} (hI : ArrowIIA F)
    {S : Finset (Fin n)} {a b : Fin m} (p : Fin n → ArrowOrder m)
    (h : ∀ i, (p i).1 a < (p i).1 b ↔ i ∈ S) (hp : (F p).1 a < (F p).1 b) :
    ArrowDecision F S a b := by
  intro q hq
  exact (hI p q a b (fun i => (h i).trans (hq i).symm)).mp hp

private theorem arrow_right {n m : ℕ} {F : ArrowRule n m} (hm : 3 ≤ m)
    (hI : ArrowIIA F) (hU : ArrowUnanimous F) {S : Finset (Fin n)} {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : ArrowDecision F S a b) :
    ArrowDecision F S a c := by
  classical
  obtain ⟨r,hr₁,hr₂⟩ := arrow_three_ranks hm hab hac hbc
  obtain ⟨s,hs₁,hs₂⟩ := arrow_three_ranks hm hbc hab.symm hac.symm
  let p : Fin n → ArrowOrder m := fun i => if i ∈ S then r else s
  have h₁ : (F p).1 a < (F p).1 b := h p (fun i => by
    by_cases hi : i ∈ S
    · simp [p,hi,hr₁]
    · simp [p,hi,not_lt_of_gt (hs₁.trans hs₂)])
  have h₂ : (F p).1 b < (F p).1 c := hU p b c (fun i => by
    by_cases hi : i ∈ S
    · simpa only [p,ite_eq_left hi] using hr₂
    · simpa only [p,ite_eq_right hi] using hs₁)
  apply arrow_of_profile hI p _ (h₁.trans h₂)
  intro i
  by_cases hi : i ∈ S
  · simp [p,hi,hr₁.trans hr₂]
  · simp [p,hi,not_lt_of_gt hs₂]

private theorem arrow_left {n m : ℕ} {F : ArrowRule n m} (hm : 3 ≤ m)
    (hI : ArrowIIA F) (hU : ArrowUnanimous F) {S : Finset (Fin n)} {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : ArrowDecision F S a b) :
    ArrowDecision F S c b := by
  classical
  obtain ⟨r,hr₁,hr₂⟩ := arrow_three_ranks hm hac.symm hbc.symm hab
  obtain ⟨s,hs₁,hs₂⟩ := arrow_three_ranks hm hbc hab.symm hac.symm
  let p : Fin n → ArrowOrder m := fun i => if i ∈ S then r else s
  have h₁ : (F p).1 a < (F p).1 b := h p (fun i => by
    by_cases hi : i ∈ S
    · simp [p,hi,hr₂]
    · simp [p,hi,not_lt_of_gt (hs₁.trans hs₂)])
  have h₂ : (F p).1 c < (F p).1 a := hU p c a (fun i => by
    by_cases hi : i ∈ S
    · simpa only [p,ite_eq_left hi] using hr₁
    · simpa only [p,ite_eq_right hi] using hs₂)
  apply arrow_of_profile hI p _ (h₂.trans h₁)
  intro i
  by_cases hi : i ∈ S
  · simp [p,hi,hr₁.trans hr₂]
  · simp [p,hi,not_lt_of_gt hs₁]

private theorem arrow_all_pairs {n m : ℕ} {F : ArrowRule n m} (hm : 3 ≤ m)
    (hI : ArrowIIA F) (hU : ArrowUnanimous F) {S : Finset (Fin n)} {a b : Fin m}
    (hab : a ≠ b) (h : ArrowDecision F S a b) :
    ∀ x y : Fin m, x ≠ y → ArrowDecision F S x y := by
  have start (v : Fin m) (hav : a ≠ v) : ArrowDecision F S a v := by
    by_cases hv : v = b
    · exact hv ▸ h
    · exact arrow_right hm hI hU hab hav (Ne.symm hv) h
  intro x y hxy
  by_cases hx : x = a
  · subst x
    exact start y hxy
  by_cases hy : y = a
  · subst y
    obtain ⟨c,hca,hcx⟩ := arrow_third hm a x
    have h₀ := start c hca.symm
    have h₁ := arrow_left hm hI hU hca.symm (Ne.symm hx) hcx h₀
    exact arrow_right hm hI hU hcx.symm hx hca h₁
  · exact arrow_left hm hI hU (Ne.symm hy) (Ne.symm hx) hxy.symm (start y (Ne.symm hy))

private theorem arrow_strong {n m : ℕ} {F : ArrowRule n m} (hm : 3 ≤ m)
    (hI : ArrowIIA F) (hU : ArrowUnanimous F) {S : Finset (Fin n)}
    (hS : ∀ a b : Fin m, a ≠ b → ArrowDecision F S a b)
    (p : Fin n → ArrowOrder m) {a b : Fin m} (hab : a ≠ b)
    (h : ∀ i ∈ S, (p i).1 a < (p i).1 b) :
    (F p).1 a < (F p).1 b := by
  classical
  obtain ⟨c,hca,hcb⟩ := arrow_third hm a b
  obtain ⟨r,hr₁,hr₂⟩ := arrow_three_ranks hm hca.symm hab hcb
  obtain ⟨s,hs₁,hs₂⟩ := arrow_three_ranks hm hca hcb hab
  obtain ⟨t,ht₁,ht₂⟩ := arrow_three_ranks hm hcb hca hab.symm
  let q : Fin n → ArrowOrder m := fun i => if i ∈ S then r else if (p i).1 a < (p i).1 b then s else t
  have h₁ : (F q).1 a < (F q).1 c := hS a c hca.symm q (fun i => by
    by_cases hi : i ∈ S
    · simp only [q,ite_true,ite_false,ite_eq_left hi,hi,hr₁]
    · by_cases hp : (p i).1 a < (p i).1 b
      · simp only [q,ite_true,ite_false,ite_eq_right hi,ite_eq_left hp,hi,not_lt_of_gt hs₁]
      · simp only [q,ite_true,ite_false,ite_eq_right hi,ite_eq_right hp,hi,not_lt_of_gt (ht₁.trans ht₂)])
  have h₂ : (F q).1 c < (F q).1 b := hU q c b (fun i => by
    by_cases hi : i ∈ S
    · simpa only [q,ite_eq_left hi] using hr₂
    · by_cases hp : (p i).1 a < (p i).1 b
      · simpa only [q,ite_eq_right hi,ite_eq_left hp] using hs₁.trans hs₂
      · simpa only [q,ite_eq_right hi,ite_eq_right hp] using ht₁)
  apply (hI q p a b _).mp (h₁.trans h₂)
  intro i
  by_cases hi : i ∈ S
  · simp only [q,ite_true,ite_false,ite_eq_left hi,hr₁.trans hr₂,h i hi]
  · by_cases hp : (p i).1 a < (p i).1 b
    · simp only [q,ite_true,ite_false,ite_eq_right hi,ite_eq_left hp,hs₂,hp]
    · simp only [q,ite_true,ite_false,ite_eq_right hi,ite_eq_right hp,not_lt_of_gt ht₂,hp]

private theorem arrow_dictator {n m : ℕ} (hm : 3 ≤ m) (F : ArrowRule n m)
    (hU : ArrowUnanimous F) (hI : ArrowIIA F) :
    ∃ d : Fin n, ∀ p (a b : Fin m), (p d).1 a < (p d).1 b → (F p).1 a < (F p).1 b := by
  classical
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  have hab : a ≠ b := (show a < b by change (0 : ℕ) < 1; decide).ne
  obtain ⟨c,hca,hcb⟩ := arrow_third hm a b
  let good (S : Finset (Fin n)) := ∀ x y : Fin m, x ≠ y → ArrowDecision F S x y
  let C := (Finset.univ : Finset (Finset (Fin n))).filter good
  have hfull : good Finset.univ := fun x y _ p hp => hU p x y (fun i => (hp i).mpr (Finset.mem_univ i))
  have hC : C.Nonempty := ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfull⟩⟩
  obtain ⟨S,hCS,hmin⟩ := Finset.exists_min_image C Finset.card hC
  have hg := (Finset.mem_filter.mp hCS).2
  obtain ⟨r,hr₁,hr₂⟩ := arrow_three_ranks hm hab hca.symm hcb.symm
  obtain ⟨s,hs₁,hs₂⟩ := arrow_three_ranks hm hcb.symm hab.symm hca
  obtain ⟨t,ht₁,ht₂⟩ := arrow_three_ranks hm hca hcb hab
  have hnonempty : S.Nonempty := by
    by_contra he
    have hse : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    have ht : (F (fun _ => s)).1 b < (F (fun _ => s)).1 a := hU _ _ _ (fun _ => hs₁.trans hs₂)
    have hu : (F (fun _ => s)).1 a < (F (fun _ => s)).1 b :=
      hg a b hab _ (fun i => by simp only [hse,Finset.notMem_empty,not_lt_of_gt (hs₁.trans hs₂)])
    exact (hu.trans ht).false
  obtain ⟨d,hd⟩ := hnonempty
  let A : Finset (Fin n) := {d}
  let B := S.erase d
  have hB : ¬ good B := by
    intro h
    have hCB : B ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    have ht := hmin B hCB
    have hcard := Finset.card_erase_of_mem hd
    change S.card ≤ (S.erase d).card at ht
    have hn := Finset.card_pos.mpr (show S.Nonempty from ⟨d,hd⟩)
    omega
  let p : Fin n → ArrowOrder m := fun i => if i = d then r else if i ∈ S then s else t
  have hbc : (F p).1 b < (F p).1 c := hg b c hcb.symm p (fun i => by
    by_cases hid : i = d
    · subst i
      simp only [p,ite_true,ite_false,ite_eq_left rfl,hd,hr₂]
    · by_cases hi : i ∈ S
      · simp only [p,ite_true,ite_false,ite_eq_right hid,ite_eq_left hi,hi,hs₁]
      · simp only [p,ite_true,ite_false,ite_eq_right hid,ite_eq_right hi,hi,not_lt_of_gt (ht₁.trans ht₂)])
  have hA : ArrowDecision F A a c := by
    by_cases hac : (F p).1 a < (F p).1 c
    · apply arrow_of_profile hI p _ hac
      intro i
      by_cases hid : i = d
      · simp only [A,ite_true,ite_false,Finset.mem_singleton,hid,p,ite_eq_left hid,hr₁.trans hr₂]
      · by_cases hi : i ∈ S
        · simp only [A,ite_true,ite_false,Finset.mem_singleton,hid,p,ite_eq_right hid,ite_eq_left hi,not_lt_of_gt hs₂]
        · simp only [A,ite_true,ite_false,Finset.mem_singleton,hid,p,ite_eq_right hid,ite_eq_right hi,not_lt_of_gt ht₁]
    · have hca' : (F p).1 c < (F p).1 a :=
        lt_of_le_of_ne (le_of_not_gt hac) (fun e => hca ((F p).2.1 e))
      have hB' : ArrowDecision F B b a := by
        apply arrow_of_profile hI p _ (hbc.trans hca')
        intro i
        simp only [B,Finset.mem_erase]
        by_cases hid : i = d
        · simp only [hid,ite_true,ite_false,Ne,not_true_eq_false,false_and,p,ite_eq_left hid,not_lt_of_gt hr₁]
        · by_cases hi : i ∈ S
          · simp only [hid,ite_true,ite_false,Ne,and_true,not_false_eq_true,hi,and_self,p,ite_eq_right hid,ite_eq_left hi,hs₁.trans hs₂]
          · simp only [hid,ite_true,ite_false,Ne,and_true,not_false_eq_true,hi,and_false,p,ite_eq_right hid,ite_eq_right hi,not_lt_of_gt ht₂]
      exact (hB (arrow_all_pairs hm hI hU hab.symm hB')).elim
  have ha := arrow_all_pairs hm hI hU hca.symm hA
  refine ⟨d,fun q x y hxy => ?_⟩
  have hne : x ≠ y := fun e => (e ▸ hxy).false
  apply arrow_strong hm hI hU ha q hne
  exact fun _ hi => (Finset.mem_singleton.mp hi).symm ▸ hxy

theorem target_theorem : target_conjecture := by
  intro n m F _ hm hU hI
  exact arrow_dictator hm F hU hI

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
