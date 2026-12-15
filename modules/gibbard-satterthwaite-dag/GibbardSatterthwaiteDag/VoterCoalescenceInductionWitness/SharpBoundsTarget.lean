import GibbardSatterthwaiteDag.Specs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Interval.Finset.Fin

namespace GibbardSatterthwaiteDag.VoterCoalescenceInductionWitness

namespace Proof

/- Reuses the Apache-2.0 AB Support Arrow and Gibbard–Satterthwaite development from https://github.com/alexfleetcommander/lean-proofs. Credits ChubbyChaCha for the published Lean 4.36 port and finite-ranking adapter in CrowdSharp record 129. Reorders the pinned statements before the adapted development and keeps the target export in the original namespace. -/

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Gibbard–Satterthwaite Strategy-Proof Voting Dictatorship Theorem (|𝒜| ≥ 3 & Onto + Strategy-Proof ⟹ Dictatorial) (`summit-gibbard-satterthwaite-strategyproof-dictator`):
    Allan Gibbard (Econometrica 1973) & Mark Satterthwaite (J. Econ. Theory 1975) proved the landmark impossibility theorem of strategic voting: every deterministic voting rule f : L(𝒜)ⁿ → 𝒜 onto ≥ 3 candidates that is strategy-proof (no voter ever strictly gains by misreporting their strict ranking!) must be a pure DICTATORSHIP (∃ i, ∀ P, f(P) = top(P_i))!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-gibbard-satterthwaite-strategyproof-dictator/`. -/
-- Strict ranking represented as bijection r : Fin m ≃ Fin m where r(a) > r(b) means a preferred over b
def prefersOver {m : ℕ} (r : Equiv.Perm (Fin m)) (a b : Fin m) : Prop :=
  r b < r a

def isStrategyProof {n m : ℕ} (f : (Fin n → Equiv.Perm (Fin m)) → Fin m) : Prop :=
  ∀ (P : Fin n → Equiv.Perm (Fin m)) (i : Fin n) (r' : Equiv.Perm (Fin m)),
    ¬ prefersOver (P i) (f (Function.update P i r')) (f P)

def target_conjecture : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → 3 ≤ m →
    ∀ f : (Fin n → Equiv.Perm (Fin m)) → Fin m,
      Function.Surjective f →
      isStrategyProof f →
      ∃ d : Fin n, ∀ (P : Fin n → Equiv.Perm (Fin m)) (a : Fin m),
        a ≠ f P → prefersOver (P d) (f P) a

end SharpBounds

set_option maxHeartbeats 400000

section
set_option linter.unusedSectionVars false

namespace Arrow

universe u

structure Pref (A : Type u) where
  rel        : A → A → Prop
  refl       : ∀ a, rel a a
  trans      : ∀ a b c, rel a b → rel b c → rel a c
  total      : ∀ a b, rel a b ∨ rel b a
  antisymm   : ∀ a b, rel a b → rel b a → a = b
  decRel     : DecidableRel rel

namespace Pref
variable {A : Type u}

instance instDec (p : Pref A) : DecidableRel p.rel := p.decRel

def lt (p : Pref A) (a b : A) : Prop := p.rel a b ∧ a ≠ b

lemma lt_irrefl (p : Pref A) (a : A) : ¬ p.lt a a := fun ⟨_, hne⟩ => hne rfl

end Pref

abbrev Profile (V A : Type u) := V → Pref A

abbrev SWF (V A : Type u) := Profile V A → Pref A

variable {V A : Type u}

def Pareto (F : SWF V A) : Prop :=
  ∀ (R : Profile V A) (a b : A),
    (∀ v, (R v).lt a b) → (F R).lt a b

def IIA (F : SWF V A) : Prop :=
  ∀ (R R' : Profile V A) (a b : A),
    (∀ v, (R v).rel a b ↔ (R' v).rel a b) →
    ((F R).rel a b ↔ (F R').rel a b)

def Dictator (F : SWF V A) (d : V) : Prop :=
  ∀ (R : Profile V A) (a b : A),
    (R d).lt a b → (F R).lt a b

def Dictatorial (F : SWF V A) : Prop :=
  ∃ d : V, Dictator F d

def Decisive (F : SWF V A) (G : Set V) (a b : A) : Prop :=
  ∀ R : Profile V A, (∀ v ∈ G, (R v).lt a b) → (F R).lt a b

def AlmostDecisive (F : SWF V A) (G : Set V) (a b : A) : Prop :=
  ∀ R : Profile V A,
    (∀ v ∈ G, (R v).lt a b) → (∀ v, v ∉ G → (R v).lt b a) →
    (F R).lt a b

theorem pareto_univ_decisive (F : SWF V A) (hP : Pareto F)
    (a b : A) : Decisive F Set.univ a b := by
  intro R hR
  exact hP R a b (fun v => hR v (Set.mem_univ v))

theorem dictator_of_singleton_decisive (F : SWF V A) (d : V)
    (h : ∀ a b, Decisive F ({d} : Set V) a b) : Dictator F d := by
  intro R a b hd
  refine h a b R ?_
  intro v hv
  rw [Set.mem_singleton_iff] at hv
  subst hv
  exact hd

theorem exists_three_distinct [Fintype A] (h : 3 ≤ Fintype.card A) :
    ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨t, _, ht3⟩ :=
    Finset.exists_subset_card_eq
      (show 3 ≤ (Finset.univ : Finset A).card by
        rw [Finset.card_univ]; exact h)
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := Finset.card_eq_three.mp ht3
  exact ⟨a, b, c, hab, hac, hbc⟩

def prefFromKey {A : Type u} (key : A → ℕ) (hinj : Function.Injective key) :
    Pref A where
  rel      := fun a b => key b ≤ key a
  refl     := fun a => le_refl (key a)
  trans    := fun _ _ _ hab hbc => le_trans hbc hab
  total    := fun a b => le_total (key b) (key a)
  antisymm := fun _ _ hab hba => hinj (le_antisymm hba hab)
  decRel   := fun a b => Nat.decLe (key b) (key a)

theorem prefFromKey_lt {A : Type u} (key : A → ℕ)
    (hinj : Function.Injective key) (a b : A) :
    (prefFromKey key hinj).lt a b ↔ key b < key a := by
  simp only [Pref.lt, prefFromKey]
  constructor
  · rintro ⟨hle, hne⟩
    exact lt_of_le_of_ne hle (fun he => hne (hinj he.symm))
  · intro hlt
    exact ⟨le_of_lt hlt, fun he => by subst he; exact lt_irrefl _ hlt⟩

noncomputable def baseKey [Fintype A] : A → ℕ :=
  fun x => (Fintype.equivFin A x).val

theorem baseKey_injective [Fintype A] :
    Function.Injective (baseKey (A := A)) := by
  intro x y h
  exact (Fintype.equivFin A).injective (Fin.val_injective h)

theorem baseKey_lt [Fintype A] (x : A) : baseKey x < Fintype.card A :=
  (Fintype.equivFin A x).isLt

theorem baseKey_bump_injective [Fintype A] (bump : A → ℕ) :
    Function.Injective (fun x => baseKey x + Fintype.card A * bump x) := by
  intro x y h
  simp only at h
  have hmod : baseKey x = baseKey y := by
    have hh := congrArg (· % Fintype.card A) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (baseKey_lt x),
           Nat.mod_eq_of_lt (baseKey_lt y)] using hh
  exact baseKey_injective hmod

theorem bumped_lt [Fintype A] (bump : A → ℕ) {a b : A} (h : bump b < bump a) :
    (prefFromKey (fun x => baseKey x + Fintype.card A * bump x)
      (baseKey_bump_injective bump)).lt a b := by
  rw [prefFromKey_lt]
  have hmul : Fintype.card A * (bump b + 1) ≤ Fintype.card A * bump a :=
    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h)
  nlinarith [baseKey_lt b, baseKey_lt a, hmul]

theorem bumped_rel_iff [Fintype A] (bump : A → ℕ) {a b : A}
    (hne : bump a ≠ bump b) :
    (prefFromKey (fun x => baseKey x + Fintype.card A * bump x)
      (baseKey_bump_injective bump)).rel a b ↔ bump b < bump a := by
  show (baseKey b + Fintype.card A * bump b
          ≤ baseKey a + Fintype.card A * bump a) ↔ bump b < bump a
  constructor
  · intro hle
    rcases Nat.lt_or_ge (bump b) (bump a) with h | h
    · exact h
    ·
      have hab : bump a < bump b := lt_of_le_of_ne h hne
      have hmul : Fintype.card A * (bump a + 1) ≤ Fintype.card A * bump b :=
        Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hab)
      nlinarith [baseKey_lt a, baseKey_lt b, hmul]
  · intro hlt
    have hmul : Fintype.card A * (bump b + 1) ≤ Fintype.card A * bump a :=
      Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
    nlinarith [baseKey_lt b, baseKey_lt a, hmul]

theorem exists_singleton_split [Fintype V] {G : Set V} (h2 : 2 ≤ G.ncard) :
    ∃ x, x ∈ G ∧ (G \ {x}).Nonempty
        ∧ (G \ {x}).ncard < G.ncard ∧ ({x} : Set V).ncard < G.ncard := by
  have hfin : G.Finite := G.toFinite
  have hpos : 0 < G.ncard := by omega
  obtain ⟨x, hx⟩ := (Set.ncard_pos hfin).mp hpos
  have hdiff : (G \ {x}).ncard = G.ncard - 1 :=
    Set.ncard_diff_singleton_of_mem hx
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · rw [← Set.ncard_pos (G \ {x}).toFinite, hdiff]; omega
  · rw [hdiff]; omega
  · rw [Set.ncard_singleton]; omega

private theorem dec_imp_ad {F : SWF V A} {G : Set V} {p q : A}
    (hd : Decisive F G p q) : AlmostDecisive F G p q := by
  intro R hmem _; exact hd R hmem

private theorem exists_third [Fintype A] (hcard : 3 ≤ Fintype.card A)
    (x y : A) : ∃ z : A, z ≠ x ∧ z ≠ y := by
  classical
  obtain ⟨c₁, c₂, c₃, h12, h13, h23⟩ := exists_three_distinct hcard
  by_cases hx1 : c₁ = x
  · by_cases hy2 : c₂ = y
    · refine ⟨c₃, ?_, ?_⟩
      · exact fun he => h13 (hx1.trans he.symm)
      · exact fun he => h23 (hy2.trans he.symm)
    · by_cases hx2 : c₂ = x
      · exact absurd (hx1.trans hx2.symm) h12
      · exact ⟨c₂, hx2, hy2⟩
  · by_cases hy1 : c₁ = y
    · by_cases hx2 : c₂ = x
      · by_cases hy3 : c₃ = y
        · exact absurd (hy1.trans hy3.symm) h13
        · by_cases hx3 : c₃ = x
          · exact absurd (hx2.trans hx3.symm) h23
          · exact ⟨c₃, hx3, hy3⟩
      · refine ⟨c₂, hx2, ?_⟩
        exact fun he => h12 (hy1.trans he.symm)
    · exact ⟨c₁, hx1, hy1⟩

private theorem expand_first [Fintype A] {F : SWF V A} (hP : Pareto F)
    (hIIA : IIA F) {G : Set V} {p q : A} (hpq : p ≠ q)
    (had : AlmostDecisive F G p q) {r : A} (hrp : r ≠ p) (hrq : r ≠ q) :
    Decisive F G p r := by
  classical
  intro R' hmem
  have hpr : p ≠ r := fun he => hrp he.symm
  have hqp := hpq.symm
  have hqr : q ≠ r := fun he => hrq he.symm
  have hrp' := hrp
  set bumpFor : V → A → ℕ := fun v z =>
    if v ∈ G then (if z = p then 3 else if z = q then 2 else if z = r then 1 else 0)
    else (if z = q then 3
          else if (R' v).rel p r then (if z = p then 2 else if z = r then 1 else 0)
          else (if z = r then 2 else if z = p then 1 else 0)) with hbump
  set R : Profile V A := fun v =>
    prefFromKey (fun z => baseKey z + Fintype.card A * bumpFor v z)
      (baseKey_bump_injective (bumpFor v)) with hR
  have relcmp : ∀ (v : V) (s t : A), bumpFor v s ≠ bumpFor v t →
      ((R v).rel s t ↔ bumpFor v t < bumpFor v s) := by
    intro v s t hst; rw [hR]; exact bumped_rel_iff (bumpFor v) hst
  have ltcmp : ∀ (v : V) (s t : A), bumpFor v t < bumpFor v s → (R v).lt s t := by
    intro v s t h; rw [hR]; exact bumped_lt (bumpFor v) h

  have hsoc_pq : (F R).lt p q := by
    refine had R ?_ ?_
    · intro v hv; refine ltcmp v p q ?_
      simp [hbump, hv, hpq, hqp, hpr, hrp, hrq, hqr]
    · intro v hv; refine ltcmp v q p ?_
      by_cases hrel : (R' v).rel p r <;>
        simp [hbump, hv, hrel, hpq, hqp, hpr, hrp, hrq, hqr]

  have hsoc_qr : (F R).lt q r := by
    refine hP R q r ?_
    intro v; refine ltcmp v q r ?_
    by_cases hvG : v ∈ G
    · simp [hbump, hvG, hpq, hqp, hpr, hrp, hrq, hqr]
    · by_cases hrel : (R' v).rel p r <;>
        simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr]

  have hsoc_pr : (F R).lt p r :=
    ⟨(F R).trans p q r hsoc_pq.1 hsoc_qr.1, hpr⟩

  have agree : ∀ v, (R v).rel p r ↔ (R' v).rel p r := by
    intro v
    by_cases hvG : v ∈ G
    · have hbne : bumpFor v p ≠ bumpFor v r := by
        simp [hbump, hvG, hpq, hqp, hpr, hrp, hrq, hqr]
      have hL : (R v).rel p r := (relcmp v p r hbne).mpr (by
        simp [hbump, hvG, hpq, hqp, hpr, hrp, hrq, hqr])
      exact iff_of_true hL (hmem v hvG).1
    · by_cases hrel : (R' v).rel p r
      · have hbne : bumpFor v p ≠ bumpFor v r := by
          simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr]
        have hL : (R v).rel p r := (relcmp v p r hbne).mpr (by
          simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr])
        exact iff_of_true hL hrel
      · have hbne : bumpFor v p ≠ bumpFor v r := by
          simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr]
        have hLnot : ¬ (R v).rel p r := by
          rw [relcmp v p r hbne]
          simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr]
        exact iff_of_false hLnot hrel
  exact ⟨(hIIA R R' p r agree).mp hsoc_pr.1, hpr⟩

private theorem expand_second [Fintype A] {F : SWF V A} (hP : Pareto F)
    (hIIA : IIA F) {G : Set V} {p q : A} (hpq : p ≠ q)
    (had : AlmostDecisive F G p q) {r : A} (hrp : r ≠ p) (hrq : r ≠ q) :
    Decisive F G r q := by
  classical
  intro R' hmem
  have hpr : p ≠ r := fun he => hrp he.symm
  have hqp := hpq.symm
  have hqr : q ≠ r := fun he => hrq he.symm
  set bumpFor : V → A → ℕ := fun v z =>
    if v ∈ G then (if z = r then 3 else if z = p then 2 else if z = q then 1 else 0)
    else (if z = p then 1
          else if (R' v).rel r q then (if z = r then 3 else if z = q then 2 else 0)
          else (if z = q then 3 else if z = r then 2 else 0)) with hbump
  set R : Profile V A := fun v =>
    prefFromKey (fun z => baseKey z + Fintype.card A * bumpFor v z)
      (baseKey_bump_injective (bumpFor v)) with hR
  have relcmp : ∀ (v : V) (s t : A), bumpFor v s ≠ bumpFor v t →
      ((R v).rel s t ↔ bumpFor v t < bumpFor v s) := by
    intro v s t hst; rw [hR]; exact bumped_rel_iff (bumpFor v) hst
  have ltcmp : ∀ (v : V) (s t : A), bumpFor v t < bumpFor v s → (R v).lt s t := by
    intro v s t h; rw [hR]; exact bumped_lt (bumpFor v) h

  have hsoc_pq : (F R).lt p q := by
    refine had R ?_ ?_
    · intro v hv; refine ltcmp v p q ?_
      simp [hbump, hv, hpq, hqp, hpr, hrp, hrq, hqr]
    · intro v hv; refine ltcmp v q p ?_
      by_cases hrel : (R' v).rel r q <;>
        simp [hbump, hv, hrel, hpq, hqp, hpr, hrp, hrq, hqr]

  have hsoc_rp : (F R).lt r p := by
    refine hP R r p ?_
    intro v; refine ltcmp v r p ?_
    by_cases hvG : v ∈ G
    · simp [hbump, hvG, hpq, hqp, hpr, hrp, hrq, hqr]
    · by_cases hrel : (R' v).rel r q <;>
        simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr]

  have hsoc_rq : (F R).lt r q :=
    ⟨(F R).trans r p q hsoc_rp.1 hsoc_pq.1, hrq⟩

  have agree : ∀ v, (R v).rel r q ↔ (R' v).rel r q := by
    intro v
    by_cases hvG : v ∈ G
    · have hbne : bumpFor v r ≠ bumpFor v q := by
        simp [hbump, hvG, hpq, hqp, hpr, hrp, hrq, hqr]
      have hL : (R v).rel r q := (relcmp v r q hbne).mpr (by
        simp [hbump, hvG, hpq, hqp, hpr, hrp, hrq, hqr])
      exact iff_of_true hL (hmem v hvG).1
    · by_cases hrel : (R' v).rel r q
      · have hbne : bumpFor v r ≠ bumpFor v q := by
          simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr]
        have hL : (R v).rel r q := (relcmp v r q hbne).mpr (by
          simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr])
        exact iff_of_true hL hrel
      · have hbne : bumpFor v r ≠ bumpFor v q := by
          simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr]
        have hLnot : ¬ (R v).rel r q := by
          rw [relcmp v r q hbne]
          simp [hbump, hvG, hrel, hpq, hqp, hpr, hrp, hrq, hqr]
        exact iff_of_false hLnot hrel
  exact ⟨(hIIA R R' r q agree).mp hsoc_rq.1, hrq⟩

theorem field_expansion [Fintype A] (F : SWF V A) (hP : Pareto F)
    (hIIA : IIA F) (hcard : 3 ≤ Fintype.card A) {G : Set V}
    (hGne : G.Nonempty) {a b : A} (hab : a ≠ b)
    (h : AlmostDecisive F G a b) :
    ∀ x y : A, Decisive F G x y := by
  classical

  have F1 : ∀ z, z ≠ a → AlmostDecisive F G a z := by
    intro z hza
    by_cases hzb : z = b
    · exact hzb ▸ h
    ·
      have hzra : z ≠ a := hza
      have hzrb : z ≠ b := hzb
      exact dec_imp_ad (expand_first hP hIIA hab h hzra hzrb)

  have F2 : ∀ w z, w ≠ a → z ≠ a → w ≠ z → Decisive F G w z := by
    intro w z hwa hza hwz
    have haz : AlmostDecisive F G a z := F1 z hza
    have hza_ne : a ≠ z := fun he => hza he.symm

    exact expand_second hP hIIA hza_ne haz hwa hwz
  intro x y
  by_cases hxy : x = y
  ·
    intro R hmem
    obtain ⟨v, hv⟩ := hGne
    have hltxy : (R v).lt x y := hmem v hv
    have hltxx : (R v).lt x x := hxy ▸ hltxy
    exact absurd hltxx ((R v).lt_irrefl x)
  ·
    by_cases hxa : x = a
    ·
      have hya_ne : y ≠ a := by
        intro hya; exact hxy (hxa.trans hya.symm)
      obtain ⟨w, hwx, hwy⟩ := exists_third hcard x y
      have hwa : w ≠ a := hxa ▸ hwx
      have haw_ne : a ≠ w := fun he => hwa he.symm
      have haw_ad : AlmostDecisive F G a w := F1 w hwa

      have hyw : y ≠ w := fun he => hwy he.symm
      have hdec : Decisive F G a y :=
        expand_first hP hIIA haw_ne haw_ad hya_ne hyw
      exact hxa ▸ hdec
    · by_cases hya : y = a
      ·

        obtain ⟨w, hwx, hwy⟩ := exists_third hcard x y
        have hwa : w ≠ a := hya ▸ hwy
        have hxw : x ≠ w := fun he => hwx he.symm
        have hadxw : AlmostDecisive F G x w :=
          dec_imp_ad (F2 x w hxa hwa hxw)
        have hax : a ≠ x := fun he => hxa he.symm
        have haw : a ≠ w := fun he => hwa he.symm
        have hdec : Decisive F G x a :=
          expand_first hP hIIA hxw hadxw hax haw
        exact hya ▸ hdec
      ·
        exact F2 x y hxa hya hxy

theorem decisive_contraction [Fintype V] [Fintype A] (F : SWF V A) (hP : Pareto F)
    (hIIA : IIA F) (hcard : 3 ≤ Fintype.card A) {G : Set V}
    (hG : ∀ x y : A, Decisive F G x y) (hsize : 2 ≤ G.ncard) :
    ∃ G' : Set V, G' ⊆ G ∧ G'.ncard < G.ncard ∧ G'.Nonempty ∧
      ∃ a b : A, a ≠ b ∧ AlmostDecisive F G' a b := by
  classical
  obtain ⟨x, hxG, _hG2ne, hlt2, hlt1⟩ := exists_singleton_split hsize
  obtain ⟨a, b, c, hab, hac, hbc⟩ := exists_three_distinct hcard
  have hba := hab.symm; have hca := hac.symm; have hcb := hbc.symm

  set bumpFor : V → A → ℕ := fun v z =>
    if v = x then (if z = a then 3 else if z = b then 2 else if z = c then 1 else 0)
    else if v ∈ G then (if z = c then 3 else if z = a then 2 else if z = b then 1 else 0)
    else (if z = b then 3 else if z = c then 2 else if z = a then 1 else 0)
    with hbump
  set R : Profile V A := fun v =>
    prefFromKey (fun z => baseKey z + Fintype.card A * bumpFor v z)
      (baseKey_bump_injective (bumpFor v)) with hR

  have relcmp : ∀ (v : V) (p q : A), bumpFor v p ≠ bumpFor v q →
      ((R v).rel p q ↔ bumpFor v q < bumpFor v p) := by
    intro v p q hpq
    rw [hR]; exact bumped_rel_iff (bumpFor v) hpq

  have ltcmp : ∀ (v : V) (p q : A), bumpFor v q < bumpFor v p → (R v).lt p q := by
    intro v p q h
    rw [hR]; exact bumped_lt (bumpFor v) h

  have hsoc_ab : (F R).lt a b := by
    refine hG a b R ?_
    intro v hv
    refine ltcmp v a b ?_
    by_cases hvx : v = x
    · simp [hbump, hvx, hab, hba, hac, hca, hbc, hcb]
    · simp [hbump, hvx, hv, hab, hba, hac, hca, hbc, hcb]
  by_cases hac_soc : (F R).lt a c
  ·
    refine ⟨{x}, Set.singleton_subset_iff.mpr hxG, hlt1,
            ⟨x, Set.mem_singleton x⟩, a, c, hac, ?_⟩
    intro R' hin hout
    have agree : ∀ v, (R v).rel a c ↔ (R' v).rel a c := by
      intro v
      by_cases hvx : v = x
      · have hbne : bumpFor v a ≠ bumpFor v c := by
          simp [hbump, hvx, hab, hba, hac, hca, hbc, hcb]
        have hL : (R v).rel a c :=
          (relcmp v a c hbne).mpr (by
            simp [hbump, hvx, hab, hba, hac, hca, hbc, hcb])
        have hRr : (R' v).rel a c :=
          (hin v (Set.mem_singleton_iff.mpr hvx)).1
        exact iff_of_true hL hRr
      · have hvin : v ∈ G ∨ v ∉ G := em _
        have hbne : bumpFor v a ≠ bumpFor v c := by
          rcases hvin with hg | hg <;>
            simp [hbump, hvx, hg, hab, hba, hac, hca, hbc, hcb]
        have hLnot : ¬ (R v).rel a c := by
          rw [relcmp v a c hbne]
          rcases hvin with hg | hg <;>
            simp [hbump, hvx, hg, hab, hba, hac, hca, hbc, hcb]
        have hRnot : ¬ (R' v).rel a c := by
          intro hr
          have hca' : (R' v).rel c a :=
            (hout v ((fun h => hvx (Set.mem_singleton_iff.mp h)))).1
          exact hac ((R' v).antisymm a c hr hca')
        exact iff_of_false hLnot hRnot
    have : (F R').rel a c := ((hIIA R R' a c agree).mp hac_soc.1)
    exact ⟨this, hac⟩
  ·
    have hca_soc : (F R).rel c a := by
      rcases (F R).total a c with h | h
      · exact absurd ⟨h, hac⟩ hac_soc
      · exact h
    have hcb_soc : (F R).lt c b :=
      ⟨(F R).trans c a b hca_soc hsoc_ab.1, hcb⟩
    refine ⟨G \ {x}, Set.diff_subset, hlt2,
            _hG2ne, c, b, hcb, ?_⟩
    intro R' hin hout
    have agree : ∀ v, (R v).rel c b ↔ (R' v).rel c b := by
      intro v
      by_cases hvx : v = x
      ·
        have hbne : bumpFor v c ≠ bumpFor v b := by
          simp [hbump, hvx, hab, hba, hac, hca, hbc, hcb]
        have hLnot : ¬ (R v).rel c b := by
          rw [relcmp v c b hbne]
          simp [hbump, hvx, hab, hba, hac, hca, hbc, hcb]
        have hRnot : ¬ (R' v).rel c b := by
          intro hr
          have hvout : v ∉ G \ {x} :=
            fun h => h.2 (Set.mem_singleton_iff.mpr hvx)
          have hbc' : (R' v).rel b c := (hout v hvout).1
          exact hcb ((R' v).antisymm c b hr hbc')
        exact iff_of_false hLnot hRnot
      · by_cases hvG : v ∈ G
        · have hvin : v ∈ G \ {x} := ⟨hvG, (fun h => hvx (Set.mem_singleton_iff.mp h))⟩
          have hbne : bumpFor v c ≠ bumpFor v b := by
            simp [hbump, hvx, hvG, hab, hba, hac, hca, hbc, hcb]
          have hL : (R v).rel c b :=
            (relcmp v c b hbne).mpr (by
              simp [hbump, hvx, hvG, hab, hba, hac, hca, hbc, hcb])
          have hRr : (R' v).rel c b := (hin v hvin).1
          exact iff_of_true hL hRr
        · have hbne : bumpFor v c ≠ bumpFor v b := by
            simp [hbump, hvx, hvG, hab, hba, hac, hca, hbc, hcb]
          have hLnot : ¬ (R v).rel c b := by
            rw [relcmp v c b hbne]
            simp [hbump, hvx, hvG, hab, hba, hac, hca, hbc, hcb]
          have hRnot : ¬ (R' v).rel c b := by
            intro hr
            have hvout : v ∉ G \ {x} := fun h => hvG h.1
            have hbc' : (R' v).rel b c := (hout v hvout).1
            exact hcb ((R' v).antisymm c b hr hbc')
          exact iff_of_false hLnot hRnot
    have : (F R').rel c b := ((hIIA R R' c b agree).mp hcb_soc.1)
    exact ⟨this, hcb⟩

theorem dictatorial_of_decisive [Fintype V] [Fintype A] (F : SWF V A)
    (hP : Pareto F) (hIIA : IIA F) (hcard : 3 ≤ Fintype.card A) :
    ∀ n : ℕ, ∀ G : Set V, G.ncard = n → G.Nonempty →
      (∀ x y : A, Decisive F G x y) → Dictatorial F := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hGn hGne hGdec
    have hfin : G.Finite := G.toFinite
    have hpos : 0 < n := hGn ▸ (Set.ncard_pos hfin).mpr hGne
    rcases Nat.lt_or_ge n 2 with hlt | hge
    ·
      have hn1 : n = 1 := by omega
      rw [hn1] at hGn
      obtain ⟨d, hd⟩ := Set.ncard_eq_one.mp hGn
      refine ⟨d, dictator_of_singleton_decisive F d ?_⟩
      intro a b
      rw [← hd]; exact hGdec a b
    ·
      have hsize : 2 ≤ G.ncard := by rw [hGn]; exact hge
      obtain ⟨G', _hsub, hlt', hG'ne, a, b, hab, hG'ad⟩ :=
        decisive_contraction F hP hIIA hcard hGdec hsize
      have hG'dec : ∀ x y : A, Decisive F G' x y :=
        field_expansion F hP hIIA hcard hG'ne hab hG'ad
      exact ih G'.ncard (by rw [hGn] at hlt'; exact hlt')
        G' rfl hG'ne hG'dec

theorem arrow_impossibility
    (V A : Type u) [Fintype V] [Nonempty V] [Fintype A]
    (hcard : 3 ≤ Fintype.card A)
    (F : SWF V A) (hP : Pareto F) (hIIA : IIA F) :
    Dictatorial F := by
  refine dictatorial_of_decisive F hP hIIA hcard
    (Set.univ : Set V).ncard Set.univ rfl Set.univ_nonempty ?_
  intro x y
  exact pareto_univ_decisive F hP x y

end Arrow
end

section
set_option linter.unusedSectionVars false

namespace GibbardSatterthwaite

universe u

structure Pref (A : Type u) where
  rel        : A → A → Prop
  refl       : ∀ a, rel a a
  trans      : ∀ a b c, rel a b → rel b c → rel a c
  total      : ∀ a b, rel a b ∨ rel b a
  antisymm   : ∀ a b, rel a b → rel b a → a = b
  decRel     : DecidableRel rel

namespace Pref
variable {A : Type u}

instance instDec (p : Pref A) : DecidableRel p.rel := p.decRel

def lt (p : Pref A) (a b : A) : Prop := p.rel a b ∧ a ≠ b

lemma lt_irrefl (p : Pref A) (a : A) : ¬ p.lt a a := by
  rintro ⟨_, hne⟩; exact hne rfl

end Pref

abbrev Profile (V A : Type u) := V → Pref A

abbrev SCF (V A : Type u) := Profile V A → A

variable {V A : Type u} [DecidableEq V]

def StrategyProof (f : SCF V A) : Prop :=
  ∀ (R : Profile V A) (v : V) (p' : Pref A),
    ¬ (R v).lt (f (Function.update R v p')) (f R)

def Surjective' (f : SCF V A) : Prop :=
  ∀ a : A, ∃ R : Profile V A, f R = a

def Dictator (f : SCF V A) (d : V) : Prop :=
  ∀ (R : Profile V A) (a : A), (R d).rel (f R) a

def Dictatorial (f : SCF V A) : Prop :=
  ∃ d : V, Dictator f d

theorem exists_three_distinct [Fintype A] (h : 3 ≤ Fintype.card A) :
    ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨t, _, ht3⟩ :=
    Finset.exists_subset_card_eq
      (show 3 ≤ (Finset.univ : Finset A).card by
        rw [Finset.card_univ]; exact h)
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := Finset.card_eq_three.mp ht3
  exact ⟨a, b, c, hab, hac, hbc⟩

def prefFromKey {A : Type u} (key : A → ℕ) (hinj : Function.Injective key) :
    Pref A where
  rel      := fun a b => key b ≤ key a
  refl     := fun a => le_refl (key a)
  trans    := fun _ _ _ hab hbc => le_trans hbc hab
  total    := fun a b => le_total (key b) (key a)
  antisymm := fun _ _ hab hba => hinj (le_antisymm hba hab)
  decRel   := fun a b => Nat.decLe (key b) (key a)

theorem prefFromKey_lt {A : Type u} (key : A → ℕ)
    (hinj : Function.Injective key) (a b : A) :
    (prefFromKey key hinj).lt a b ↔ key b < key a := by
  simp only [Pref.lt, prefFromKey]
  constructor
  · rintro ⟨hle, hne⟩
    exact lt_of_le_of_ne hle (fun he => hne (hinj he.symm))
  · intro hlt
    exact ⟨le_of_lt hlt, fun he => by subst he; exact lt_irrefl _ hlt⟩

noncomputable def baseKey [Fintype A] : A → ℕ :=
  fun x => (Fintype.equivFin A x).val

theorem baseKey_injective [Fintype A] :
    Function.Injective (baseKey (A := A)) := by
  intro x y h
  exact (Fintype.equivFin A).injective (Fin.val_injective h)

theorem baseKey_lt [Fintype A] (x : A) : baseKey x < Fintype.card A :=
  (Fintype.equivFin A x).isLt

theorem baseKey_bump_injective [Fintype A] (bump : A → ℕ) :
    Function.Injective (fun x => baseKey x + Fintype.card A * bump x) := by
  intro x y h
  simp only at h
  have hmod : baseKey x = baseKey y := by
    have hh := congrArg (· % Fintype.card A) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (baseKey_lt x),
           Nat.mod_eq_of_lt (baseKey_lt y)] using hh
  exact baseKey_injective hmod

theorem bumped_lt [Fintype A] (bump : A → ℕ) {a b : A} (h : bump b < bump a) :
    (prefFromKey (fun x => baseKey x + Fintype.card A * bump x)
      (baseKey_bump_injective bump)).lt a b := by
  rw [prefFromKey_lt]
  have hmul : Fintype.card A * (bump b + 1) ≤ Fintype.card A * bump a :=
    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h)
  nlinarith [baseKey_lt b, baseKey_lt a, hmul]

def liftBump [DecidableEq A] (R : Profile V A) (a b : A) (v : V) (x : A) : ℕ :=
  if x = a then (if (R v).rel a b then 2 else 1)
  else if x = b then (if (R v).rel a b then 1 else 2)
  else 0

noncomputable def liftPair [Fintype A] [DecidableEq A]
    (R : Profile V A) (a b : A) : Profile V A := fun v =>
  prefFromKey
    (fun x => baseKey x + Fintype.card A * liftBump R a b v x)
    (baseKey_bump_injective (liftBump R a b v))

section LiftPairLemmas

variable {V A : Type u} [Fintype A] [DecidableEq A]

theorem liftPair_lt_outside_a
    (R : Profile V A) {a b x : A} (v : V) (hxa : x ≠ a) (hxb : x ≠ b) :
    ((liftPair R a b) v).lt a x := by
  unfold liftPair
  apply bumped_lt (liftBump R a b v)
  show liftBump R a b v x < liftBump R a b v a
  unfold liftBump
  have hxa' : ¬ x = a := hxa
  have hxb' : ¬ x = b := hxb

  rw [if_neg hxa', if_neg hxb']

  rw [if_pos rfl]
  by_cases hrab : (R v).rel a b
  · rw [if_pos hrab]; omega
  · rw [if_neg hrab]; omega

theorem liftPair_lt_outside_b
    (R : Profile V A) {a b x : A} (hab : a ≠ b) (v : V)
    (hxa : x ≠ a) (hxb : x ≠ b) :
    ((liftPair R a b) v).lt b x := by
  unfold liftPair
  apply bumped_lt (liftBump R a b v)
  show liftBump R a b v x < liftBump R a b v b
  unfold liftBump
  have hxa' : ¬ x = a := hxa
  have hxb' : ¬ x = b := hxb
  have hba : ¬ b = a := fun h => hab h.symm

  rw [if_neg hxa', if_neg hxb']

  rw [if_neg hba, if_pos rfl]

  by_cases hrab : (R v).rel a b
  · rw [if_pos hrab]; omega
  · rw [if_neg hrab]; omega

theorem liftPair_pair_matches
    (R : Profile V A) {a b : A} (hab : a ≠ b) (v : V) :
    ((liftPair R a b) v).rel a b ↔ (R v).rel a b := by
  have hba : ¬ b = a := fun h => hab h.symm
  by_cases hrab : (R v).rel a b
  · refine iff_of_true ?_ hrab
    have hlt : ((liftPair R a b) v).lt a b := by
      unfold liftPair
      apply bumped_lt (liftBump R a b v)
      show liftBump R a b v b < liftBump R a b v a
      unfold liftBump
      rw [if_neg hba, if_pos rfl, if_pos hrab]
      rw [if_pos rfl, if_pos hrab]
      omega
    exact hlt.1
  · refine iff_of_false ?_ hrab
    have hltba : ((liftPair R a b) v).lt b a := by
      unfold liftPair
      apply bumped_lt (liftBump R a b v)
      show liftBump R a b v a < liftBump R a b v b
      unfold liftBump
      rw [if_pos rfl, if_neg hrab]
      rw [if_neg hba, if_pos rfl, if_neg hrab]
      omega
    intro hrel
    have heq : a = b := (liftPair R a b v).antisymm a b hrel hltba.1
    exact hab heq

end LiftPairLemmas

theorem maskin_single_voter {f : SCF V A} (hSP : StrategyProof f)
    (R : Profile V A) (v : V) (p' : Pref A) {x : A}
    (hxR : f R = x)
    (hmono_v : ∀ y, p'.lt y x → (R v).lt y x) :
    f (Function.update R v p') = x := by
  classical
  set R' := Function.update R v p' with hR'def
  set y := f R' with hydef

  have hSP1 : ¬ (R v).lt y x := by
    have := hSP R v p'
    rw [← hR'def, hxR, ← hydef] at this
    exact this

  have hupdate : Function.update R' v (R v) = R := by
    funext w
    by_cases hwv : w = v
    · rw [hwv, Function.update_self]
    · rw [Function.update_of_ne hwv, hR'def, Function.update_of_ne hwv]

  have hR'v_eq : R' v = p' := by rw [hR'def]; exact Function.update_self v p' R
  have hSP2 : ¬ p'.lt x y := by
    have := hSP R' v (R v)
    rw [hupdate, hxR, ← hydef] at this
    rw [hR'v_eq] at this
    exact this
  by_contra hne

  rcases p'.total x y with hxy | hyx
  ·
    have hxy_ne : x ≠ y := fun he => hne he.symm
    exact hSP2 ⟨hxy, hxy_ne⟩
  ·
    have hyx_ne : y ≠ x := hne
    exact hSP1 (hmono_v y ⟨hyx, hyx_ne⟩)

theorem maskin_monotone [Fintype V] {f : SCF V A} (hSP : StrategyProof f)
    {R R' : Profile V A} {x : A} (hxR : f R = x)
    (hmono : ∀ (v : V) (y : A), (R' v).lt y x → (R v).lt y x) :
    f R' = x := by
  classical

  suffices hclaim : ∀ S : Finset V,
      f (fun w => if w ∈ S then R' w else R w) = x by
    have h_univ := hclaim Finset.univ
    have hmix_univ_eq : (fun w => if w ∈ (Finset.univ : Finset V) then R' w else R w) = R' := by
      funext w; rw [if_pos (Finset.mem_univ w)]
    rw [hmix_univ_eq] at h_univ
    exact h_univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have hmix_empty_eq : (fun w => if w ∈ (∅ : Finset V) then R' w else R w) = R := by
      funext w; rw [if_neg (Finset.notMem_empty w)]
    rw [hmix_empty_eq]; exact hxR
  | @insert v S hvS ih =>

    have hupdate :
        (fun w => if w ∈ insert v S then R' w else R w)
          = Function.update (fun w => if w ∈ S then R' w else R w) v (R' v) := by
      funext w
      by_cases hwv : w = v
      ·
        rw [hwv]
        show (if v ∈ insert v S then R' v else R v)
              = Function.update (fun w' => if w' ∈ S then R' w' else R w') v (R' v) v
        rw [Function.update_self]
        rw [if_pos (Finset.mem_insert_self v S)]
      · show (if w ∈ insert v S then R' w else R w)
              = Function.update (fun w' => if w' ∈ S then R' w' else R w') v (R' v) w
        rw [Function.update_of_ne hwv]
        show (if w ∈ insert v S then R' w else R w) = (if w ∈ S then R' w else R w)
        by_cases hwS : w ∈ S
        · have h_ins : w ∈ insert v S := Finset.mem_insert_of_mem hwS
          rw [if_pos h_ins, if_pos hwS]
        · have h_notins : w ∉ insert v S := by
            intro h
            rcases Finset.mem_insert.mp h with heq | hin
            · exact hwv heq
            · exact hwS hin
          rw [if_neg h_notins, if_neg hwS]
    rw [hupdate]

    apply maskin_single_voter hSP _ v (R' v) ih
    intro y hy

    show (if v ∈ S then R' v else R v).lt y x
    rw [if_neg hvS]
    exact hmono v y hy

theorem strategy_proof_unanimity [Fintype V] {f : SCF V A}
    (hSP : StrategyProof f) (hSurj : Surjective' f)
    (R : Profile V A) (a : A)
    (htop : ∀ (v : V) (x : A), x ≠ a → (R v).lt a x) : f R = a := by
  obtain ⟨R_a, hRa⟩ := hSurj a
  apply maskin_monotone hSP hRa
  intro v y hlt
  exfalso
  by_cases hya : y = a
  · rw [hya] at hlt; exact (R v).lt_irrefl a hlt
  · have hay : (R v).lt a y := htop v y hya
    exact hya ((R v).antisymm a y hay.1 hlt.1).symm

section PhaseCFoundation
variable [Fintype A] [DecidableEq A]

theorem liftBump_symmetric (R : Profile V A) (a b : A) (v : V) (x : A) :
    liftBump R b a v x = liftBump R a b v x := by
  unfold liftBump
  by_cases hxa : x = a
  ·
    rw [hxa]

    by_cases hab : a = b
    ·
      rw [hab]
    · have hba : ¬ a = b := hab
      rw [if_neg hba, if_pos rfl, if_pos rfl]

      by_cases hrel : (R v).rel a b
      ·

        have hrel_ba_neg : ¬ (R v).rel b a := by
          intro hba_rel
          exact hab ((R v).antisymm a b hrel hba_rel)
        rw [if_pos hrel, if_neg hrel_ba_neg]
      ·
        have hrel_ba : (R v).rel b a := by
          rcases (R v).total a b with h | h
          · exact absurd h hrel
          · exact h
        rw [if_neg hrel, if_pos hrel_ba]
  · by_cases hxb : x = b
    ·
      rw [hxb]
      by_cases hba : b = a
      · rw [hba]
      · have hab : ¬ b = a := hba
        rw [if_pos rfl, if_neg hba, if_pos rfl]
        by_cases hrel : (R v).rel a b
        · have hrel_ba_neg : ¬ (R v).rel b a := by
            intro hba_rel
            exact hba ((R v).antisymm b a hba_rel hrel)
          rw [if_pos hrel, if_neg hrel_ba_neg]
        · have hrel_ba : (R v).rel b a := by
            rcases (R v).total a b with h | h
            · exact absurd h hrel
            · exact h
          rw [if_neg hrel, if_pos hrel_ba]
    ·
      have hxa' : ¬ x = a := hxa
      have hxb' : ¬ x = b := hxb
      rw [if_neg hxa', if_neg hxb', if_neg hxb', if_neg hxa']

theorem liftPair_symmetric (R : Profile V A) (a b : A) :
    liftPair R b a = liftPair R a b := by
  funext v
  unfold liftPair
  congr 1
  funext x
  rw [liftBump_symmetric]

def Frel (f : SCF V A) (R : Profile V A) (a b : A) : Prop :=
  a = b ∨ (a ≠ b ∧ f (liftPair R a b) = a)

noncomputable instance Frel_decidable (f : SCF V A) (R : Profile V A) (a b : A) :
    Decidable (Frel f R a b) := by
  unfold Frel
  exact instDecidableOr

theorem Frel_refl (f : SCF V A) (R : Profile V A) (a : A) : Frel f R a a :=
  Or.inl rfl

theorem Frel_pareto [Fintype V] {f : SCF V A} (hSP : StrategyProof f)
    (hSurj : Surjective' f)
    (R : Profile V A) (a b : A)
    (hPareto : ∀ v, (R v).lt a b) :
    Frel f R a b := by
  classical

  by_cases hab : a = b
  ·
    exact Or.inl hab
  · refine Or.inr ⟨hab, ?_⟩

    apply strategy_proof_unanimity hSP hSurj (liftPair R a b) a
    intro v x hxa

    by_cases hxb : x = b
    ·
      rw [hxb]
      have hrab : (R v).rel a b := (hPareto v).1
      unfold liftPair
      apply bumped_lt (liftBump R a b v)
      show liftBump R a b v b < liftBump R a b v a
      unfold liftBump
      have hba : ¬ b = a := fun h => hab h.symm
      rw [if_neg hba, if_pos rfl, if_pos hrab]
      rw [if_pos rfl, if_pos hrab]
      omega
    ·
      exact liftPair_lt_outside_a R v hxa hxb

theorem Frel_antisymm {f : SCF V A} (R : Profile V A) (a b : A)
    (hab : Frel f R a b) (hba : Frel f R b a) : a = b := by
  rcases hab with rfl | ⟨hab_ne, hab_eq⟩
  · rfl
  rcases hba with rfl | ⟨hba_ne, hba_eq⟩
  · rfl

  rw [liftPair_symmetric] at hba_eq
  exact absurd (hab_eq.symm.trans hba_eq) hab_ne

theorem liftPair_winner_in_pair [Fintype V] [Fintype A] [DecidableEq A]
    {f : SCF V A} (hSP : StrategyProof f) (hSurj : Surjective' f)
    (R : Profile V A) {a b : A} (hab : a ≠ b) :
    f (liftPair R a b) = a ∨ f (liftPair R a b) = b := by
  classical
  by_contra hne
  push_neg at hne
  obtain ⟨hne_a, hne_b⟩ := hne
  set c := f (liftPair R a b) with hc_def
  have hca : c ≠ a := by rw [hc_def]; exact hne_a
  have hcb : c ≠ b := by rw [hc_def]; exact hne_b

  set abump : A → ℕ := fun x => if x = a then 1 else 0 with habump_def

  let aPref := prefFromKey (fun x => baseKey x + Fintype.card A * abump x)
                  (baseKey_bump_injective abump)
  set R_a : Profile V A := fun _ => aPref with hR_a_def

  have hf_Ra : f R_a = a := by
    apply strategy_proof_unanimity hSP hSurj R_a a
    intro v x hxa
    show aPref.lt a x
    apply bumped_lt abump
    show (if x = a then 1 else 0) < (if a = a then 1 else 0)
    rw [if_pos rfl, if_neg hxa]
    omega

  have hf_Ra_c : f R_a = c := by
    refine maskin_monotone hSP hc_def.symm ?_
    intro v y hy

    have hy_key : baseKey c + Fintype.card A * abump c
                  < baseKey y + Fintype.card A * abump y :=
      (prefFromKey_lt _ _ y c).mp hy
    have habump_c : abump c = 0 := by
      show (if c = a then 1 else 0) = 0; rw [if_neg hca]

    by_cases hya : y = a
    ·
      rw [hya]
      apply liftPair_lt_outside_a R v hca hcb
    · by_cases hyb : y = b
      ·
        rw [hyb]
        apply liftPair_lt_outside_b R hab v hca hcb
      ·

        have habump_y : abump y = 0 := by
          show (if y = a then 1 else 0) = 0; rw [if_neg hya]
        rw [habump_c, habump_y] at hy_key
        simp at hy_key

        unfold liftPair
        rw [prefFromKey_lt]
        have hlift_c : liftBump R a b v c = 0 := by
          unfold liftBump; rw [if_neg hca, if_neg hcb]
        have hlift_y : liftBump R a b v y = 0 := by
          unfold liftBump; rw [if_neg hya, if_neg hyb]
        rw [hlift_c, hlift_y]
        simp
        exact hy_key

  rw [hf_Ra] at hf_Ra_c
  exact hca hf_Ra_c.symm

theorem Frel_total [Fintype V] {f : SCF V A}
    (hSP : StrategyProof f) (hSurj : Surjective' f)
    (R : Profile V A) (a b : A) :
    Frel f R a b ∨ Frel f R b a := by
  by_cases hab : a = b
  · exact Or.inl (Or.inl hab)
  · rcases liftPair_winner_in_pair hSP hSurj R hab with h | h
    ·
      exact Or.inl (Or.inr ⟨hab, h⟩)
    ·
      refine Or.inr (Or.inr ⟨fun h' => hab h'.symm, ?_⟩)
      rw [liftPair_symmetric]
      exact h

theorem liftPair_eq_of_agree (R R' : Profile V A) (a b : A)
    (hagree : ∀ v, (R v).rel a b ↔ (R' v).rel a b) :
    liftPair R a b = liftPair R' a b := by
  funext v
  unfold liftPair
  congr 1
  funext x
  congr 1
  unfold liftBump
  by_cases hrab : (R v).rel a b
  · have hrab' : (R' v).rel a b := (hagree v).mp hrab
    simp only [if_pos hrab, if_pos hrab']
  · have hrab' : ¬ (R' v).rel a b := fun h => hrab ((hagree v).mpr h)
    simp only [if_neg hrab, if_neg hrab']

theorem Frel_IIA {f : SCF V A} (R R' : Profile V A) (a b : A)
    (hagree : ∀ v, (R v).rel a b ↔ (R' v).rel a b) :
    Frel f R a b ↔ Frel f R' a b := by
  unfold Frel
  rw [liftPair_eq_of_agree R R' a b hagree]

def liftBumpTriple [DecidableEq A] (R : Profile V A) (a b c : A)
    (v : V) (x : A) : ℕ :=
  if x = a then
    1 + (if (R v).rel a b then 1 else 0) + (if (R v).rel a c then 1 else 0)
  else if x = b then
    1 + (if ¬ (R v).rel a b then 1 else 0) + (if (R v).rel b c then 1 else 0)
  else if x = c then
    1 + (if ¬ (R v).rel a c then 1 else 0) + (if ¬ (R v).rel b c then 1 else 0)
  else 0

noncomputable def liftTriple [Fintype A] [DecidableEq A]
    (R : Profile V A) (a b c : A) : Profile V A := fun v =>
  prefFromKey
    (fun x => baseKey x + Fintype.card A * liftBumpTriple R a b c v x)
    (baseKey_bump_injective (liftBumpTriple R a b c v))

theorem liftTriple_winner_in_triple [Fintype V] [Fintype A] [DecidableEq A]
    {f : SCF V A} (hSP : StrategyProof f) (hSurj : Surjective' f)
    (R : Profile V A) {a b c : A}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f (liftTriple R a b c) = a ∨ f (liftTriple R a b c) = b
      ∨ f (liftTriple R a b c) = c := by
  classical
  by_contra hne
  push_neg at hne
  obtain ⟨hne_a, hne_b, hne_c⟩ := hne
  set d := f (liftTriple R a b c) with hd_def
  have hda : d ≠ a := by rw [hd_def]; exact hne_a
  have hdb : d ≠ b := by rw [hd_def]; exact hne_b
  have hdc : d ≠ c := by rw [hd_def]; exact hne_c

  set abump : A → ℕ := fun x => if x = a then 1 else 0 with habump_def
  let aPref := prefFromKey (fun x => baseKey x + Fintype.card A * abump x)
                  (baseKey_bump_injective abump)
  set R_a : Profile V A := fun _ => aPref with hR_a_def

  have hf_Ra : f R_a = a := by
    apply strategy_proof_unanimity hSP hSurj R_a a
    intro v x hxa
    show aPref.lt a x
    apply bumped_lt abump
    show (if x = a then 1 else 0) < (if a = a then 1 else 0)
    rw [if_pos rfl, if_neg hxa]
    omega

  have hf_Ra_d : f R_a = d := by
    refine maskin_monotone hSP hd_def.symm ?_
    intro v y hy

    have hy_key : baseKey d + Fintype.card A * abump d
                  < baseKey y + Fintype.card A * abump y :=
      (prefFromKey_lt _ _ y d).mp hy
    have habump_d : abump d = 0 := by
      show (if d = a then 1 else 0) = 0; rw [if_neg hda]

    by_cases hya : y = a
    ·
      rw [hya]
      unfold liftTriple
      apply bumped_lt (liftBumpTriple R a b c v)
      show liftBumpTriple R a b c v d < liftBumpTriple R a b c v a
      unfold liftBumpTriple
      rw [if_neg hda, if_neg hdb, if_neg hdc]
      rw [if_pos rfl]
      split_ifs <;> omega
    · by_cases hyb : y = b
      ·
        rw [hyb]
        unfold liftTriple
        apply bumped_lt (liftBumpTriple R a b c v)
        show liftBumpTriple R a b c v d < liftBumpTriple R a b c v b
        unfold liftBumpTriple
        rw [if_neg hda, if_neg hdb, if_neg hdc]
        have hba : ¬ b = a := fun h => hab h.symm
        rw [if_neg hba, if_pos rfl]
        split_ifs <;> omega
      · by_cases hyc : y = c
        ·
          rw [hyc]
          unfold liftTriple
          apply bumped_lt (liftBumpTriple R a b c v)
          show liftBumpTriple R a b c v d < liftBumpTriple R a b c v c
          unfold liftBumpTriple
          rw [if_neg hda, if_neg hdb, if_neg hdc]
          have hca : ¬ c = a := fun h => hac h.symm
          have hcb : ¬ c = b := fun h => hbc h.symm
          rw [if_neg hca, if_neg hcb, if_pos rfl]
          split_ifs <;> omega
        ·
          have habump_y : abump y = 0 := by
            show (if y = a then 1 else 0) = 0; rw [if_neg hya]
          rw [habump_d, habump_y] at hy_key
          simp at hy_key
          unfold liftTriple
          rw [prefFromKey_lt]
          have hlift_d : liftBumpTriple R a b c v d = 0 := by
            unfold liftBumpTriple
            rw [if_neg hda, if_neg hdb, if_neg hdc]
          have hlift_y : liftBumpTriple R a b c v y = 0 := by
            unfold liftBumpTriple
            rw [if_neg hya, if_neg hyb, if_neg hyc]
          rw [hlift_d, hlift_y]
          simp
          exact hy_key
  rw [hf_Ra] at hf_Ra_d
  exact hda hf_Ra_d.symm

theorem liftTriple_above_b_supset [Fintype A] [DecidableEq A]
    (R : Profile V A) {a b c : A} (hab : a ≠ b) (hbc : b ≠ c) (v : V) (y : A)
    (hlift : ((liftPair R a b) v).lt y b) :
    ((liftTriple R a b c) v).lt y b := by

  by_cases hya : y = a
  ·

    rw [hya] at hlift ⊢
    have hrab : (R v).rel a b := by
      unfold liftPair at hlift
      have hkey : baseKey b + Fintype.card A * liftBump R a b v b
                  < baseKey a + Fintype.card A * liftBump R a b v a :=
        (prefFromKey_lt _ _ a b).mp hlift
      have hba_ne : ¬ b = a := fun h => hab h.symm
      by_cases hrab' : (R v).rel a b
      · exact hrab'
      · exfalso

        have h_a : liftBump R a b v a = 1 := by
          unfold liftBump; rw [if_pos rfl, if_neg hrab']
        have h_b : liftBump R a b v b = 2 := by
          unfold liftBump
          rw [if_neg hba_ne, if_pos rfl, if_neg hrab']
        rw [h_a, h_b] at hkey
        nlinarith [baseKey_lt a, baseKey_lt b]

    unfold liftTriple
    apply bumped_lt (liftBumpTriple R a b c v)
    show liftBumpTriple R a b c v b < liftBumpTriple R a b c v a
    unfold liftBumpTriple
    have hba_ne : ¬ b = a := fun h => hab h.symm
    rw [if_pos rfl, if_neg hba_ne, if_pos rfl, if_pos hrab]
    have hnotrab : ¬ ¬ (R v).rel a b := fun h => h hrab
    rw [if_neg hnotrab]

    by_cases hrbc : (R v).rel b c
    · have hrac : (R v).rel a c := (R v).trans a b c hrab hrbc
      rw [if_pos hrbc, if_pos hrac]
      omega
    · rw [if_neg hrbc]
      split_ifs <;> omega
  ·
    exfalso
    by_cases hyb : y = b
    · rw [hyb] at hlift; exact (liftPair R a b v).lt_irrefl b hlift
    ·
      have hkey_lt : baseKey b + Fintype.card A * liftBump R a b v b
                    < baseKey y + Fintype.card A * liftBump R a b v y := by
        unfold liftPair at hlift
        exact (prefFromKey_lt _ _ y b).mp hlift
      have hlift_y : liftBump R a b v y = 0 := by
        unfold liftBump
        rw [if_neg hya, if_neg hyb]
      rw [hlift_y] at hkey_lt

      have hlift_b_pos : 1 ≤ liftBump R a b v b := by
        unfold liftBump
        have hba_ne : ¬ b = a := fun h => hab h.symm
        rw [if_neg hba_ne, if_pos rfl]
        split_ifs <;> omega
      nlinarith [baseKey_lt y, baseKey_lt b]

theorem liftTriple_above_c_supset [Fintype A] [DecidableEq A]
    (R : Profile V A) {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (v : V) (y : A)
    (hlift : ((liftPair R b c) v).lt y c) :
    ((liftTriple R a b c) v).lt y c := by
  by_cases hyb : y = b
  · rw [hyb] at hlift ⊢
    have hrbc : (R v).rel b c := by
      unfold liftPair at hlift
      have hkey : baseKey c + Fintype.card A * liftBump R b c v c
                  < baseKey b + Fintype.card A * liftBump R b c v b :=
        (prefFromKey_lt _ _ b c).mp hlift
      have hcb_ne : ¬ c = b := fun h => hbc h.symm
      by_cases hrbc' : (R v).rel b c
      · exact hrbc'
      · exfalso
        have h_b : liftBump R b c v b = 1 := by
          unfold liftBump; rw [if_pos rfl, if_neg hrbc']
        have h_c : liftBump R b c v c = 2 := by
          unfold liftBump
          rw [if_neg hcb_ne, if_pos rfl, if_neg hrbc']
        rw [h_b, h_c] at hkey
        nlinarith [baseKey_lt b, baseKey_lt c]

    unfold liftTriple
    apply bumped_lt (liftBumpTriple R a b c v)
    show liftBumpTriple R a b c v c < liftBumpTriple R a b c v b
    unfold liftBumpTriple
    have hba_ne : ¬ b = a := fun h => hab h.symm
    have hca_ne : ¬ c = a := fun h => hac h.symm
    have hcb_ne : ¬ c = b := fun h => hbc h.symm
    rw [if_neg hca_ne, if_neg hcb_ne, if_pos rfl]
    rw [if_neg hba_ne, if_pos rfl]

    have hnotrbc : ¬ ¬ (R v).rel b c := fun h => h hrbc
    rw [if_pos hrbc, if_neg hnotrbc]

    by_cases hrab : (R v).rel a b
    · have hrac : (R v).rel a c := (R v).trans a b c hrab hrbc
      have hnotrab : ¬ ¬ (R v).rel a b := fun h => h hrab
      have hnotrac : ¬ ¬ (R v).rel a c := fun h => h hrac
      rw [if_neg hnotrab, if_neg hnotrac]
      omega
    · rw [if_pos hrab]
      split_ifs <;> omega
  · exfalso
    by_cases hyc : y = c
    · rw [hyc] at hlift; exact (liftPair R b c v).lt_irrefl c hlift
    · have hkey_lt : baseKey c + Fintype.card A * liftBump R b c v c
                    < baseKey y + Fintype.card A * liftBump R b c v y := by
        unfold liftPair at hlift
        exact (prefFromKey_lt _ _ y c).mp hlift
      have hlift_y : liftBump R b c v y = 0 := by
        unfold liftBump
        rw [if_neg hyb, if_neg hyc]
      rw [hlift_y] at hkey_lt
      have hlift_c_pos : 1 ≤ liftBump R b c v c := by
        unfold liftBump
        have hcb_ne : ¬ c = b := fun h => hbc h.symm
        rw [if_neg hcb_ne, if_pos rfl]
        split_ifs <;> omega
      nlinarith [baseKey_lt y, baseKey_lt c]

theorem liftTriple_above_a_supset [Fintype A] [DecidableEq A]
    (R : Profile V A) {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (v : V) (y : A)
    (hlift : ((liftPair R a c) v).lt y a) :
    ((liftTriple R a b c) v).lt y a := by
  by_cases hyc : y = c
  · rw [hyc] at hlift ⊢

    have hnotrac : ¬ (R v).rel a c := by
      unfold liftPair at hlift
      have hkey : baseKey a + Fintype.card A * liftBump R a c v a
                  < baseKey c + Fintype.card A * liftBump R a c v c :=
        (prefFromKey_lt _ _ c a).mp hlift
      have hca_ne : ¬ c = a := fun h => hac h.symm
      by_cases hrac' : (R v).rel a c
      · exfalso

        have h_a : liftBump R a c v a = 2 := by
          unfold liftBump; rw [if_pos rfl, if_pos hrac']
        have h_c : liftBump R a c v c = 1 := by
          unfold liftBump
          rw [if_neg hca_ne, if_pos rfl, if_pos hrac']
        rw [h_a, h_c] at hkey
        nlinarith [baseKey_lt a, baseKey_lt c]
      · exact hrac'

    unfold liftTriple
    apply bumped_lt (liftBumpTriple R a b c v)
    show liftBumpTriple R a b c v a < liftBumpTriple R a b c v c
    unfold liftBumpTriple
    have hca_ne : ¬ c = a := fun h => hac h.symm
    have hcb_ne : ¬ c = b := fun h => hbc h.symm
    rw [if_pos rfl]
    rw [if_neg hca_ne, if_neg hcb_ne, if_pos rfl]
    rw [if_neg hnotrac]
    have hnotnotrac : ¬ ¬ ¬ (R v).rel a c := fun h => h hnotrac

    have hrac_neg : ¬ (R v).rel a c := hnotrac
    rw [if_pos hrac_neg]

    by_cases hrab : (R v).rel a b
    ·
      have hrca : (R v).rel c a := by
        rcases (R v).total a c with h | h
        · exact absurd h hnotrac
        · exact h
      have hrcb : (R v).rel c b := (R v).trans c a b hrca hrab
      have hnotrbc : ¬ (R v).rel b c := by
        intro hbcr
        exact hbc ((R v).antisymm b c hbcr hrcb)
      rw [if_pos hrab, if_pos hnotrbc]
      omega
    · rw [if_neg hrab]
      split_ifs <;> omega
  ·
    exfalso
    by_cases hya : y = a
    · rw [hya] at hlift; exact (liftPair R a c v).lt_irrefl a hlift
    ·
      have hkey_lt : baseKey a + Fintype.card A * liftBump R a c v a
                    < baseKey y + Fintype.card A * liftBump R a c v y := by
        unfold liftPair at hlift
        exact (prefFromKey_lt _ _ y a).mp hlift
      have hlift_y : liftBump R a c v y = 0 := by
        unfold liftBump
        rw [if_neg hya, if_neg hyc]
      rw [hlift_y] at hkey_lt
      have hlift_a_pos : 1 ≤ liftBump R a c v a := by
        unfold liftBump
        rw [if_pos rfl]
        split_ifs <;> omega
      nlinarith [baseKey_lt y, baseKey_lt a]

theorem Frel_trans [Fintype V] [Fintype A] [DecidableEq A]
    {f : SCF V A} (hSP : StrategyProof f) (hSurj : Surjective' f)
    {R : Profile V A} {a b c : A}
    (hab : Frel f R a b) (hbc : Frel f R b c) : Frel f R a c := by
  rcases hab with rfl | ⟨hab_ne, hab_eq⟩
  · exact hbc
  rcases hbc with rfl | ⟨hbc_ne, hbc_eq⟩
  · exact Or.inr ⟨hab_ne, hab_eq⟩
  by_cases hac : a = c
  · rw [hac]; exact Or.inl rfl
  refine Or.inr ⟨hac, ?_⟩

  have hT_winner :=
    liftTriple_winner_in_triple hSP hSurj R hab_ne hac hbc_ne

  have hT_ne_b : f (liftTriple R a b c) ≠ b := by
    intro hfTb
    have hMaskin : f (liftPair R a b) = b :=
      maskin_monotone hSP hfTb
        (fun v y hy => liftTriple_above_b_supset R hab_ne hbc_ne v y hy)
    exact hab_ne (hab_eq.symm.trans hMaskin)

  have hT_ne_c : f (liftTriple R a b c) ≠ c := by
    intro hfTc
    have hMaskin : f (liftPair R b c) = c :=
      maskin_monotone hSP hfTc
        (fun v y hy => liftTriple_above_c_supset R hab_ne hac hbc_ne v y hy)
    exact hbc_ne (hbc_eq.symm.trans hMaskin)

  have hT_eq_a : f (liftTriple R a b c) = a := by
    rcases hT_winner with h | h | h
    · exact h
    · exact absurd h hT_ne_b
    · exact absurd h hT_ne_c

  exact maskin_monotone hSP hT_eq_a
    (fun v y hy => liftTriple_above_a_supset R hab_ne hac hbc_ne v y hy)

end PhaseCFoundation

def prefFromArrow {A : Type u} (p : Arrow.Pref A) : Pref A :=
  { rel := p.rel, refl := p.refl, trans := p.trans,
    total := p.total, antisymm := p.antisymm, decRel := p.decRel }

def profileFromArrow {V A : Type u} (R : Arrow.Profile V A) : Profile V A :=
  fun v => prefFromArrow (R v)

def prefToArrow {A : Type u} (p : Pref A) : Arrow.Pref A :=
  { rel := p.rel, refl := p.refl, trans := p.trans,
    total := p.total, antisymm := p.antisymm, decRel := p.decRel }

theorem prefFromArrow_prefToArrow {A : Type u} (p : Pref A) :
    prefFromArrow (prefToArrow p) = p := by
  cases p
  rfl

theorem profileFromArrow_toArrow {V A : Type u} (R : Profile V A) :
    profileFromArrow (fun v => prefToArrow (R v)) = R := by
  funext v
  exact prefFromArrow_prefToArrow (R v)

noncomputable def F [Fintype V] [Fintype A] [DecidableEq A]
    (f : SCF V A) (hSP : StrategyProof f) (hSurj : Surjective' f) :
    Arrow.SWF V A := fun ArrowR =>
  let R : Profile V A := profileFromArrow ArrowR
  prefToArrow
    { rel := Frel f R
      refl := Frel_refl f R
      trans := fun a b c hab hbc => Frel_trans hSP hSurj hab hbc
      total := Frel_total hSP hSurj R
      antisymm := fun a b hab hba => Frel_antisymm R a b hab hba
      decRel := fun a b => Frel_decidable f R a b }

theorem F_pareto [Fintype V] [Fintype A] [DecidableEq A] [Nonempty V]
    {f : SCF V A} (hSP : StrategyProof f) (hSurj : Surjective' f) :
    Arrow.Pareto (F f hSP hSurj) := by
  intro ArrowR a b hlt
  let R : Profile V A := profileFromArrow ArrowR
  have hpareto : ∀ v, (R v).lt a b := fun v => hlt v
  have hFrel : Frel f R a b := Frel_pareto hSP hSurj R a b hpareto
  refine ⟨hFrel, ?_⟩
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  exact (hlt v).2

theorem F_iia [Fintype V] [Fintype A] [DecidableEq A]
    {f : SCF V A} (hSP : StrategyProof f) (hSurj : Surjective' f) :
    Arrow.IIA (F f hSP hSurj) := by
  intro ArrowR ArrowR' a b hagree
  let R : Profile V A := profileFromArrow ArrowR
  let R' : Profile V A := profileFromArrow ArrowR'
  exact Frel_IIA R R' a b (fun v => hagree v)

theorem dictator_transfer [Fintype V] [Fintype A] [DecidableEq A]
    {f : SCF V A} (hSP : StrategyProof f) (hSurj : Surjective' f)
    {d : V}
    (hd : Arrow.Dictator (F f hSP hSurj) d) :
    Dictator f d := by
  intro R a
  by_contra hne

  have hltAd : (R d).lt a (f R) := by
    refine ⟨?_, ?_⟩
    · rcases (R d).total (f R) a with h | h
      · exact absurd h hne
      · exact h
    · intro heq
      apply hne
      rw [heq]
      exact (R d).refl (f R)

  let ArrowR : Arrow.Profile V A := fun v => prefToArrow (R v)

  have hArrowLt : (ArrowR d).lt a (f R) :=
    ⟨hltAd.1, hltAd.2⟩

  have hFlt : (F f hSP hSurj ArrowR).lt a (f R) :=
    hd ArrowR a (f R) hArrowLt

  have hRrec : profileFromArrow ArrowR = R :=
    profileFromArrow_toArrow R
  have hFrel : Frel f R a (f R) := by

    have step : Frel f (profileFromArrow ArrowR) a (f R) := hFlt.1
    rw [hRrec] at step
    exact step
  have hane : a ≠ f R := hFlt.2
  rcases hFrel with hae | ⟨_, hflift⟩
  · exact hane hae

  have hMaskin : f (liftPair R a (f R)) = f R := by
    refine maskin_monotone hSP rfl ?_
    intro v y hy

    by_cases hya : y = a
    · rw [hya] at hy ⊢

      have hrel : (R v).rel a (f R) :=
        (liftPair_pair_matches R hane v).mp hy.1
      exact ⟨hrel, hane⟩
    · exfalso
      by_cases hyf : y = f R
      · rw [hyf] at hy; exact (liftPair R a (f R) v).lt_irrefl (f R) hy
      ·
        have hkey : baseKey (f R) + Fintype.card A * liftBump R a (f R) v (f R)
                    < baseKey y + Fintype.card A * liftBump R a (f R) v y := by
          unfold liftPair at hy
          exact (prefFromKey_lt _ _ y (f R)).mp hy
        have hlift_y : liftBump R a (f R) v y = 0 := by
          unfold liftBump
          rw [if_neg hya, if_neg hyf]
        rw [hlift_y] at hkey
        have hlift_fR_pos : 1 ≤ liftBump R a (f R) v (f R) := by
          unfold liftBump
          have hfR_a : ¬ (f R) = a := fun h => hane h.symm
          rw [if_neg hfR_a, if_pos rfl]
          split_ifs <;> omega
        nlinarith [baseKey_lt y, baseKey_lt (f R)]

  rw [hflift] at hMaskin
  exact hane hMaskin

theorem gibbard_satterthwaite
    {V A : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype A]
    (hcard : 3 ≤ Fintype.card A)
    (f : SCF V A) (hSP : StrategyProof f) (hSurj : Surjective' f) :
    Dictatorial f := by
  classical
  have hF_dict : Arrow.Dictatorial (F f hSP hSurj) :=
    Arrow.arrow_impossibility V A hcard (F f hSP hSurj)
      (F_pareto hSP hSurj) (F_iia hSP hSurj)
  obtain ⟨d, hd⟩ := hF_dict
  exact ⟨d, dictator_transfer hSP hSurj hd⟩

section ConstantSCF

variable (a₀ : A)

def constSCF : SCF V A := fun _ => a₀

theorem constSCF_strategyProof :
    StrategyProof (V := V) (constSCF a₀) := by
  intro R v p'

  show ¬ (R v).lt (constSCF a₀ (Function.update R v p'))
        (constSCF a₀ R)
  simp only [constSCF]
  exact (R v).lt_irrefl a₀

theorem constSCF_not_surjective
    [Nonempty V]
    {a₁ : A} (hne : a₁ ≠ a₀) :
    ¬ Surjective' (V := V) (constSCF a₀) := by
  intro hsurj
  obtain ⟨R, hR⟩ := hsurj a₁

  simp only [constSCF] at hR
  exact hne hR.symm

end ConstantSCF

section BoolInstance

example :
    StrategyProof (V := Fin 3) (constSCF (true : Bool))
    ∧ ¬ Surjective' (V := Fin 3) (constSCF (true : Bool)) :=
  ⟨constSCF_strategyProof (V := Fin 3) true,
    constSCF_not_surjective (V := Fin 3) true
      (a₁ := false) (by decide)⟩

end BoolInstance

end GibbardSatterthwaite
end

namespace SharpBounds

open GibbardSatterthwaite

private def preferenceOfPerm {m : ℕ} (r : Equiv.Perm (Fin m)) : Pref (Fin m) where
  rel a b := r b ≤ r a
  refl _ := le_rfl
  trans _ _ _ hab hbc := hbc.trans hab
  total _ _ := le_total _ _
  antisymm _ _ hab hba := r.injective (le_antisymm hba hab)
  decRel a b := inferInstanceAs (Decidable (r b ≤ r a))

private theorem preferenceOfPerm_lt {m : ℕ} (r : Equiv.Perm (Fin m)) (a b : Fin m) :
    (preferenceOfPerm r).lt a b ↔ r b < r a := by
  change (r b ≤ r a ∧ a ≠ b) ↔ r b < r a
  exact ⟨fun h => lt_of_le_of_ne h.1 (fun e => h.2 (r.injective e).symm),
    fun h => ⟨h.le, fun e => by subst e; exact (lt_irrefl _ h)⟩⟩

private noncomputable def below {m : ℕ} (p : Pref (Fin m)) (a : Fin m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (p.lt a)

private theorem mem_below {m : ℕ} (p : Pref (Fin m)) (a b : Fin m) : b ∈ below p a ↔ p.lt a b := by
  classical
  simp [below]

private theorem below_card_lt {m : ℕ} (p : Pref (Fin m)) {a b : Fin m} (h : p.lt a b) :
    (below p b).card < (below p a).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro c hc
    have hc' := (mem_below p b c).mp hc
    exact (mem_below p a c).mpr ⟨p.trans a b c h.1 hc'.1, fun e =>
      h.2 (p.antisymm a b h.1 (e.symm ▸ hc'.1))⟩
  · intro he
    have hb := (mem_below p a b).mpr h
    rw [← he] at hb
    exact p.lt_irrefl b ((mem_below p b b).mp hb)

private noncomputable def rankMap {m : ℕ} (p : Pref (Fin m)) (a : Fin m) : Fin m :=
  ⟨(below p a).card, by
    have hlt : (below p a).card < (Finset.univ : Finset (Fin m)).card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun e => ?_⟩
      exact p.lt_irrefl a ((mem_below p a a).mp (e.symm ▸ Finset.mem_univ a))
    simpa using hlt⟩

private theorem rankMap_injective {m : ℕ} (p : Pref (Fin m)) : Function.Injective (rankMap p) := by
  intro a b h
  by_contra! hab
  have hcard : (below p a).card = (below p b).card := congrArg Fin.val h
  rcases p.total a b with hab' | hba'
  · exact (Nat.ne_of_lt (below_card_lt p ⟨hab', hab⟩)) hcard.symm
  · exact (Nat.ne_of_lt (below_card_lt p ⟨hba', hab.symm⟩)) hcard

private noncomputable def rankPerm {m : ℕ} (p : Pref (Fin m)) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (rankMap p) ⟨rankMap_injective p, Finite.injective_iff_surjective.mp (rankMap_injective p)⟩

private theorem rankPerm_lt {m : ℕ} (p : Pref (Fin m)) (a b : Fin m) :
    rankPerm p b < rankPerm p a ↔ p.lt a b := by
  change (below p b).card < (below p a).card ↔ p.lt a b
  refine ⟨fun h => ?_, below_card_lt p⟩
  have hab : a ≠ b := fun e => by subst e; exact lt_irrefl _ h
  rcases p.total a b with hab' | hba'
  · exact ⟨hab', hab⟩
  · exact ((not_lt_of_ge (below_card_lt p ⟨hba', hab.symm⟩).le) h).elim

private theorem rankPerm_preferenceOfPerm {m : ℕ} (r : Equiv.Perm (Fin m)) :
    rankPerm (preferenceOfPerm r) = r := by
  ext a
  change (below (preferenceOfPerm r) a).card = (r a).val
  have heq : below (preferenceOfPerm r) a = (Finset.Iio (r a)).map r.symm.toEmbedding := by
    ext b
    rw [mem_below, preferenceOfPerm_lt, Finset.mem_map]
    constructor
    · intro h
      exact ⟨r b, Finset.mem_Iio.mpr h, r.symm_apply_apply _⟩
    · rintro ⟨c, hc, h⟩
      change r.symm c = b at h
      rw [← h, r.apply_symm_apply]
      exact Finset.mem_Iio.mp hc
  rw [heq, Finset.card_map, Fin.card_Iio]

theorem target_theorem : target_conjecture := by
  classical
  intro n m hn hm f hs hsp
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let ranks (P : Profile (Fin n) (Fin m)) (i : Fin n) := rankPerm (P i)
  let rule : SCF (Fin n) (Fin m) := fun P => f (ranks P)
  have hround (P : Fin n → Equiv.Perm (Fin m)) : ranks (fun i => preferenceOfPerm (P i)) = P :=
    funext (fun i => rankPerm_preferenceOfPerm (P i))
  have hrs : Surjective' rule := by
    intro a
    obtain ⟨P, hP⟩ := hs a
    refine ⟨fun i => preferenceOfPerm (P i), ?_⟩
    change f (ranks (fun i => preferenceOfPerm (P i))) = a
    rwa [hround]
  have hrsp : StrategyProof rule := by
    unfold isStrategyProof at hsp
    intro R i r' hbad
    have hup : ranks (Function.update R i r') = Function.update (ranks R) i (rankPerm r') := by
      ext j
      by_cases h : j = i <;> simp [ranks, h]
    apply hsp (ranks R) i (rankPerm r')
    have hlt := (rankPerm_lt (R i) _ _).mpr hbad
    change (ranks R i) (f (ranks R)) < (ranks R i) (f (ranks (Function.update R i r'))) at hlt
    simpa only [prefersOver, hup] using hlt
  obtain ⟨d, hd⟩ := gibbard_satterthwaite (show 3 ≤ Fintype.card (Fin m) by simpa using hm) rule hrsp hrs
  refine ⟨d, fun P a ha => ?_⟩
  have h := hd (fun i => preferenceOfPerm (P i)) a
  change (P d) a ≤ (P d) (f (ranks (fun i => preferenceOfPerm (P i)))) at h
  rw [hround] at h
  exact lt_of_le_of_ne h (fun e => ha ((P d).injective e))

end SharpBounds

#print axioms SharpBounds.target_theorem

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 AB Support

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

end Proof

theorem voter_coalescence_induction_ok : GibbardSatterthwaiteDag.Specs.VoterCoalescenceInductionWitnessSpec := by
  intro _ n hn _ m hm f honto hsp
  exact Proof.SharpBounds.target_theorem (n + 1) m (by omega) hm f honto hsp

end GibbardSatterthwaiteDag.VoterCoalescenceInductionWitness
