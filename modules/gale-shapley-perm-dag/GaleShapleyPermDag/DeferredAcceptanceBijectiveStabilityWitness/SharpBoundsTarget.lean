-- The accepted proof from CrowdSharp module record #5325 has the same locked statement.
import GaleShapleyPermDag.Specs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

open scoped Classical

namespace GaleShapleyPermDag.DeferredAcceptanceBijectiveStabilityWitness


theorem da_bijective_stable_ok : GaleShapleyPermDag.Specs.DeferredAcceptanceBijectiveStabilityWitnessSpec := by
  classical
  intro n P R _ _ _
  -- A receiver holds at most one proposer, and each proposer is held at most once.
  -- Proposal histories are prefixes, and every tried receiver holds someone at least as good.
  let admissible (tried : Finset (Fin n × Fin n)) (hold : Fin n → Option (Fin n)) :=
    (∀ v v' a, hold v = some a → hold v' = some a → v = v') ∧
    (∀ v a, hold v = some a → (a,v) ∈ tried) ∧
    (∀ a v w, (a,v) ∈ tried → P a w < P a v → (a,w) ∈ tried) ∧
    (∀ a v, (a,v) ∈ tried → ∃ t, hold v = some t ∧ R v t ≤ R v a)
  let states : Finset (Finset (Fin n × Fin n) × (Fin n → Option (Fin n))) :=
    Finset.univ.filter (fun s => admissible s.1 s.2)
  have hinit : states.Nonempty := ⟨(∅, fun _ => none), by simp [states, admissible]⟩
  obtain ⟨⟨tried, hold⟩, hstate, hmax⟩ := Finset.exists_max_image states
    (fun s => s.1.card) hinit
  obtain ⟨huniq, hheld, hprefix, hbest⟩ := (Finset.mem_filter.mp hstate).2
  have hfull : ∀ a : Fin n, ∃ v : Fin n, hold v = some a := by
    by_contra! hn
    obtain ⟨a, hfree⟩ := hn
    have hleft : ∃ v : Fin n, (a,v) ∉ tried := by
      by_contra! h
      choose partner hpartner _ using fun v => hbest a v (h v)
      have hinj : Function.Injective partner := by
        intro v w he
        exact huniq v w (partner v) (hpartner v) (he.symm ▸ hpartner w)
      obtain ⟨v, hv⟩ := Finite.surjective_of_injective hinj a
      exact hfree v ((hpartner v).trans (congrArg some hv))
    let unseen := Finset.univ.filter (fun v : Fin n => (a,v) ∉ tried)
    have hunseen : unseen.Nonempty := by
      obtain ⟨v,hv⟩ := hleft
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
    obtain ⟨v, hv, hfirst⟩ := Finset.exists_min_image unseen (P a) hunseen
    have hnot := (Finset.mem_filter.mp hv).2
    let accept := ∀ t, hold v = some t → R v a < R v t
    let next := if accept then Function.update hold v (some a) else hold
    have hother (w : Fin n) (hw : w ≠ v) : next w = hold w := by
      by_cases hc : accept <;> simp [next, hc, Function.update_of_ne hw]
    have hbetter (t : Fin n) (ht : hold v = some t) :
        ∃ s, next v = some s ∧ R v s ≤ R v t := by
      by_cases hc : accept
      · exact ⟨a, by simp [next,hc], (hc t ht).le⟩
      · exact ⟨t, by simpa [next,hc] using ht, le_rfl⟩
    have hnew : ∃ t, next v = some t ∧ R v t ≤ R v a := by
      by_cases hc : accept
      · exact ⟨a, by simp [next,hc], le_rfl⟩
      · have hw : ∃ t, hold v = some t ∧ R v t ≤ R v a := by
          simpa only [accept, not_forall, not_imp, not_lt, exists_prop] using hc
        obtain ⟨t, ht, hle⟩ := hw
        exact ⟨t, by simpa [next,hc] using ht, hle⟩
    have hnewState : admissible (insert (a,v) tried) next := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro w z t hw hz
        by_cases ht : t = a
        · subst t
          have atV (j : Fin n) (hj : next j = some a) : j = v := by
            by_contra hne
            exact hfree j ((hother j hne).symm.trans hj)
          exact (atV w hw).trans (atV z hz).symm
        · have old (j : Fin n) (hj : next j = some t) : hold j = some t := by
            by_cases hc : accept
            · have hne : j ≠ v := by
                intro he
                subst j
                exact ht (by simpa [next,hc] using hj.symm)
              exact (hother j hne).symm.trans hj
            · simpa [next,hc] using hj
          exact huniq w z t (old w hw) (old z hz)
      · intro w t hw
        by_cases he : w = v
        · subst w
          by_cases hc : accept
          · have ht : t = a := by simpa [next,hc] using hw.symm
            subst t
            exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hheld v t (by simpa [next,hc] using hw))
        · exact Finset.mem_insert_of_mem (hheld w t ((hother w he).symm.trans hw))
      · intro t w z hw hprefer
        rcases Finset.mem_insert.mp hw with he | he
        · have hat : t = a := congrArg Prod.fst he
          have hwv : w = v := congrArg Prod.snd he
          subst t
          subst w
          by_cases hz : (a,z) ∈ tried
          · exact Finset.mem_insert_of_mem hz
          · exact False.elim ((not_lt_of_ge (hfirst z
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩))) hprefer)
        · exact Finset.mem_insert_of_mem (hprefix t w z he hprefer)
      · intro t w hw
        rcases Finset.mem_insert.mp hw with he | he
        · have hat : t = a := congrArg Prod.fst he
          have hwv : w = v := congrArg Prod.snd he
          subst t
          subst w
          exact hnew
        · obtain ⟨s, hs, hsle⟩ := hbest t w he
          by_cases hwv : w = v
          · subst w
            obtain ⟨s', hs', hle⟩ := hbetter s hs
            exact ⟨s',hs',hle.trans hsle⟩
          · exact ⟨s,(hother w hwv).trans hs,hsle⟩
    have hmem : (insert (a,v) tried,next) ∈ states :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnewState⟩
    have hn := hmax _ hmem
    change (insert (a,v) tried).card ≤ tried.card at hn
    rw [Finset.card_insert_of_notMem hnot] at hn
    omega
  choose μ hμ using hfull
  have hinj : Function.Injective μ := by
    intro a b he
    exact Option.some.inj (((hμ a).symm.trans (congrArg hold he)).trans (hμ b))
  refine ⟨μ, ⟨hinj, Finite.surjective_of_injective hinj⟩, ?_⟩
  rintro ⟨a, v, b, hb, hp, hr⟩
  have htried := hprefix a (μ a) v (hheld (μ a) a (hμ a)) hp
  obtain ⟨t, ht, hle⟩ := hbest a v htried
  have hbt : b = t := Option.some.inj ((hb ▸ (hμ b).symm).trans ht)
  exact (not_lt_of_ge (hbt.symm ▸ hle)) hr

end GaleShapleyPermDag.DeferredAcceptanceBijectiveStabilityWitness
