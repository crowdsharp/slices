import ThomassenLineGraphDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open scoped Classical

namespace ThomassenLineGraphDag.EdgeCounts9To14ChvatalErdosLineGraphEliminator

open ThomassenLineGraphDag.Specs

def incidenceGraph {m : ℕ} (E : Fin m → Finset ℕ) : SimpleGraph (Fin m) where
  Adj u v := areIncidentEdges (E u) (E v)
  symm := ⟨fun {_ _} h => ⟨h.1.symm, by simpa only [Finset.inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def FourConnected {m : ℕ} (G : SimpleGraph (Fin m)) : Prop :=
  ∀ S : Finset (Fin m), S.card < 4 → ∀ x y : Fin m, x ∉ S → y ∉ S →
    Relation.ReflTransGen (fun a b => a ∉ S ∧ b ∉ S ∧ G.Adj a b) x y

theorem degree_ge_four {m : ℕ} {G : SimpleGraph (Fin m)}
    (hm : 5 ≤ m) (hc : FourConnected G) (v : Fin m) :
    4 ≤ (Finset.univ.filter (G.Adj v)).card := by
  let S : Finset (Fin m) := Finset.univ.filter (G.Adj v)
  by_contra h
  have hS : S.card < 4 := Nat.lt_of_not_ge h
  have hv : v ∉ S := by simp [S]
  obtain ⟨w, hw⟩ : ∃ w : Fin m, w ∉ insert v S := by
    by_contra he
    push Not at he
    have hfull := Finset.eq_univ_of_forall he
    have hcard := Finset.card_insert_le v S
    rw [hfull, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hwS : w ∉ S := fun hw' => hw (Finset.mem_insert_of_mem hw')
  have hwv : w ≠ v := fun hEq => hw (hEq ▸ Finset.mem_insert_self _ _)
  have hreach := hc S hS v w hv hwS
  have impossible (y : Fin m)
      (hpath : Relation.ReflTransGen (fun a b => a ∉ S ∧ b ∉ S ∧ G.Adj a b) v y) :
      y = v := by
    induction hpath with
    | refl => rfl
    | tail _ edge ih =>
      rcases ih with rfl
      exact (edge.2.1 (by simp [S, edge.2.2])).elim
  exact hwv (impossible w hreach)

theorem independent_size_le_four {m : ℕ} (E : Fin m → Finset ℕ)
    (hm : 5 ≤ m) (hm14 : m ≤ 14) (hcard : ∀ i, (E i).card = 2)
    (hinj : Function.Injective E) (hc : FourConnected (incidenceGraph E))
    (I : Finset (Fin m))
    (hI : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ (incidenceGraph E).Adj u v) : I.card ≤ 4 := by
  classical
  let G := incidenceGraph E
  let J := Finset.univ \ I
  let B (u v : Fin m) : ℕ := if G.Adj u v then 1 else 0
  have hrow (u : Fin m) (hu : u ∈ I) : 4 ≤ ∑ v ∈ J, B u v := by
    have hsub : Finset.univ.filter (G.Adj u) ⊆ J.filter (G.Adj u) := by
      intro v hv
      have ha := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ha⟩
      exact fun h => hI u hu v h ha.ne ha
    have hr := (degree_ge_four hm hc u).trans (Finset.card_le_card hsub)
    simpa [B] using hr
  have hcol (v : Fin m) : (∑ u ∈ I, B u v) ≤ 2 := by
    let T := I.filter (fun u => G.Adj u v)
    have hint : ∀ u ∈ T, ∃ k, k ∈ E u ∧ k ∈ E v := by
      intro u hu
      have h : areIncidentEdges (E u) (E v) := (Finset.mem_filter.mp hu).2
      obtain ⟨k, hk⟩ := h.2
      exact ⟨k, Finset.mem_inter.mp hk⟩
    let e (u : T) := Classical.choose (hint u u.property)
    have he (u : T) : e u ∈ E u ∧ e u ∈ E v := Classical.choose_spec (hint u u.property)
    have hle : T.card ≤ (E v).card := by
      apply Finset.card_le_card_of_injective (f := fun u : T => (⟨e u, (he u).2⟩ : E v))
      intro a b hab
      apply Subtype.ext
      by_contra hne
      have heq : e a = e b := congrArg Subtype.val hab
      have hcommon : (E a ∩ E b).Nonempty :=
        ⟨e a, Finset.mem_inter.mpr ⟨(he a).1, heq.symm ▸ (he b).1⟩⟩
      exact hI a (Finset.mem_filter.mp a.property).1 b (Finset.mem_filter.mp b.property).1 hne
        ⟨fun he' => hne (hinj he'), hcommon⟩
    rw [hcard v] at hle
    simpa [B, T] using hle
  have hcount : I.card * 4 ≤ J.card * 2 := calc
    I.card * 4 = ∑ _ ∈ I, (4 : ℕ) := by simp
    _ ≤ ∑ u ∈ I, ∑ v ∈ J, B u v := Finset.sum_le_sum hrow
    _ = ∑ v ∈ J, ∑ u ∈ I, B u v := Finset.sum_comm
    _ ≤ ∑ _ ∈ J, (2 : ℕ) := Finset.sum_le_sum fun v _ => hcol v
    _ = J.card * 2 := by simp
  have hsize : J.card + I.card = m := by
    simp [J, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)]
  omega

private theorem disjoint_tails_of_exterior_path {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (q : G.Walk v u) (hp : p.IsPath) (hq : q.IsPath)
    (hx : ∀ x ∈ p.support, x ∈ q.support → x = u ∨ x = v) :
    p.support.tail.Disjoint q.support.tail := by
  have hu : u ∉ p.support.tail := by
    have h := hp.support_nodup
    rw [← p.cons_tail_support] at h
    exact (List.nodup_cons.mp h).1
  have hv : v ∉ q.support.tail := by
    have h := hq.support_nodup
    rw [← q.cons_tail_support] at h
    exact (List.nodup_cons.mp h).1
  rw [List.disjoint_left]
  intro x hx₁ hx₂
  rcases hx x (List.mem_of_mem_tail hx₁) (List.mem_of_mem_tail hx₂) with rfl | rfl
  · exact hu hx₁
  · exact hv hx₂

theorem longer_cycle_of_consecutive_attachments {V : Type*} {G : SimpleGraph V} {u v : V}
    (a : G.Walk u v) (b : G.Walk v u) (p : G.Walk u v)
    (hc : (a.append b).IsCycle) (ha : a.length = 1) (hp : p.IsPath) (hplen : 1 < p.length)
    (hpout : ∀ x ∈ p.support, x ∈ (a.append b).support → x = u ∨ x = v) :
    ∃ q : G.Walk u u, q.IsCycle ∧ (a.append b).length < q.length := by
  have ha' : ¬ a.Nil := by
    intro hz
    have hlen := SimpleGraph.Walk.length_eq_zero_iff.mpr hz
    omega
  have hb := hc.isPath_of_append_right ha'
  have h := disjoint_tails_of_exterior_path p b hp hb fun x hx hy =>
    hpout x hx ((SimpleGraph.Walk.mem_support_append_iff a b).mpr (Or.inr hy))
  exact ⟨p.append b, hp.isCycle_append hb h (Or.inl hplen), by
    simp only [SimpleGraph.Walk.length_append]; omega⟩

theorem longer_cycle_of_successor_chord {V : Type*} {G : SimpleGraph V} {u v : V}
    (a : G.Walk u v) (b : G.Walk v u) (p : G.Walk u v)
    (hc : (a.append b).IsCycle) (huv : u ≠ v) (hp : p.IsPath) (hplen : 1 < p.length)
    (hpout : ∀ x ∈ p.support, x ∈ (a.append b).support → x = u ∨ x = v)
    (hchord : G.Adj a.snd b.snd) :
    ∃ q : G.Walk u u, q.IsCycle ∧ (a.append b).length < q.length := by
  have ha : ¬ a.Nil := SimpleGraph.Walk.not_nil_of_ne huv
  have hb : ¬ b.Nil := SimpleGraph.Walk.not_nil_of_ne huv.symm
  have hnd := hc.support_nodup
  rw [SimpleGraph.Walk.tail_support_append] at hnd
  obtain ⟨hna, hnb, hsep⟩ := List.nodup_append'.mp hnd
  let q := (a.tail.reverse.concat hchord).append b.tail
  have hsupp : q.support = a.support.tail.reverse ++ b.support.tail := by
    change ((a.tail.reverse.concat hchord).append b.tail).support = _
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_concat,
      List.append_assoc]
    change a.tail.reverse.support ++ (b.snd :: b.tail.support.tail) = _
    rw [b.tail.cons_tail_support, SimpleGraph.Walk.support_reverse,
      a.support_tail_of_not_nil ha, b.support_tail_of_not_nil hb]
  have hq : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hsupp, List.nodup_append']
    exact ⟨List.nodup_reverse.mpr hna, hnb, List.disjoint_reverse_left.mpr hsep⟩
  have h := disjoint_tails_of_exterior_path p q hp hq fun x hx hy => by
    apply hpout x hx
    rw [hsupp, List.mem_append, List.mem_reverse] at hy
    apply (SimpleGraph.Walk.mem_support_append_iff a b).mpr
    exact hy.imp List.mem_of_mem_tail List.mem_of_mem_tail
  refine ⟨p.append q, hp.isCycle_append hq h (Or.inl hplen), ?_⟩
  have hlen : q.length = (a.length - 1) + 1 + (b.length - 1) := by
    simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
      SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_tail]
  have hapos := a.length_tail_add_one ha
  have hbpos := b.length_tail_add_one hb
  rw [SimpleGraph.Walk.length_tail] at hapos hbpos
  simp only [SimpleGraph.Walk.length_append, hlen]
  omega

private theorem cycle_dart_fst_injective {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) :
    Set.InjOn (fun d : G.Dart => d.fst) {d | d ∈ p.darts} := by
  have hnd : (p.darts.map (fun d => d.fst)).Nodup := p.map_fst_darts ▸ hp.nodup_dropLast_support
  exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hnd)).mp hnd

private theorem cycle_dart_snd_injective {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) :
    Set.InjOn (fun d : G.Dart => d.snd) {d | d ∈ p.darts} := by
  have hnd : (p.darts.map (fun d => d.snd)).Nodup := p.map_snd_darts ▸ hp.support_nodup
  exact (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hnd)).mp hnd

private theorem exterior_path_from_attachments {V : Type*} {G : SimpleGraph V} {u v : V}
    {P : Set V} (hu : u ∈ P) (hv : v ∈ P) (hne : u ≠ v)
    {x y : {z : V // z ∉ P}} (hux : G.Adj u x.val) (hvy : G.Adj v y.val)
    (hconn : (G.induce {z : V | z ∉ P}).Reachable x y) :
    ∃ p : G.Walk u v, p.IsPath ∧ 1 < p.length ∧
      ∀ z ∈ p.support, z ∈ P → z = u ∨ z = v := by
  obtain ⟨p, hpath⟩ := hconn.exists_isPath
  let incl : G.induce {z : V | z ∉ P} →g G :=
    { toFun := Subtype.val, map_rel' := fun h => h }
  let w := p.map incl
  have hw : w.IsPath := hpath.map Subtype.val_injective
  have hin (z : V) (hz : z ∈ w.support) : z ∉ P := by
    rw [SimpleGraph.Walk.support_map] at hz
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
    exact a.property
  let q := (w.cons hux).concat hvy.symm
  have hfirst := hw.cons (fun h => hin u h hu) (h := hux)
  have hlast : v ∉ (w.cons hux).support := by
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
    exact ⟨hne.symm, fun h => hin v h hv⟩
  have hq := hfirst.concat hlast hvy.symm
  refine ⟨q, hq, ?_, ?_⟩
  · simp only [q, SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_cons]
    omega
  · intro z hz hzP
    change z ∈ ((w.cons hux).concat hvy.symm).support at hz
    simp only [SimpleGraph.Walk.support_concat, SimpleGraph.Walk.support_cons,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with (rfl | hwz) | rfl
    · exact Or.inl rfl
    · exact (hin z hwz hzP).elim
    · exact Or.inr rfl

theorem longest_cycle_attachment_successors {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hc : c.IsCycle)
    (hmax : ∀ (v : V) (q : G.Walk v v), q.IsCycle → q.length ≤ c.length)
    (A : Finset V) (hA : ∀ x ∈ A, x ∈ c.support)
    (outside : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      ∃ p : G.Walk x y, p.IsPath ∧ 1 < p.length ∧
        ∀ z ∈ p.support, z ∈ c.support → z = x ∨ z = y) :
    ∃ nxt : V → V,
      Set.InjOn nxt (↑A : Set V) ∧ (∀ x ∈ A, nxt x ∈ c.support) ∧
      (∀ x ∈ A, nxt x ∉ A) ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ G.Adj (nxt x) (nxt y)) := by
  classical
  let nxt (x : V) : V := if hx : x ∈ c.support then (c.rotate x hx).snd else x
  let dart (x : V) (hx : x ∈ c.support) :=
    (c.rotate x hx).firstDart (hc.rotate hx).not_nil
  have hd (x : V) (hx : x ∈ c.support) : dart x hx ∈ c.darts :=
    ((c.rotate_darts x hx).perm.mem_iff).mp (SimpleGraph.Walk.firstDart_mem_darts _)
  have hdnext (x : V) (hx : x ∈ c.support) : (dart x hx).snd = nxt x := by
    simp [dart, nxt, hx]
  have hine (x : V) (hx : x ∈ c.support) : x ≠ nxt x := by
    have he := (dart x hx).adj
    change G.Adj x (dart x hx).snd at he
    rw [hdnext x hx] at he
    exact he.ne
  have hnext (x : V) (hx : x ∈ c.support) : nxt x ∈ c.support := by
    rw [← hdnext x hx]
    have hm : (dart x hx).snd ∈ c.darts.map (fun d : G.Dart => d.snd) :=
      List.mem_map.mpr ⟨dart x hx, hd x hx, rfl⟩
    rw [c.map_snd_darts] at hm
    exact List.mem_of_mem_tail hm
  have next_unique {x y : V} (p : G.Walk x y) (hn : ¬ p.Nil)
      (hx : x ∈ c.support) (hp : p.firstDart hn ∈ c.darts) : p.snd = nxt x := by
    have he := cycle_dart_fst_injective c hc hp (hd x hx) rfl
    exact (congrArg (fun d : G.Dart => d.snd) he).trans (hdnext x hx)
  have parts (x y : V) (hx : x ∈ c.support) (hy : y ∈ c.support) (hxy : x ≠ y) :
      ∃ (a : G.Walk x y) (b : G.Walk y x),
        (a.append b).IsCycle ∧ (a.append b).length = c.length ∧
        (∀ z, z ∈ (a.append b).support ↔ z ∈ c.support) ∧ a.snd = nxt x ∧ b.snd = nxt y := by
    let q := c.rotate x hx
    have hy' : y ∈ q.support := (c.mem_support_rotate_iff x hx).mpr hy
    let a := q.takeUntil y hy'
    let b := q.dropUntil y hy'
    have hq : a.append b = q := q.take_spec hy'
    have hqcyc := hc.rotate hx
    have ha : ¬ a.Nil := SimpleGraph.Walk.not_nil_of_ne hxy
    have hb : ¬ b.Nil := SimpleGraph.Walk.not_nil_of_ne hxy.symm
    have hdarts : a.darts ++ b.darts = q.darts := by
      rw [← SimpleGraph.Walk.darts_append, hq]
    have link {d : G.Dart} (h : d ∈ a.darts ∨ d ∈ b.darts) : d ∈ c.darts := by
      apply (c.rotate_darts x hx).perm.mem_iff.mp
      rw [← hdarts, List.mem_append]
      exact h
    refine ⟨a, b, ?_, ?_, ?_, next_unique a ha hx (link (Or.inl (SimpleGraph.Walk.firstDart_mem_darts ha))),
      next_unique b hb hy (link (Or.inr (SimpleGraph.Walk.firstDart_mem_darts hb)))⟩
    · rwa [hq]
    · rw [hq, SimpleGraph.Walk.length_rotate]
    · intro z
      rw [hq, SimpleGraph.Walk.mem_support_rotate_iff]
  refine ⟨nxt, ?_, fun x hx => hnext x (hA x hx), ?_, ?_⟩
  · intro x hx y hy he
    have hX := hA x hx
    have hY := hA y hy
    have h := cycle_dart_snd_injective c hc (hd x hX) (hd y hY)
      ((hdnext x hX).trans (he.trans (hdnext y hY).symm))
    exact congrArg (fun d : G.Dart => d.fst) h
  · intro x hx hy
    have hne := hine x (hA x hx)
    obtain ⟨a, b, hab, hlen, hsup, hsa, _⟩ := parts x (nxt x) (hA x hx) (hA (nxt x) hy) hne
    have haf := hab.isPath_of_append_left (SimpleGraph.Walk.not_nil_of_ne hne.symm)
    have hapos := SimpleGraph.Walk.not_nil_iff_lt_length.mp (SimpleGraph.Walk.not_nil_of_ne (p := a) hne)
    have hau : a.length = 1 := (haf.getVert_injOn (show a.length ≤ a.length from le_rfl)
      (show 1 ≤ a.length from hapos) (a.getVert_length.trans hsa.symm))
    obtain ⟨p, hp, hp2, hpo⟩ := outside x hx (nxt x) hy hne
    obtain ⟨q, hq, hlong⟩ := longer_cycle_of_consecutive_attachments a b p hab hau hp hp2
      (fun z hz hc' => hpo z hz ((hsup z).mp hc'))
    exact (not_lt_of_ge (hmax _ q hq)) (hlen ▸ hlong)
  · intro x hx y hy hxy h
    obtain ⟨a, b, hab, hlen, hsup, hsa, hsb⟩ := parts x y (hA x hx) (hA y hy) hxy
    obtain ⟨p, hp, hp2, hpo⟩ := outside x hx y hy hxy
    obtain ⟨q, hq, hlong⟩ := longer_cycle_of_successor_chord a b p hab hxy hp hp2
      (fun z hz hc' => hpo z hz ((hsup z).mp hc')) (by rwa [hsa, hsb])
    exact (not_lt_of_ge (hmax _ q hq)) (hlen ▸ hlong)

private theorem fourConnected_connected {m : ℕ} {G : SimpleGraph (Fin m)}
    (hm : 5 ≤ m) (hf : FourConnected G) : G.Connected := by
  let : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  constructor
  intro x y
  rw [SimpleGraph.reachable_iff_reflTransGen]
  let R (a b : Fin m) : Prop := a ∉ (∅ : Finset (Fin m)) ∧ b ∉ (∅ : Finset (Fin m)) ∧ G.Adj a b
  have h : Relation.ReflTransGen R x y := hf ∅ (by simp) x y (by simp) (by simp)
  exact Relation.ReflTransGen.mono (r := R) (p := G.Adj) (fun _ _ he => he.2.2) x y h

private theorem fourConnected_has_cycle {m : ℕ} {G : SimpleGraph (Fin m)}
    (hm : 5 ≤ m) (hf : FourConnected G) : ∃ (x : Fin m) (c : G.Walk x x), c.IsCycle := by
  classical
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  let : Nontrivial (Fin m) := ⟨⟨a, b, fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩⟩
  apply SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp
  intro hacyc
  have ht : G.IsTree := ⟨fourConnected_connected hm hf, hacyc⟩
  obtain ⟨x, hx⟩ := ht.exists_vert_degree_one_of_nontrivial
  have hge := degree_ge_four hm hf x
  rw [← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree, hx] at hge
  omega

private theorem exists_longest_cycle {V : Type*} [Finite V] {G : SimpleGraph V}
    (hex : ∃ (x : V) (c : G.Walk x x), c.IsCycle) :
    ∃ (x : V) (c : G.Walk x x) (_ : c.IsCycle),
      ∀ (y : V) (p : G.Walk y y), p.IsCycle → p.length ≤ c.length := by
  let s : Set ℕ := {k | ∃ (y : V) (p : G.Walk y y), p.IsCycle ∧ p.length = k}
  have hfinite : s.Finite := Set.Finite.subset (Set.finite_le_nat (Nat.card V))
    (fun k ⟨_, _, hp, he⟩ => he ▸ hp.length_le_natCard)
  obtain ⟨u, w, hw⟩ := hex
  obtain ⟨k, ⟨x, c, hc, he⟩, hmax⟩ := hfinite.exists_maximal ⟨w.length, u, w, hw, rfl⟩
  refine ⟨x, c, hc, fun y p hp => ?_⟩
  have h := hmax (show p.length ∈ s from ⟨y, p, hp, rfl⟩)
  omega

private theorem cyclic_label_of_spanning_cycle {m : ℕ} {G : SimpleGraph (Fin m)} {u : Fin m}
    (c : G.Walk u u) (hc : c.IsCycle) (hspan : ∀ v, v ∈ c.support) :
    ∃ e : Fin m ≃ Fin m, ∀ i j : Fin m, j.val = (i.val + 1) % m → G.Adj (e i) (e j) := by
  let f (i : Fin c.length) := c.getVert i.val
  have hfinj : Function.Injective f := by
    intro i j h
    exact Fin.ext (hc.getVert_injOn' (show i.val ≤ c.length - 1 by have := i.isLt; omega)
      (show j.val ≤ c.length - 1 by have := j.isLt; omega) h)
  have hfsurj : Function.Surjective f := by
    intro v
    obtain ⟨k, he, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hspan v)
    by_cases ht : k = c.length
    · refine ⟨⟨0, by have := hc.three_le_length; omega⟩, ?_⟩
      rw [ht, SimpleGraph.Walk.getVert_length] at he
      exact c.getVert_zero.trans he
    · exact ⟨⟨k, by omega⟩, he⟩
  let e := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  have hsize : c.length = m := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  let cast : Fin m ≃ Fin c.length :=
    ⟨fun a => a.cast hsize.symm, fun a => a.cast hsize, fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩
  refine ⟨cast.trans e, fun i j hj => ?_⟩
  change G.Adj (c.getVert i.val) (c.getVert j.val)
  have adj := c.adj_getVert_succ (i := i.val) ((congrArg (i.val < ·) hsize).mpr i.isLt)
  by_cases hi : i.val + 1 = m
  · rw [hi, Nat.mod_self] at hj
    rw [hj, SimpleGraph.Walk.getVert_zero]
    have hend : c.getVert (i.val + 1) = u :=
      (congrArg c.getVert (hi.trans hsize.symm)).trans c.getVert_length
    rwa [hend] at adj
  · rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)] at hj
    rwa [hj]

theorem fourConnected_cycle_of_independent_bound {m : ℕ} {G : SimpleGraph (Fin m)}
    (hm : 5 ≤ m) (hconn : FourConnected G)
    (hind : ∀ I : Finset (Fin m),
      (∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ G.Adj a b) → I.card ≤ 4) :
    ∃ cyc : Fin m ≃ Fin m, ∀ i j : Fin m,
      j.val = (i.val + 1) % m → G.Adj (cyc i) (cyc j) := by
  classical
  obtain ⟨u, c, hc, hmax⟩ := exists_longest_cycle (fourConnected_has_cycle hm hconn)
  apply cyclic_label_of_spanning_cycle c hc
  by_contra! hmissing
  obtain ⟨w, hw⟩ := hmissing
  let P : Set (Fin m) := {z | z ∈ c.support}
  let H := G.induce {z | z ∉ P}
  let z₀ : {z : Fin m // z ∉ P} := ⟨w, hw⟩
  let T (x : Fin m) : Prop := ∃ hx : x ∉ P, H.Reachable z₀ ⟨x, hx⟩
  have hT₀ : T w := ⟨hw, SimpleGraph.Reachable.refl _⟩
  let A := c.support.toFinset.filter (fun x => ∃ y, T y ∧ G.Adj x y)
  have hA (x : Fin m) (hx : x ∈ A) : x ∈ c.support :=
    List.mem_toFinset.mp (Finset.mem_filter.mp hx).1
  have exterior (x : Fin m) (hx : x ∈ A) (y : Fin m) (hy : y ∈ A) (hne : x ≠ y) :
      ∃ p : G.Walk x y, p.IsPath ∧ 1 < p.length ∧
        ∀ z ∈ p.support, z ∈ c.support → z = x ∨ z = y := by
    obtain ⟨a, ⟨ha, hreachA⟩, hadjA⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨b, ⟨hb, hreachB⟩, hadjB⟩ := (Finset.mem_filter.mp hy).2
    exact exterior_path_from_attachments (P := P) (hA x hx) (hA y hy) hne hadjA hadjB
      (hreachA.symm.trans hreachB)
  obtain ⟨next, hi, hnext, hnot, hpair⟩ := longest_cycle_attachment_successors c hc hmax A hA exterior
  have step (x y : Fin m) (hx : T x) (hy : y ∉ A) (hxy : G.Adj x y) : T y := by
    have hyP : y ∉ P := by
      intro hp
      exact hy (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp, x, hx, hxy.symm⟩)
    obtain ⟨hxP, hr⟩ := hx
    exact ⟨hyP, hr.trans (show H.Adj ⟨x, hxP⟩ ⟨y, hyP⟩ from hxy).reachable⟩
  have hA4 : 4 ≤ A.card := by
    by_contra hsmall
    have hwA : w ∉ A := fun h => hw (hA w h)
    obtain ⟨t, htC, htA⟩ : ∃ t ∈ c.support, t ∉ A := by
      by_cases hu : u ∈ A
      · exact ⟨next u, hnext u hu, hnot u hu⟩
      · exact ⟨u, c.start_mem_support, hu⟩
    have hr := hconn A (by omega) w t hwA htA
    have hprop (y : Fin m) (hh : Relation.ReflTransGen
        (fun a b => a ∉ A ∧ b ∉ A ∧ G.Adj a b) w y) : T y := by
      induction hh with
      | refl => exact hT₀
      | tail _ edge ih => exact step _ _ ih edge.2.1 edge.2.2
    exact (hprop t hr).1 htC
  let B := A.image next
  have hwB : w ∉ B := by
    intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    exact hw (he ▸ hnext x hx)
  have nonadjacent_root (x : Fin m) (hx : x ∈ A) : ¬ G.Adj w (next x) := by
    intro he
    exact hnot x hx (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hnext x hx), w, hT₀, he.symm⟩)
  have hbound : (insert w B).card ≤ 4 := by
    apply hind
    intro a ha b hb hne
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hne rfl).elim
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        exact nonadjacent_root y hy
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      rcases Finset.mem_insert.mp hb with rfl | hb
      · intro he
        exact nonadjacent_root x hx he.symm
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        exact hpair x hx y hy (fun h => hne (congrArg next h))
  rw [Finset.card_insert_of_notMem hwB, Finset.card_image_of_injOn hi] at hbound
  omega

theorem m9_to_14_ce_linegraph_ok : EdgeCounts9To14ChvatalErdosLineGraphEliminatorSpec := by
  intro m hm E _ hmax hcard hinj hconn
  exact fourConnected_cycle_of_independent_bound (G := incidenceGraph E) hm hconn
    (fun I hi => independent_size_le_four E hm hmax hcard hinj hconn I hi)

end ThomassenLineGraphDag.EdgeCounts9To14ChvatalErdosLineGraphEliminator
