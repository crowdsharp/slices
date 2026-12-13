import GyarfasLehelTreesDag.Specs
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Star

open scoped Classical
namespace GyarfasLehelTreesDag.PathReduction

theorem spanning_path_of_degree_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hd : ∀ v, G.degree v ≤ 2) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ∀ x, x ∈ p.support := by
  let := hc.nonempty
  obtain ⟨u, v, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have closed : ∀ {x y}, x ∈ p.support → G.Adj x y → y ∈ p.support := by
    intro x y hx hxy
    by_contra hy
    have hu : x ≠ u := by
      rintro rfl
      have h := hmax _ _ (p.cons hxy.symm) (hp.cons hy)
      rw [SimpleGraph.Walk.length_cons] at h
      omega
    have hv : x ≠ v := by
      rintro rfl
      have h := hmax _ _ (p.concat hxy) (hp.concat hy hxy)
      rw [SimpleGraph.Walk.length_concat] at h
      omega
    let i := p.support.idxOf x
    have hi : i ≤ p.length := by
      have h := List.idxOf_lt_length_of_mem hx
      rw [p.length_support] at h
      exact Nat.lt_succ_iff.mp h
    have hix : p.getVert i = x := p.getVert_support_idxOf hx
    have hi0 : 0 < i := by
      by_contra h
      have he : i = 0 := by omega
      exact hu (by simpa [he] using hix.symm)
    have hil : i < p.length := by
      by_contra h
      have he : i = p.length := by omega
      exact hv (by simpa [he] using hix.symm)
    let prev := p.getVert (i - 1)
    let next := p.getVert (i + 1)
    have hpAdj : G.Adj x prev := by
      have h := (p.adj_getVert_succ (i := i - 1) (by omega)).symm
      rwa [show i - 1 + 1 = i by omega, hix] at h
    have hnAdj : G.Adj x next := by
      have h := p.adj_getVert_succ hil
      rwa [hix] at h
    have hpn : prev ≠ next := by
      intro h
      have he := hp.getVert_injOn (show i - 1 ≤ p.length by omega)
        (show i + 1 ≤ p.length by omega) h
      omega
    have hyp : y ≠ prev := by
      rintro rfl
      exact hy (p.getVert_mem_support _)
    have hyn : y ≠ next := by
      rintro rfl
      exact hy (p.getVert_mem_support _)
    have hsub : ({y, prev, next} : Finset V) ⊆ G.neighborFinset x := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hxy
      · exact (G.mem_neighborFinset _ _).mpr hpAdj
      · exact (G.mem_neighborFinset _ _).mpr hnAdj
    have hcard := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree] at hcard
    have hthree : ({y, prev, next} : Finset V).card = 3 := by
      simp [hyp, hyn, hpn]
    rw [hthree] at hcard
    exact (by omega : ¬ 3 ≤ 2) (hcard.trans (hd x))
  have follow : ∀ {a b} (_ : G.Walk a b), a ∈ p.support → b ∈ p.support := by
    intro a b w
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (closed ha h)
  refine ⟨u, v, p, hp, fun x => ?_⟩
  obtain ⟨w, _⟩ := hc.exists_isPath u x
  exact follow w p.start_mem_support

theorem path_iso_of_tree_degree_le_two {n : ℕ} (G : SimpleGraph (Fin n))
    (ht : GyarfasLehelTreesDag.Specs.isFiniteTree G)
    (hd : ∀ v, G.degree v ≤ 2) : Nonempty (SimpleGraph.pathGraph n ≃g G) := by
  classical
  obtain ⟨u, v, p, hp, hall⟩ := spanning_path_of_degree_le_two G ht.1 hd
  let H := p.toSubgraph
  have hspan : H.IsSpanning := SimpleGraph.Subgraph.isSpanning_iff.mpr <| Set.eq_univ_of_forall fun x => p.mem_verts_toSubgraph.mpr (hall x)
  let e : SimpleGraph.pathGraph (p.length + 1) ≃g H.spanningCoe := hp.pathGraphIsoToSubgraph.trans (H.spanningCoeEquivCoeOfSpanning hspan).symm
  have hn : p.length + 1 = n := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e.toEquiv
  have hsub : H.spanningCoe.edgeSet ⊆ G.edgeSet := SimpleGraph.edgeSet_mono H.spanningCoe_le
  have hnum : H.spanningCoe.edgeSet.ncard = G.edgeSet.ncard := by
    rw [H.edgeSet_spanningCoe, p.edgeSet_toSubgraph, hp.isTrail.ncard_edgeSet]
    have h := ht.2
    simp only [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at h
    omega
  have he : H.spanningCoe.edgeSet = G.edgeSet :=
    Set.eq_of_subset_of_ncard_le hsub hnum.ge
  have hG : H.spanningCoe = G := SimpleGraph.edgeSet_injective he
  exact ⟨Eq.mp (congrArg₂ (fun m J => SimpleGraph.pathGraph m ≃g J) hn hG) e⟩

end GyarfasLehelTreesDag.PathReduction


namespace GyarfasLehelTreesDag.AllPathsOrStarsGyarfasLehelEliminator

private def modelAdj (star : Bool) {k : ℕ} (u v : Fin k) : Prop :=
  if star then (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
  else u.val + 1 = v.val ∨ v.val + 1 = u.val

private def topLabel (star : Bool) (n j : ℕ) : ℕ :=
  if star then (if j = 0 then n - 1 else j - 1)
  else (if j % 2 = 0 then j / 2 else n - 1 - j / 2)

private theorem top_lt (star : Bool) {n j : ℕ} (hj : j < n) :
    topLabel star n j < n := by
  cases star <;> simp only [topLabel, Bool.false_eq_true, ite_false, ite_true]
  all_goals split <;> omega

private theorem top_inj (star : Bool) {n j i : ℕ} (hj : j < n) (hi : i < n)
    (h : topLabel star n j = topLabel star n i) : j = i := by
  cases star <;> simp only [topLabel, Bool.false_eq_true, ite_false, ite_true] at h
  all_goals split at h <;> split at h <;> omega

private theorem top_edge (star : Bool) {n : ℕ} {u v : Fin n} (h : modelAdj star u v) :
    n ≤ topLabel star n u.val + topLabel star n v.val + 1 ∧
      (if star then topLabel star n u.val = n - 1 ∨ topLabel star n v.val = n - 1
       else topLabel star n u.val + topLabel star n v.val ≤ n) := by
  have hu := u.isLt
  have hv := v.isLt
  cases star <;> simp only [modelAdj, topLabel, Bool.false_eq_true, ite_false, ite_true] at *
  · split <;> split <;> omega
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
      omega
    · simp [h1, h2]
      omega

private def eligible (n k : ℕ) : Prop := k ≤ n ∧ k % 2 = n % 2

private def Pack (n : ℕ) (star : ℕ → Bool) : Prop :=
  ∃ f : ∀ k, Fin k → ℕ,
    (∀ k, eligible n k → ∀ u, f k u < n) ∧
    (∀ k, eligible n k → Function.Injective (f k)) ∧
    (∀ k, eligible n k → ∀ u v, modelAdj (star k) u v → n ≤ f k u + f k v + 1) ∧
    (∀ k l, eligible n k → eligible n l → k ≠ l →
      ∀ u v a b, modelAdj (star k) u v → modelAdj (star l) a b →
        ¬ ((f k u = f l a ∧ f k v = f l b) ∨ (f k u = f l b ∧ f k v = f l a)))

private theorem boundary_disjoint (star : Bool) {n a b c d : ℕ} (hc : c < n - 2)
    (hd : d < n - 2) (hcd : n - 2 ≤ c + d + 1)
    (hab : if star then a = n - 1 ∨ b = n - 1 else a + b ≤ n) :
    let step := if star then 1 else 2
    ¬ ((a = c + step ∧ b = d + step) ∨ (a = d + step ∧ b = c + step)) := by
  cases star <;> simp only [Bool.false_eq_true, ite_false, ite_true] at * <;> omega

private theorem upper_pack (star : ℕ → Bool) (n : ℕ) : Pack n star := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let step := if star n then 1 else 2
    have hstep : 1 ≤ step ∧ step ≤ 2 := by unfold step; split <;> omega
    have older {k} (hk : eligible n k) (hne : k ≠ n) :
        2 ≤ n ∧ eligible (n - 2) k := by
      unfold eligible at *
      omega
    by_cases hs : n < 2
    · have onlyTop {k} (hk : eligible n k) : k = n := by
        unfold eligible at hk
        omega
      refine ⟨fun k u => topLabel (star k) k u.val, ?_, ?_, ?_, ?_⟩
      · intro k hk u
        have := onlyTop hk
        subst k
        exact top_lt _ u.isLt
      · intro k hk u v huv
        apply Fin.ext
        exact top_inj _ u.isLt v.isLt huv
      · intro k hk u v huv
        have := onlyTop hk
        subst k
        exact (top_edge _ huv).1
      · intro k l hk hl hkl
        exact (hkl ((onlyTop hk).trans (onlyTop hl).symm)).elim
    · obtain ⟨g, hglt, hginj, hgedge, hgdisj⟩ := ih (n - 2) (by omega)
      let f : ∀ k, Fin k → ℕ := fun k u =>
        if k = n then topLabel (star k) k u.val else g k u + step
      refine ⟨f, ?_, ?_, ?_, ?_⟩
      · intro k hk u
        by_cases h : k = n
        · subst k
          simpa [f] using top_lt (star n) u.isLt
        · have hg := hglt k (older hk h).2 u
          simp only [f, ite_eq_right h]
          omega
      · intro k hk u v huv
        by_cases h : k = n
        · subst k
          simp only [f, ite_eq_left rfl] at huv
          exact Fin.ext (top_inj _ u.isLt v.isLt huv)
        · simp only [f, ite_eq_right h] at huv
          exact hginj k (older hk h).2 (by omega)
      · intro k hk u v huv
        by_cases h : k = n
        · subst k
          simpa [f] using (top_edge _ huv).1
        · have hg := hgedge k (older hk h).2 u v huv
          simp only [f, ite_eq_right h]
          omega
      · intro k l hk hl hkl u v a b huv hab
        by_cases hkn : k = n
        · subst k
          have hln : l ≠ n := Ne.symm hkl
          have hl' := (older hl hln).2
          simpa only [f, ite_eq_left rfl, ite_eq_right hln, step] using
            boundary_disjoint (star n) (hglt l hl' a) (hglt l hl' b)
              (hgedge l hl' a b hab) (top_edge _ huv).2
        · by_cases hln : l = n
          · subst l
            have hk' := (older hk hkn).2
            simp only [f, ite_eq_left rfl, ite_eq_right hkn]
            intro h
            apply boundary_disjoint (star n) (hglt k hk' u) (hglt k hk' v)
              (hgedge k hk' u v huv) (top_edge _ hab).2
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1.symm, h2.symm⟩
            · exact Or.inr ⟨h2.symm, h1.symm⟩
          · simp only [f, ite_eq_right hkn, ite_eq_right hln]
            intro h
            apply hgdisj k l (older hk hkn).2 (older hl hln).2 hkl u v a b huv hab
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr ⟨by omega, by omega⟩


private theorem mixed_pack (n : ℕ) (star : ℕ → Bool) :
    ∃ f : ∀ k, Fin k → ℕ,
      (∀ k, k ≤ n → ∀ u, f k u < n) ∧
      (∀ k, k ≤ n → Function.Injective (f k)) ∧
      (∀ k l, k ≤ n → l ≤ n → k ≠ l →
        ∀ u v a b, modelAdj (star k) u v → modelAdj (star l) a b →
          ¬ ((f k u = f l a ∧ f k v = f l b) ∨ (f k u = f l b ∧ f k v = f l a))) := by
  classical
  obtain ⟨f, hflt, hfi, hfe, hfd⟩ := upper_pack star n
  obtain ⟨g, hglt, hgi, hge, hgd⟩ := upper_pack star (n - 1)
  have low {k} (hk : k ≤ n) (hp : k % 2 ≠ n % 2) : eligible (n - 1) k := by
    unfold eligible
    omega
  let q : ∀ k, Fin k → ℕ := fun k u =>
    if k % 2 = n % 2 then f k u else n - 2 - g k u
  refine ⟨q, ?_, ?_, ?_⟩
  · intro k hk u
    by_cases h : k % 2 = n % 2
    · simpa [q, h] using hflt k ⟨hk, h⟩ u
    · have hu := u.isLt
      simp only [q, ite_eq_right h]
      omega
  · intro k hk u v huv
    by_cases h : k % 2 = n % 2
    · exact hfi k ⟨hk, h⟩ (by simpa [q, h] using huv)
    · have hl := low hk h
      have hu := hglt k hl u
      have hv := hglt k hl v
      simp only [q, ite_eq_right h] at huv
      exact hgi k hl (by omega)
  · intro k l hk hl hkl u v a b huv hab
    by_cases hp : k % 2 = n % 2
    · by_cases hr : l % 2 = n % 2
      · simpa [q, hp, hr] using hfd k l ⟨hk, hp⟩ ⟨hl, hr⟩ hkl u v a b huv hab
      · have hf := hfe k ⟨hk, hp⟩ u v huv
        have h := low hl hr
        have ha := hglt l h a
        have hb := hglt l h b
        have hg := hge l h a b hab
        simp only [q, ite_eq_left hp, ite_eq_right hr]
        omega
    · have h := low hk hp
      have hu := hglt k h u
      have hv := hglt k h v
      by_cases hr : l % 2 = n % 2
      · have hf := hfe l ⟨hl, hr⟩ a b hab
        have hg := hge k h u v huv
        simp only [q, ite_eq_right hp, ite_eq_left hr]
        omega
      · have hl' := low hl hr
        have ha := hglt l hl' a
        have hb := hglt l hl' b
        simp only [q, ite_eq_right hp, ite_eq_right hr]
        intro he
        apply hgd k l h hl' hkl u v a b huv hab
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩



open scoped Classical
open GyarfasLehelTreesDag.Specs

/-- The two parity classes occupy disjoint halves of the complete graph, following Zaks–Liu. -/
theorem paths_or_stars_gl_ok : AllPathsOrStarsGyarfasLehelEliminatorSpec := by
  classical
  intro n T ht hshape
  have relabelExists (k : Fin n) :
      ∃ (star : Bool) (e : Fin (k.val + 1) ≃ Fin (k.val + 1)),
      ∀ u v, (T k).Adj u v → modelAdj star (e u) (e v) := by
    rcases hshape k with hd | ⟨hub, hhub⟩
    · obtain ⟨iso⟩ := GyarfasLehelTreesDag.PathReduction.path_iso_of_tree_degree_le_two (T k) (ht k) hd
      exact ⟨false, iso.symm.toEquiv, fun u v h => SimpleGraph.pathGraph_adj.mp (iso.symm.map_rel_iff.mpr h)⟩
    · let z : Fin (k.val + 1) := 0
      let e := Equiv.swap hub z
      have hzero : e hub = z := Equiv.swap_apply_left hub z
      have hnotzero (x : Fin (k.val + 1)) (hx : x ≠ hub) : (e x).val ≠ 0 := by
        intro he
        exact hx (e.injective (hzero ▸ Fin.ext he))
      have hle : SimpleGraph.starGraph hub ≤ T k :=
        SimpleGraph.starGraph_le_iff.mpr fun v hv => hhub v hv.symm
      have hcard : (SimpleGraph.starGraph hub).edgeFinset.card + 1 = k.val + 1 := by
        simpa only [Fintype.card_fin] using (SimpleGraph.isTree_starGraph hub).card_edgeFinset
      have htcard := (ht k).2
      have heq : SimpleGraph.starGraph hub = T k :=
        SimpleGraph.edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le
          (SimpleGraph.edgeFinset_mono hle) (by omega))
      refine ⟨true, e, fun u v h => ?_⟩
      rw [← heq] at h
      obtain ⟨hne, hh⟩ := SimpleGraph.starGraph_adj.mp h
      change ((e u).val = 0 ∧ (e v).val ≠ 0) ∨ ((e v).val = 0 ∧ (e u).val ≠ 0)
      rcases hh with rfl | rfl
      · exact Or.inl ⟨congrArg Fin.val hzero, hnotzero v hne.symm⟩
      · exact Or.inr ⟨congrArg Fin.val hzero, hnotzero u hne⟩
  choose shape relabel hrel using relabelExists
  let shapeAtOrder (m : ℕ) : Bool :=
    if h : 0 < m ∧ m ≤ n then shape ⟨m - 1, by omega⟩ else false
  have orderShape (k : Fin n) : shapeAtOrder (k.val + 1) = shape k := by
    have hvalid : 0 < k.val + 1 ∧ k.val + 1 ≤ n := ⟨by omega, k.isLt⟩
    simp [shapeAtOrder, hvalid]
  have orderedAdj (k : Fin n) (u v) (h : (T k).Adj u v) :
      modelAdj (shapeAtOrder (k.val + 1)) (relabel k u) (relabel k v) := by
    rw [orderShape]
    exact hrel k u v h
  obtain ⟨f, hlt, hinj, hdisj⟩ := mixed_pack n shapeAtOrder
  let emb (k : Fin n) (u : Fin (k.val + 1)) : Fin n :=
    ⟨f (k.val + 1) (relabel k u), hlt (k.val + 1) k.isLt (relabel k u)⟩
  refine ⟨emb, ?_, ?_⟩
  · intro k u v h
    exact (relabel k).injective (hinj (k.val + 1) k.isLt (congrArg Fin.val h))
  · intro i j u v a b hne huv hab he
    have horder : i.val + 1 ≠ j.val + 1 := fun h => hne (Fin.ext (by omega))
    apply hdisj (i.val + 1) (j.val + 1) i.isLt j.isLt horder
      _ _ _ _ (orderedAdj i u v huv) (orderedAdj j a b hab)
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
    · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩

end GyarfasLehelTreesDag.AllPathsOrStarsGyarfasLehelEliminator
