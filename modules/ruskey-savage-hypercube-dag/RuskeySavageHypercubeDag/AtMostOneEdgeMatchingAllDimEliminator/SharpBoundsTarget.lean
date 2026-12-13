import RuskeySavageHypercubeDag.Specs
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace RuskeySavageHypercubeDag.AtMostOneEdgeMatchingAllDimEliminator

private theorem edge_iff {d : ℕ} {u v : Fin d → Bool} :
    Specs.isHypercubeEdge u v ↔ ∃ i, u i ≠ v i ∧ ∀ j, j ≠ i → u j = v j := by
  classical
  unfold Specs.isHypercubeEdge
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_, fun j hj => ?_⟩
    · have hm : i ∈ Finset.univ.filter (fun j => u j ≠ v j) := by rw [hi]; simp
      exact (Finset.mem_filter.mp hm).2
    · by_contra hne
      have hm : j ∈ Finset.univ.filter (fun j => u j ≠ v j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [hi, Finset.mem_singleton] at hm
      exact hj hm
  · rintro ⟨i, hi, hrest⟩
    refine ⟨i, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · subst j
      simp [hi]
    · simp [hji, hrest j hji]

private theorem edge_same_head {d : ℕ} (b : Bool) {u v : Fin d → Bool}
    (h : Specs.isHypercubeEdge u v) : Specs.isHypercubeEdge (Fin.cons b u) (Fin.cons b v) := by
  obtain ⟨i, hi, hrest⟩ := edge_iff.mp h
  refine edge_iff.mpr ⟨i.succ, by simpa, ?_⟩
  intro j
  refine Fin.cases (by simp) (fun k hk => ?_) j
  simpa using hrest k (fun e => hk (congrArg Fin.succ e))

private theorem edge_flip_head {d : ℕ} (u : Fin d → Bool) {a b : Bool} (h : a ≠ b) :
    Specs.isHypercubeEdge (Fin.cons a u) (Fin.cons b u) := by
  apply edge_iff.mpr
  refine ⟨0, by simpa, ?_⟩
  intro j
  exact Fin.cases (by simp) (fun _ _ => by simp) j

private theorem edge_symm {d : ℕ} {u v : Fin d → Bool} (h : Specs.isHypercubeEdge u v) :
    Specs.isHypercubeEdge v u := by
  obtain ⟨i, hi, hrest⟩ := edge_iff.mp h
  exact edge_iff.mpr ⟨i, hi.symm, fun j hj => (hrest j hj).symm⟩

private def reflect {m d : ℕ} (f : Fin m ≃ (Fin d → Bool)) :
    Fin (m + m) ≃ (Fin (d + 1) → Bool) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr f (Fin.revPerm.trans f)).trans
    ((Equiv.boolProdEquivSum (Fin d → Bool)).symm.trans (Fin.consEquiv fun _ => Bool)))

private theorem reflect_left {m d : ℕ} (f : Fin m ≃ (Fin d → Bool)) (i : Fin m) :
    reflect f (Fin.castAdd m i) = Fin.cons false (f i) := by
  simp [reflect, Fin.consEquiv]

private theorem reflect_right {m d : ℕ} (f : Fin m ≃ (Fin d → Bool)) (i : Fin m) :
    reflect f (Fin.natAdd m i) = Fin.cons true (f i.rev) := by
  simp only [reflect, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

private theorem reflect_path {m d : ℕ} (f : Fin m ≃ (Fin d → Bool))
    (hpath : ∀ i j : Fin m, j.val = i.val + 1 → Specs.isHypercubeEdge (f i) (f j))
    (i j : Fin (m + m)) (h : j.val = i.val + 1) :
    Specs.isHypercubeEdge (reflect f i) (reflect f j) := by
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j
  · simp only [finSumFinEquiv_apply_left, reflect_left]
    exact edge_same_head false (hpath i j h)
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd] at h
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, reflect_left, reflect_right]
    have e : j.rev = i := Fin.ext (by have := i.isLt; simp [Fin.val_rev]; omega)
    rw [e]
    exact edge_flip_head _ (by decide)
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd] at h
    have := j.isLt
    omega
  · simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at h
    simp only [finSumFinEquiv_apply_right, reflect_right]
    have hrev : i.rev.val = j.rev.val + 1 := by
      have := j.isLt
      simp [Fin.val_rev]
      omega
    exact edge_same_head true (edge_symm (hpath j.rev i.rev hrev))

private theorem reflect_wrap {m d : ℕ} (f : Fin m ≃ (Fin d → Bool))
    (i j : Fin (m + m)) (hi : i.val + 1 = m + m) (hj : j.val = 0) :
    Specs.isHypercubeEdge (reflect f i) (reflect f j) := by
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i
  · simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hi
    have := i.isLt
    omega
  · simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at hi
    rcases j with j | j
    · simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hj
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, reflect_left, reflect_right]
      have e : i.rev = j := Fin.ext (by simp [Fin.val_rev]; omega)
      rw [e]
      exact edge_flip_head _ (by decide)
    · simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at hj
      have := i.isLt
      omega

private theorem reflectedOrdering (d : ℕ) :
    ∃ f : Fin (2 ^ d) ≃ (Fin d → Bool),
      (∀ i j : Fin (2 ^ d), j.val = i.val + 1 → Specs.isHypercubeEdge (f i) (f j)) ∧
      (0 < d → ∀ i j : Fin (2 ^ d), i.val + 1 = 2 ^ d → j.val = 0 →
        Specs.isHypercubeEdge (f i) (f j)) := by
  induction d with
  | zero =>
    let e : Fin (2 ^ 0) ≃ (Fin 0 → Bool) :=
      ⟨fun _ => Fin.elim0, fun _ => ⟨0, by decide⟩,
        fun i => Fin.ext (by have hi := i.isLt; norm_num at hi ⊢),
        fun f => funext fun i => Fin.elim0 i⟩
    refine ⟨e, ?_, by omega⟩
    intro i j h
    have hj := j.isLt
    norm_num at hj
    omega
  | succ d ih =>
    rw [pow_succ, Nat.mul_two]
    obtain ⟨f, hpath, _⟩ := ih
    exact ⟨reflect f, reflect_path f hpath, fun _ => reflect_wrap f⟩

private theorem directedEdgeTransitive {d : ℕ} {a b x y : Fin d → Bool}
    (hab : Specs.isHypercubeEdge a b) (hxy : Specs.isHypercubeEdge x y) :
    ∃ t : Equiv.Perm (Fin d → Bool), t a = x ∧ t b = y ∧
      ∀ u v, Specs.isHypercubeEdge u v → Specs.isHypercubeEdge (t u) (t v) := by
  obtain ⟨i, hi, ahi⟩ := edge_iff.mp hab
  obtain ⟨j, hj, xhj⟩ := edge_iff.mp hxy
  let π : Equiv.Perm (Fin d) := Equiv.swap j i
  have hπ : π j = i := Equiv.swap_apply_left _ _
  let coord : Equiv.Perm (Fin d → Bool) :=
    ⟨fun u k => u (π k), fun u k => u (π.symm k),
       fun u => funext fun k => by simp, fun u => funext fun k => by simp⟩
  let toggle (u : Fin d → Bool) (k : Fin d) :=
    if a (π k) = x k then u k else !(u k)
  have invol : Function.Involutive toggle := by
    intro u
    funext k
    by_cases h : a (π k) = x k <;> simp [toggle, h]
  let t := coord.trans (Function.Involutive.toPerm toggle invol)
  have eqv (u v : Fin d → Bool) (k : Fin d) :
      t u k = t v k ↔ u (π k) = v (π k) := by
    change toggle (fun s => u (π s)) k = toggle (fun s => v (π s)) k ↔ _
    by_cases h : a (π k) = x k <;> simp [toggle, h]
  have routes_a : t a = x := by
    funext k
    change (if a (π k) = x k then a (π k) else !(a (π k))) = x k
    cases ha : a (π k) <;> cases hx : x k <;> simp [ha,hx]
  have routes_b : t b = y := by
    funext k
    by_cases hkj : k = j
    · subst k
      have hdiff : t b j ≠ x j := by
        intro h
        have ha : t a j = x j := congrArg (fun u : Fin d → Bool => u j) routes_a
        have hb := (eqv a b j).mp (ha.trans h.symm)
        rw [hπ] at hb
        exact hi hb
      cases h1 : t b j <;> cases h2 : x j <;> cases h3 : y j <;>
        simp_all
    · have hki : π k ≠ i := fun e => hkj (π.injective (e.trans hπ.symm))
      have h0 : t a k = t b k := (eqv a b k).mpr (ahi _ hki)
      have h1 : t a k = x k := congrArg (fun u : Fin d → Bool => u k) routes_a
      exact h0.symm.trans (h1.trans (xhj _ hkj))
  refine ⟨t,routes_a,routes_b,?_⟩
  intro u v huv
  obtain ⟨k, hk, hrest⟩ := edge_iff.mp huv
  refine edge_iff.mpr ⟨π.symm k, ?_, ?_⟩
  · intro h
    have hh := (eqv u v (π.symm k)).mp h
    exact hk (by simpa using hh)
  · intro l hl
    apply (eqv u v l).mpr
    exact hrest _ (fun e => hl (π.eq_symm_apply.mpr e))
theorem single_edge_hypercube_ham_ok : RuskeySavageHypercubeDag.Specs.AtMostOneEdgeMatchingAllDimEliminatorSpec := by
  intro d hd M hM hEdges
  classical
  have gray : Specs.EmptyMatchingReflectedGrayCodeEliminatorSpec := by
    intro d hd
    obtain ⟨f, hpath, hwrap⟩ := reflectedOrdering d
    refine ⟨Equiv.refl _, f, ?_⟩
    intro i j h
    change Specs.isHypercubeEdge (f i) (f j)
    by_cases hlt : i.val + 1 < 2 ^ d
    · exact hpath i j (h.trans (Nat.mod_eq_of_lt hlt))
    · have hend : i.val + 1 = 2 ^ d := by have := i.isLt; omega
      rw [hend, Nat.mod_self] at h
      exact hwrap (by omega) i j hend h
  obtain ⟨cyc, f, hcycle⟩ := gray d hd
  by_cases hEmpty : M = ∅
  · refine ⟨cyc, f, hcycle, ?_⟩
    simp [hEmpty]
  have hcard : M.card = 1 := by
    have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
    omega
  obtain ⟨e, hE⟩ := Finset.card_eq_one.mp hcard
  have he : e ∈ M := by simp [hE]
  have hsize : 1 < 2 ^ d := Nat.one_lt_pow (by omega) (by decide)
  let j : Fin (2 ^ d) := ⟨0, by omega⟩
  let j' : Fin (2 ^ d) := ⟨1, hsize⟩
  have hstep : j'.val = (j.val + 1) % (2 ^ d) := (Nat.mod_eq_of_lt hsize).symm
  obtain ⟨t, hfirst, hsecond, hpres⟩ :=
    directedEdgeTransitive (hcycle j j' hstep) (hEdges e he)
  refine ⟨cyc, f.trans t, ?_, ?_⟩
  · intro i i' h
    exact hpres _ _ (hcycle i i' h)
  · intro e' he'
    have hEq : e' = e := by rwa [hE, Finset.mem_singleton] at he'
    subst e'
    exact ⟨j, j', hstep, Or.inl ⟨hfirst,hsecond⟩⟩

end RuskeySavageHypercubeDag.AtMostOneEdgeMatchingAllDimEliminator
