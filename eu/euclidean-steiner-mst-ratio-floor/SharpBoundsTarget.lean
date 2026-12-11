/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.EuclideanSteinerMstRatioFloorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : EuclideanSteinerMstRatioFloorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/eu/euclidean-steiner-mst-ratio-floor/ (exclude .lake/) -/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Universal Metric/Euclidean Steiner-to-MST Length Ratio Lower Bound (L_Steiner(X) ≥ C · L_MST(X)) (`euclidean-steiner-mst-ratio-floor`):
    Universal lower bound C on L_Steiner(X) / L_MST(X) across all finite planar point sets. -/
def EuclideanSteinerMstRatioFloorBound (C : ℝ) : Prop :=
  C ≤ (Real.sqrt 3 / 2) ∧
  ∀ (n k : ℕ) (X : Fin n → Fin 2 → ℝ) (S : Fin k → Fin 2 → ℝ)
    (stEdges : Finset {q : Fin (n + k) × Fin (n + k) // q.1 < q.2}),
    2 ≤ n →
    let pt : Fin (n + k) → Fin 2 → ℝ :=
      fun u => if h : u.val < n then X ⟨u.val, h⟩ else S ⟨u.val - n, by omega⟩
    let dist := fun a b : Fin 2 → ℝ => Real.sqrt (((a 0 - b 0) ^ 2) + ((a 1 - b 1) ^ 2))
    (∀ i j : Fin n,
      Relation.ReflTransGen (fun u v : Fin (n + k) =>
        ∃ e ∈ stEdges, (e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.1 = v ∧ e.val.2 = u))
        ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) →
    ∃ mstEdges : Finset {q : Fin n × Fin n // q.1 < q.2},
      (∀ i j : Fin n,
        Relation.ReflTransGen (fun a b : Fin n =>
          ∃ e ∈ mstEdges, (e.val.1 = a ∧ e.val.2 = b) ∨ (e.val.1 = b ∧ e.val.2 = a)) i j) ∧
      C * (∑ e ∈ mstEdges, dist (X e.val.1) (X e.val.2)) ≤
        (∑ e ∈ stEdges, dist (pt e.val.1) (pt e.val.2))

private abbrev Edge (V : Type) [LT V] :=
  {e : V × V // e.1 < e.2}

private def edgeRel {V : Type} [LT V] (S : Finset (Edge V)) (a b : V) : Prop :=
  ∃ e ∈ S, (e.val.1 = a ∧ e.val.2 = b) ∨ (e.val.1 = b ∧ e.val.2 = a)

private theorem edgeFlip {V : Type} [LT V] {S : Finset (Edge V)} {a b : V}
    (h : edgeRel S a b) : edgeRel S b a := by
  obtain ⟨e,he,hab⟩ := h
  exact ⟨e,he,hab.symm⟩

private theorem reachFlip {V : Type} [LT V] {S : Finset (Edge V)} {a b : V}
    (h : Relation.ReflTransGen (edgeRel S) a b) :
    Relation.ReflTransGen (edgeRel S) b a := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact (Relation.ReflTransGen.single (edgeFlip he)).trans ih

private theorem reachMono {V : Type} [LT V] {S T : Finset (Edge V)} {a b : V}
    (hST : S ⊆ T) (h : Relation.ReflTransGen (edgeRel S) a b) :
    Relation.ReflTransGen (edgeRel T) a b := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨e,hm,hc⟩ := he
    exact .tail ih ⟨e,hST hm,hc⟩

private def cost {V : Type} (d : V → V → ℝ) (a : V) : List V → ℝ
  | [] => 0
  | b :: bs => d a b + cost d b bs

private theorem excursion {V : Type} (d : V → V → ℝ) (symm : ∀ a b, d a b = d b a)
    (xs ys : List V) (a u v : V) :
    cost d a (xs ++ u :: v :: u :: ys) =
      cost d a (xs ++ u :: ys) + 2*d u v := by
  induction xs generalizing a with
  | nil => simp only [List.nil_append, cost, ← symm u v]; linarith
  | cons b bs ih => simp only [List.cons_append, cost, ih]; linarith

private theorem crossing {V : Type} [LT V] {S : Finset (Edge V)}
    (l : List V) (a b : V) (ha : a ∈ l) (hb : b ∉ l)
    (h : Relation.ReflTransGen (edgeRel S) a b) :
    ∃ u ∈ l, ∃ v ∉ l, edgeRel S u v := by
  induction h with
  | refl => exact (hb ha).elim
  | @tail u v _ huv ih =>
    by_cases hu : u ∈ l
    · exact ⟨u,hu,v,hb,huv⟩
    · exact ih hu

private theorem split_at_mem {V : Type} (l : List V) (u : V) (h : u ∈ l) :
    ∃ xs ys, l = xs ++ u :: ys := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨[],l,rfl⟩
    · obtain ⟨xs,ys,hxy⟩ := ih h
      exact ⟨x::xs,ys,by simp [hxy]⟩

private theorem covering_list {V : Type} [LT V] [Fintype V] (S : Finset (Edge V))
    (d : V → V → ℝ) (diag : ∀ a, d a a = 0) (nonneg : ∀ a b, 0 ≤ d a b)
    (symm : ∀ a b, d a b = d b a) (root : V) :
    ∃ l : List V, (∀ v, Relation.ReflTransGen (edgeRel S) root v → v ∈ l) ∧
      cost d root l ≤ 2 * (∑ e ∈ S, d e.val.1 e.val.2) := by
  let wt (e : Edge V) := d e.val.1 e.val.2
  have go (q : ℕ) (l : List V) (used : Finset (Edge V))
      (hq : Fintype.card V-l.toFinset.card ≤ q)
      (hr : root ∈ l) (hu : used ⊆ S)
      (he : ∀ e ∈ used, e.val.1 ∈ l ∧ e.val.2 ∈ l)
      (hw : cost d root l ≤ 2 * (∑ e ∈ used, wt e)) :
      ∃ l' : List V, (∀ v, Relation.ReflTransGen (edgeRel S) root v → v ∈ l') ∧
        cost d root l' ≤ 2 * (∑ e ∈ S, wt e) := by
    induction q using Nat.strong_induction_on generalizing l used with
    | ind q ih =>
      by_cases hall : ∀ v, Relation.ReflTransGen (edgeRel S) root v → v ∈ l
      · exact ⟨l,hall,hw.trans <| mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hu (fun e _ _ => nonneg e.val.1 e.val.2)) (by norm_num)⟩
      · push Not at hall
        obtain ⟨b,hb,hbm⟩ := hall
        obtain ⟨u,hum,v,hvm,e,heS,hends⟩ := crossing l root b hr hbm hb
        have hvE : v = e.val.1 ∨ v = e.val.2 :=
          hends.elim (fun h => Or.inr h.2.symm) (fun h => Or.inl h.1.symm)
        have hnew : e ∉ used := fun h => hvm (hvE.elim
          (fun hh => hh.symm ▸ (he e h).1) (fun hh => hh.symm ▸ (he e h).2))
        obtain ⟨xs,ys,hl⟩ := split_at_mem l u hum
        let l' := xs ++ u :: v :: u :: ys
        have hset : l'.toFinset = insert v l.toFinset := by
          ext x
          simp only [List.mem_toFinset, Finset.mem_insert, l', hl, List.mem_append, List.mem_cons]
          tauto
        have hkeep (x : V) (hx : x ∈ l) : x ∈ l' := by
          rw [← List.mem_toFinset, hset]
          exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hx)
        have hvm' : v ∈ l' := by simp [l']
        have hsiz : Fintype.card V-l'.toFinset.card < q := by
          rw [hset, Finset.card_insert_of_notMem (fun h => hvm (List.mem_toFinset.mp h))]
          have hb : l'.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
          rw [hset, Finset.card_insert_of_notMem (fun h => hvm (List.mem_toFinset.mp h))] at hb
          omega
        refine ih _ hsiz l' (insert e used) (le_rfl) (hkeep root hr)
          (Finset.insert_subset heS hu) ?_ ?_
        · intro f hf
          rcases Finset.mem_insert.mp hf with rfl | hf
          · rcases hends with h | h
            · exact ⟨h.1.symm ▸ hkeep u hum, h.2.symm ▸ hvm'⟩
            · exact ⟨h.1.symm ▸ hvm', h.2.symm ▸ hkeep u hum⟩
          · exact ⟨hkeep _ (he f hf).1, hkeep _ (he f hf).2⟩
        · have hwt : wt e = d u v := by
            rcases hends with h | h
            · simp [wt,h.1,h.2]
            · simpa [wt,h.1,h.2] using symm v u
          have hcost : cost d root l' = cost d root l + 2*d u v := by
            rw [hl]
            exact excursion d symm xs ys root u v
          rw [hcost, Finset.sum_insert hnew, hwt]
          linarith
  apply go (Fintype.card V-([root] : List V).toFinset.card) [root] ∅
    le_rfl (by simp) (by simp) (by simp)
  simp [cost,diag]

private theorem cost_skip_bound {V : Type} (d : V → V → ℝ)
    (nonneg : ∀ a b, 0 ≤ d a b) (tri : ∀ a b c, d a c ≤ d a b + d b c)
    (a b : V) (l : List V) : cost d a l ≤ d a b + cost d b l := by
  cases l with
  | nil => simpa [cost] using nonneg a b
  | cons c cs =>
    simp only [cost]
    linarith [tri a b c]

private theorem cost_filter {V : Type} (d : V → V → ℝ)
    (nonneg : ∀ a b, 0 ≤ d a b) (tri : ∀ a b c, d a c ≤ d a b + d b c)
    (p : V → Bool) (l : List V) (a : V) :
    cost d a (l.filter p) ≤ cost d a l := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    by_cases h : p b = true
    · rw [List.filter_cons_of_pos h]
      simpa only [cost] using add_le_add (le_refl (d a b)) (ih b)
    · rw [List.filter_cons_of_neg h, cost]
      exact (cost_skip_bound d nonneg tri a b (l.filter p)).trans
        (add_le_add (le_refl (d a b)) (ih b))

private theorem cost_map {V W : Type} (d : V → V → ℝ) (w : W → W → ℝ)
    (f : V → W) (p : V → Bool)
    (hf : ∀ a b, p a = true → p b = true → w (f a) (f b) = d a b)
    (l : List V) (a : V) (ha : p a = true) (hl : ∀ b ∈ l, p b = true) :
    cost w (f a) (l.map f) = cost d a l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    have hb := hl b (by simp)
    simp only [List.map_cons,cost,hf a b ha hb,ih b hb (fun y hy => hl y (List.mem_cons_of_mem _ hy))]

private theorem route_edges {V : Type} [LinearOrder V] (d : V → V → ℝ)
    (nonneg : ∀ a b, 0 ≤ d a b) (symm : ∀ a b, d a b = d b a)
    (l : List V) (root : V) :
    ∃ S : Finset (Edge V), (∀ v ∈ l, Relation.ReflTransGen (edgeRel S) root v) ∧
      (∑ e ∈ S, d e.val.1 e.val.2) ≤ cost d root l := by
  induction l generalizing root with
  | nil => exact ⟨∅, by simp, by simp [cost]⟩
  | cons b l ih =>
    obtain ⟨S,hs,hc⟩ := ih b
    by_cases he : root = b
    · subst b
      refine ⟨S,?_,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact .refl
        · exact hs v hv
      · simp only [cost]; linarith [nonneg root root]
    · let e : Edge V :=
        if h : root < b then ⟨(root,b),h⟩ else ⟨(b,root),lt_of_le_of_ne (le_of_not_gt h) (Ne.symm he)⟩
      have hpair : (e.val.1 = root ∧ e.val.2 = b) ∨ (e.val.1 = b ∧ e.val.2 = root) := by
        dsimp [e]
        split <;> simp
      have ht : edgeRel (insert e S) root b := ⟨e,Finset.mem_insert_self _ _,hpair⟩
      refine ⟨insert e S, ?_,?_⟩
      · intro v hv
        have hr := Relation.ReflTransGen.single ht
        rcases List.mem_cons.mp hv with rfl|hv
        · exact hr
        · exact hr.trans (reachMono (Finset.subset_insert _ _) (hs v hv))
      · have hwt : d e.val.1 e.val.2 = d root b := by
          rcases hpair with hp|hp
          · rw [hp.1,hp.2]
          · rw [hp.1,hp.2,symm b root]
        by_cases hm : e ∈ S
        · rw [Finset.insert_eq_of_mem hm, cost]
          linarith [nonneg root b]
        · rw [Finset.sum_insert hm,hwt,cost]
          linarith

private noncomputable abbrev ed (x y : Fin 2 → ℝ) :=
  dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 y)

private theorem ed_formula (x y : Fin 2 → ℝ) :
    ed x y = Real.sqrt ((x 0 - y 0)^2 + (x 1-y 1)^2) := by
  unfold ed
  rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  change Real.sqrt (dist (x 0) (y 0)^2 + dist (x 1) (y 1)^2) = _
  simp only [Real.dist_eq, sq_abs]

theorem target_bound : EuclideanSteinerMstRatioFloorBound (1/2 : ℝ) := by
  refine ⟨?_,?_⟩
  · have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have h' := Real.sqrt_nonneg (3:ℝ)
    by_contra! hn
    nlinarith [sq_nonneg (Real.sqrt 3-1)]
  intro n k X S E hn
  let pt : Fin (n+k) → Fin 2 → ℝ :=
    fun u => if h : u.val < n then X ⟨u.val,h⟩ else S ⟨u.val-n,by omega⟩
  let lift (u : Fin n) : Fin (n+k) := ⟨u.val,by omega⟩
  let root : Fin n := ⟨0,by omega⟩
  let f (u : Fin (n+k)) : Fin n := if h : u.val < n then ⟨u.val,h⟩ else root
  let kept (u : Fin (n+k)) : Bool := decide (u.val < n)
  let D (u v : Fin (n+k)) := ed (pt u) (pt v)
  let d (u v : Fin n) := ed (X u) (X v)
  have hfr : ∀ i : Fin n, f (lift i) = i := fun i => by simp [f,lift,i.isLt]
  have hkept (i : Fin n) : kept (lift i) = true := by simp [kept,lift,i.isLt]
  have hpt (a : Fin (n+k)) (ha : kept a = true) : X (f a) = pt a := by
    have h : a.val < n := of_decide_eq_true ha
    simp [f,pt,h]
  dsimp only
  intro hE
  have hreach : ∀ i j : Fin n, Relation.ReflTransGen (edgeRel E) (lift i) (lift j) := hE
  obtain ⟨l,hl,hcost⟩ := covering_list E D (fun u => dist_self _) (fun _ _ => dist_nonneg)
    (fun _ _ => dist_comm _ _) (lift root)
  let L := (l.filter kept).map f
  have hL (i : Fin n) : i ∈ L := List.mem_map.mpr
    ⟨lift i,List.mem_filter.mpr ⟨hl _ (hreach root i),hkept i⟩,hfr i⟩
  have hcostL : cost d root L ≤ 2 * (∑ e ∈ E, D e.val.1 e.val.2) := by
    have hd : cost d (f (lift root)) L = cost D (lift root) (l.filter kept) :=
      cost_map D d f kept (fun a b ha hb => by simp only [d,D,hpt a ha,hpt b hb]) _
        _ (hkept root) (fun _ hm => (List.mem_filter.mp hm).2)
    rw [hfr root] at hd
    rw [hd]
    exact (cost_filter D (fun _ _ => dist_nonneg) (fun _ _ _ => dist_triangle ..) kept l _).trans hcost
  obtain ⟨T,hT,hct⟩ := route_edges d (fun _ _ => dist_nonneg) (fun _ _ => dist_comm _ _) L root
  refine ⟨T, ?_, ?_⟩
  · intro i j
    exact (reachFlip (hT i (hL i))).trans (hT j (hL j))
  · have hh := hct.trans hcostL
    change (1/2 : ℝ) * (∑ e ∈ T, Real.sqrt (((X e.val.1) 0 - (X e.val.2) 0)^2 +
      ((X e.val.1) 1 - (X e.val.2) 1)^2)) ≤
      ∑ e ∈ E, Real.sqrt (((pt e.val.1) 0 - (pt e.val.2) 0)^2 + ((pt e.val.1) 1 - (pt e.val.2) 1)^2)
    simp only [d,D,ed_formula] at hh
    linarith

#print axioms target_bound

end SharpBounds
