import GyarfasLehelTreesDag.Specs
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace GyarfasLehelTreesDag.SmallOrdersUpToFiveGyarfasLehelShard

open GyarfasLehelTreesDag.Specs

private abbrev Edge := ℕ × ℕ

private def ordered (x y : ℕ) : Edge := (min x y, max x y)

private def allEdges (n : ℕ) : List Edge :=
  ((List.range n).product (List.range n)).filter (fun e => e.1 < e.2)

private noncomputable def graphEdges {n : ℕ} (G : SimpleGraph (Fin n)) : List Edge :=
  (allEdges n).filter (fun e =>
    if h : e.1 < n ∧ e.2 < n then decide (G.Adj ⟨e.1, h.1⟩ ⟨e.2, h.2⟩) else false)

private theorem memGraphEdges {n : ℕ} (G : SimpleGraph (Fin n)) (e : Edge) :
    e ∈ graphEdges G ↔
      ∃ u v : Fin n, e = (u.val, v.val) ∧ u < v ∧ G.Adj u v := by
  constructor
  · intro h
    have h' := List.mem_filter.mp h
    have hp := List.mem_filter.mp h'.1
    have hb := List.mem_product.mp hp.1
    have hbound := And.intro (List.mem_range.mp hb.1) (List.mem_range.mp hb.2)
    exact ⟨⟨e.1, hbound.1⟩, ⟨e.2, hbound.2⟩, rfl, of_decide_eq_true hp.2,
      of_decide_eq_true (by simpa only [dite_eq_left hbound] using h'.2)⟩
  · rintro ⟨u, v, rfl, huv, hG⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_filter.mpr ⟨List.mem_product.mpr
      ⟨List.mem_range.mpr u.isLt, List.mem_range.mpr v.isLt⟩, decide_eq_true huv⟩, ?_⟩
    simpa [u.isLt, v.isLt] using hG

private theorem graphLength {n : ℕ} (G : SimpleGraph (Fin n)) :
    (graphEdges G).length = G.edgeFinset.card := by
  have hnd : (graphEdges G).Nodup :=
    ((List.nodup_range.product List.nodup_range).filter _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  classical
  let decode (e : Edge) (he : e ∈ (graphEdges G).toFinset) : Fin n × Fin n :=
    let h := (memGraphEdges G e).mp (List.mem_toFinset.mp he)
    (⟨e.1, by obtain ⟨u, v, rfl, _, _⟩ := h; exact u.isLt⟩,
      ⟨e.2, by obtain ⟨u, v, rfl, _, _⟩ := h; exact v.isLt⟩)
  have dval (e) (he) : (decode e he).1.val = e.1 ∧ (decode e he).2.val = e.2 := ⟨rfl, rfl⟩
  have deq (e) (he) (u v : Fin n) (h : e = (u.val, v.val)) : decode e he = (u, v) := by
    apply Prod.ext <;> apply Fin.ext
    · rw [(dval e he).1, h]
    · rw [(dval e he).2, h]
  refine Finset.card_bij (fun e he => Sym2.mk (decode e he).1 (decode e he).2) ?_ ?_ ?_
  · intro e he
    obtain ⟨u, v, h, _, ha⟩ := (memGraphEdges G e).mp (List.mem_toFinset.mp he)
    rw [deq e he u v h]
    exact SimpleGraph.mem_edgeFinset.mpr ha
  · intro e he f hf h
    obtain ⟨u, v, huv, hlt, _⟩ := (memGraphEdges G e).mp (List.mem_toFinset.mp he)
    obtain ⟨x, y, hxy, hlt', _⟩ := (memGraphEdges G f).mp (List.mem_toFinset.mp hf)
    rw [deq e he u v huv, deq f hf x y hxy, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv.trans hxy.symm
    · exact (lt_asymm hlt hlt').elim
  · intro s hs
    obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective s
    have ha : G.Adj u v := SimpleGraph.mem_edgeFinset.mp hs
    rcases lt_or_gt_of_ne ha.ne with huv | hvu
    · have h : (u.val, v.val) ∈ (graphEdges G).toFinset :=
        List.mem_toFinset.mpr ((memGraphEdges G _).mpr ⟨u, v, rfl, huv, ha⟩)
      exact ⟨_, h, by rw [deq _ h u v rfl]; rfl⟩
    · have h : (v.val, u.val) ∈ (graphEdges G).toFinset :=
        List.mem_toFinset.mpr ((memGraphEdges G _).mpr ⟨v, u, rfl, hvu, ha.symm⟩)
      exact ⟨_, h, by rw [deq _ h v u rfl]; exact Sym2.eq_swap⟩

private theorem orderedMem {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n} (h : G.Adj u v) :
    ordered u.val v.val ∈ graphEdges G := by
  rcases lt_or_gt_of_ne h.ne with he | he
  · apply (memGraphEdges G _).2
    exact ⟨u, v, Prod.ext (min_eq_left (show u.val ≤ v.val from he.le)) (max_eq_right (show u.val ≤ v.val from he.le)), he, h⟩
  · apply (memGraphEdges G _).2
    exact ⟨v, u, Prod.ext (min_eq_right (show v.val ≤ u.val from he.le)) (max_eq_left (show v.val ≤ u.val from he.le)), he, h.symm⟩

private def shapeModels : ℕ → List (List Edge)
  | 1 => [[]]
  | 2 => [[(0, 1)]]
  | 3 => [[(0, 1), (0, 2)]]
  | 4 => [[(0, 1), (0, 2), (0, 3)], [(0, 1), (0, 2), (1, 3)]]
  | 5 => [[(0, 1), (0, 2), (0, 3), (0, 4)], [(0, 1), (0, 2), (0, 3), (1, 2)], [(0, 1), (0, 2), (0, 3), (1, 4)], [(0, 1), (0, 2), (1, 2), (3, 4)], [(0, 1), (0, 2), (1, 3), (2, 3)], [(0, 1), (0, 2), (1, 3), (2, 4)]]
  | _ => []

private def layoutModels : ℕ → List (List (List ℕ))
  | 0 => [[]]
  | 1 => [[[0]]]
  | 2 => [[[0],[0,1]]]
  | 3 => [[[0],[2,1],[0,1,2]]]
  | 4 => [[[0],[3,2],[1,3,2],[0,1,2,3]],[[0],[3,0],[2,3,1],[0,1,2,3]]]
  | 5 => [[[0],[4,3],[2,4,3],[1,4,3,2],[0,1,2,3,4]],[[0],[4,1],[3,4,2],[2,1,4,3],[0,1,2,3,4]],[[0],[4,2],[4,1,0],[3,4,2,1],[0,1,2,3,4]],[[0],[4,3],[4,2,0],[3,1,2,4],[0,1,2,3,4]],[[0],[4,0],[3,4,1],[2,4,3,1],[0,1,2,3,4]],[[0],[4,0],[3,4,2],[2,1,4,3],[0,1,2,3,4]],[[0],[4,2],[4,1,0],[3,2,1,0],[0,1,2,3,4]],[[0],[4,1],[2,4,3],[3,0,1,4],[0,1,2,3,4]],[[0],[2,1],[3,4,0],[4,2,1,0],[0,1,2,3,4]],[[0],[4,3],[2,4,1],[4,0,1,3],[0,1,2,3,4]],[[0],[4,0],[1,4,2],[3,4,2,0],[0,1,2,3,4]],[[0],[4,3],[1,4,2],[3,0,2,4],[0,1,2,3,4]]]
  | _ => []

private def mapAt (f : List ℕ) (i : ℕ) : ℕ := f.getD i 0

private def imageEdge (f : List ℕ) (e : Edge) : Edge := ordered (mapAt f e.1) (mapAt f e.2)

private theorem imageOrdered (f : List ℕ) (a b : ℕ) :
    imageEdge f (ordered a b) = ordered (mapAt f a) (mapAt f b) := by
  rcases le_total a b with h | h
  · simp [imageEdge, ordered, min_eq_left h, max_eq_right h]
  · simp [imageEdge, ordered, min_eq_right h, max_eq_left h, min_comm, max_comm]

private def validMap (a b : ℕ) (f : List ℕ) : Bool :=
  (List.range a).all (fun i => decide (mapAt f i < b) &&
    (List.range a).all (fun j => decide (mapAt f i = mapAt f j → i = j)))

private theorem mapBound {a b : ℕ} {f : List ℕ} (h : validMap a b f = true)
    {i : ℕ} (hi : i < a) : mapAt f i < b :=
  of_decide_eq_true ((Bool.and_eq_true_iff.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))).1)

private theorem mapInjective {a b : ℕ} {f : List ℕ} (h : validMap a b f = true)
    {i j : ℕ} (hi : i < a) (hj : j < a) (he : mapAt f i = mapAt f j) : i = j :=
  (of_decide_eq_true (List.all_eq_true.mp
    ((Bool.and_eq_true_iff.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))).2)
    j (List.mem_range.mpr hj))) he

private def shapeCheck (n : ℕ) (es : List Edge) : Bool :=
  (shapeModels n).any fun model =>
    ((List.range n).permutations').any fun f =>
      es.all (fun e => model.contains (imageEdge f e)) && validMap n n f

private def eligible (n : ℕ) (es : List Edge) : Bool :=
  if n = 4 then (List.range n).all (fun i => es.any (fun e => decide (i = e.1 ∨ i = e.2))) else true

private def edgeCases (n : ℕ) : List (List Edge) := (allEdges n).sublistsLen (n - 1)

private def checkCoverage (n : ℕ) : Bool :=
  (edgeCases n).all (fun es => !eligible n es || shapeCheck n es)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem coverage (n : ℕ) (h₁ : 1 ≤ n) (h₅ : n ≤ 5) : checkCoverage n = true := by
  interval_cases n <;> rfl

private theorem classify {n : ℕ} (hn : 1 ≤ n) (h5 : n ≤ 5)
    (G : SimpleGraph (Fin n)) (hTree : isFiniteTree G) :
    ∃ R ∈ shapeModels n, ∃ f, validMap n n f = true ∧
      ∀ e ∈ graphEdges G, imageEdge f e ∈ R := by
  have hCases : graphEdges G ∈ edgeCases n := by
    apply List.mem_sublistsLen.mpr
    exact ⟨List.filter_sublist, by have h := hTree.2; rw [graphLength]; omega⟩
  have hElig : eligible n (graphEdges G) = true := by
    by_cases he : n = 4
    · subst n
      unfold eligible
      rw [ite_eq_left rfl]
      apply List.all_eq_true.mpr
      intro i hi
      let u : Fin 4 := ⟨i, List.mem_range.mp hi⟩
      have hu : u ∈ G.support := by rw [hTree.1.preconnected.support_eq_univ]; trivial
      obtain ⟨v, hv⟩ := hu
      apply List.any_eq_true.mpr
      refine ⟨ordered u.val v.val, orderedMem G hv, decide_eq_true ?_⟩
      rcases le_total u.val v.val with h | h
      · exact Or.inl (min_eq_left h).symm
      · exact Or.inr (max_eq_left h).symm
    · simp [eligible, he]
  have hc := List.all_eq_true.mp (coverage n hn h5) _ hCases
  have hCheck : shapeCheck n (graphEdges G) = true := by simpa [hElig] using hc
  obtain ⟨R, hR, hRex⟩ := List.any_eq_true.mp hCheck
  obtain ⟨f, _, hf⟩ := List.any_eq_true.mp hRex
  obtain ⟨hall, hvalid⟩ := Bool.and_eq_true_iff.mp hf
  exact ⟨R, hR, f, hvalid, fun e he => List.contains_iff_mem.mp (List.all_eq_true.mp hall e he)⟩

private def families : ℕ → List (List (List Edge))
  | 0 => [[]]
  | n + 1 => (families n).flatMap (fun f => (shapeModels (n + 1)).map (fun s => f ++ [s]))

private theorem familyMem (n : ℕ) (R : Fin n → List Edge)
    (h : ∀ k, R k ∈ shapeModels (k.val + 1)) : List.ofFn R ∈ families n := by
  induction n with
  | zero => simp [families]
  | succ n ih =>
    rw [families, List.ofFn_succ']
    exact List.mem_flatMap.mpr ⟨_, ih _ (fun k => h k.castSucc),
      List.mem_map.mpr ⟨_, h (Fin.last n), List.concat_eq_append.symm⟩⟩

private def layoutCheck (n : ℕ) (R : List (List Edge)) (f : List (List ℕ)) : Bool :=
  (List.range n).all (fun i => validMap (i + 1) n (f.getD i [])) &&
  (List.range n).all (fun i => (List.range n).all (fun j =>
    if i = j then true else (R.getD i []).all (fun e => (R.getD j []).all (fun d =>
      decide (imageEdge (f.getD i []) e ≠ imageEdge (f.getD j []) d)))))

private theorem layoutsCover (n : ℕ) (h : n ≤ 5) :
    (families n).all (fun R => (layoutModels n).any (layoutCheck n R)) = true := by
  interval_cases n <;> rfl

private theorem layoutDisjoint {n : ℕ} {R : Fin n → List Edge} {f : List (List ℕ)}
    (h : layoutCheck n (List.ofFn R) f = true) {i j : Fin n} (hne : i ≠ j)
    {e d : Edge} (he : e ∈ R i) (hd : d ∈ R j) :
    imageEdge (f.getD i.val []) e ≠ imageEdge (f.getD j.val []) d := by
  have hidx : i.val ≠ j.val := fun heq => hne (Fin.ext heq)
  have hc := List.all_eq_true.mp (List.all_eq_true.mp ((Bool.and_eq_true_iff.mp h).2)
    i.val (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)
  rw [ite_eq_right hidx] at hc
  have hi : (List.ofFn R).getD i.val [] = R i := by
    rw [← List.getElem_eq_getD (h := by simp)]
    simp
  have hj : (List.ofFn R).getD j.val [] = R j := by
    rw [← List.getElem_eq_getD (h := by simp)]
    simp
  rw [hi, hj] at hc
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hc e he) d hd)

theorem n_le5_gyarfas_lehel_ok : GyarfasLehelTreesDag.Specs.SmallOrdersUpToFiveGyarfasLehelShardSpec := by
  intro n hn T hT
  choose R hR f hf hfit using fun k : Fin n =>
    classify (by omega : 1 ≤ k.val + 1) (by have h := k.isLt; omega) (T k) (hT k)
  have hc := List.all_eq_true.mp (layoutsCover n hn) _ (familyMem n R hR)
  obtain ⟨L, _, hL⟩ := List.any_eq_true.mp hc
  have hLay (k : Fin n) : validMap (k.val + 1) n (L.getD k.val []) = true :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp hL).1 k.val (List.mem_range.mpr k.isLt)
  let emb (k : Fin n) (u : Fin (k.val + 1)) : Fin n :=
    ⟨mapAt (L.getD k.val []) (mapAt (f k) u.val),
      mapBound (hLay k) (mapBound (hf k) u.isLt)⟩
  refine ⟨emb, ?_, ?_⟩
  · intro k u v h
    apply Fin.ext
    apply mapInjective (hf k) u.isLt v.isLt
    exact mapInjective (hLay k) (mapBound (hf k) u.isLt) (mapBound (hf k) v.isLt)
      (congrArg Fin.val h)
  · intro i j u v x y hne huv hxy he
    have h₁ := hfit i _ (orderedMem (T i) huv)
    have h₂ := hfit j _ (orderedMem (T j) hxy)
    have hdis := layoutDisjoint hL hne h₁ h₂
    simp only [imageOrdered] at hdis
    change ordered (emb i u).val (emb i v).val ≠ ordered (emb j x).val (emb j y).val at hdis
    apply hdis
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]
      simp [ordered, min_comm, max_comm]

end GyarfasLehelTreesDag.SmallOrdersUpToFiveGyarfasLehelShard
