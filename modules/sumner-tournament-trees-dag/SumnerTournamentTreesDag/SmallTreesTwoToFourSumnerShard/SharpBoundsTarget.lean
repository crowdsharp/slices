import SumnerTournamentTreesDag.Specs
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

open scoped Classical
namespace SumnerTournamentTreesDag.SmallTreesTwoToFourSumnerShard

private structure Row where
  parents : List ℕ
  directions : List Bool
  embeddings : List (List ℕ)

private def optionalPairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun x => ((List.range m).filter fun y => x + 1 < y).map (x, ·)

private def bitLists : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (bitLists k).map (false :: ·) ++ (bitLists k).map (true :: ·)

private def increasingArc (m : ℕ) (mask : List Bool) (x y : ℕ) : Bool :=
  if x + 1 = y then true else (mask[(optionalPairs m).idxOf (x, y)]?).getD false

private def canonArc (m : ℕ) (mask : List Bool) (x y : ℕ) : Bool :=
  if x < y then increasingArc m mask x y
  else if y < x then !increasingArc m mask y x
  else false

private def fits (m : ℕ) (r : Row) (mask : List Bool) (e : List ℕ) : Bool :=
  decide (e.length = r.parents.length) && decide e.Nodup && (e.all fun v => v < m) &&
    ((List.range (r.parents.length - 1)).all fun j =>
      let i := j + 1
      let x := e[r.parents[i]?.getD 0]?.getD 0
      let y := e[i]?.getD 0
      if r.directions[i]?.getD false then canonArc m mask x y else canonArc m mask y x)

private def checkRow (m : ℕ) (r : Row) : Bool :=
  (bitLists (optionalPairs m).length).all fun mask => r.embeddings.any (fits m r mask)

private def certRows2_0 : List Row := [
  ⟨[0, 0], [false, false], [[1, 0]]⟩,
  ⟨[0, 0], [false, true], [[0, 1]]⟩]

set_option maxHeartbeats 400000 in
private theorem certRows2_0_checked : (certRows2_0.all (checkRow 2)) = true := rfl

private def certRows2 : List Row := certRows2_0

private theorem certRows2_checked : (certRows2.all (checkRow 2)) = true := certRows2_0_checked

private def certRows3_0 : List Row := [
  ⟨[0, 0, 0], [false, false, false], [[1, 0, 3], [3, 1, 2]]⟩,
  ⟨[0, 0, 0], [false, true, false], [[1, 2, 0]]⟩,
  ⟨[0, 0, 0], [false, false, true], [[1, 0, 2]]⟩,
  ⟨[0, 0, 0], [false, true, true], [[0, 1, 2], [2, 0, 3]]⟩]

set_option maxHeartbeats 400000 in
private theorem certRows3_0_checked : (certRows3_0.all (checkRow 4)) = true := rfl

private def certRows3_1 : List Row := [
  ⟨[0, 0, 1], [false, false, false], [[2, 1, 0]]⟩,
  ⟨[0, 0, 1], [false, true, false], [[0, 1, 3], [1, 3, 2]]⟩,
  ⟨[0, 0, 1], [false, false, true], [[0, 2, 3], [1, 0, 2]]⟩,
  ⟨[0, 0, 1], [false, true, true], [[0, 1, 2]]⟩]

set_option maxHeartbeats 400000 in
private theorem certRows3_1_checked : (certRows3_1.all (checkRow 4)) = true := rfl

private def certRows3 : List Row := certRows3_0 ++ certRows3_1

private theorem certRows3_checked : (certRows3.all (checkRow 4)) = true := by
  simp only [certRows3, List.all_append, certRows3_0_checked, certRows3_1_checked, Bool.and_self]

private def certRows4_0 : List Row := [
  ⟨[0, 0, 0, 0], [false, false, false, false], [[1, 0, 3, 4], [3, 0, 1, 2], [4, 0, 1, 3], [0, 2, 3, 4], [2, 0, 1, 4], [4, 1, 2, 3], [1, 0, 4, 5], [5, 0, 1, 4], [5, 1, 2, 4], [1, 0, 3, 5], [5, 1, 3, 4], [3, 1, 2, 5], [0, 2, 4, 5]]⟩,
  ⟨[0, 0, 0, 0], [false, true, false, false], [[1, 2, 0, 3], [3, 4, 1, 2]]⟩,
  ⟨[0, 0, 0, 0], [false, false, true, false], [[1, 0, 2, 3], [3, 1, 4, 2]]⟩,
  ⟨[0, 0, 0, 0], [false, true, true, false], [[1, 2, 3, 0], [3, 1, 4, 2]]⟩]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
private theorem certRows4_0_checked : (certRows4_0.all (checkRow 6)) = true := rfl

private def certRows4_1 : List Row := [
  ⟨[0, 0, 0, 0], [false, false, false, true], [[1, 0, 3, 2], [3, 1, 2, 4]]⟩,
  ⟨[0, 0, 0, 0], [false, true, false, true], [[1, 2, 0, 3], [3, 1, 2, 4]]⟩,
  ⟨[0, 0, 0, 0], [false, false, true, true], [[1, 0, 2, 3], [3, 2, 1, 4]]⟩,
  ⟨[0, 0, 0, 0], [false, true, true, true], [[0, 1, 2, 3], [2, 0, 3, 4], [3, 0, 1, 4], [1, 2, 3, 4], [4, 1, 2, 5], [0, 1, 2, 4], [0, 1, 3, 4], [4, 0, 1, 5], [4, 0, 2, 5]]⟩]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
private theorem certRows4_1_checked : (certRows4_1.all (checkRow 6)) = true := rfl

private def certRows4_2 : List Row := [
  ⟨[0, 0, 0, 1], [false, false, false, false], [[1, 3, 0, 2], [3, 1, 2, 0]]⟩,
  ⟨[0, 0, 0, 1], [false, true, false, false], [[1, 2, 0, 4], [2, 4, 1, 3]]⟩,
  ⟨[0, 0, 0, 1], [false, false, true, false], [[2, 1, 3, 0]]⟩,
  ⟨[0, 0, 0, 1], [false, true, true, false], [[0, 3, 1, 2], [0, 4, 1, 3], [4, 0, 5, 3]]⟩]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
private theorem certRows4_2_checked : (certRows4_2.all (checkRow 6)) = true := rfl

private def certRows4_3 : List Row := [
  ⟨[0, 0, 0, 1], [false, false, false, true], [[1, 3, 0, 4], [1, 4, 0, 5], [3, 1, 2, 4]]⟩,
  ⟨[0, 0, 0, 1], [false, true, false, true], [[1, 2, 0, 3]]⟩,
  ⟨[0, 0, 0, 1], [false, false, true, true], [[0, 2, 1, 3], [2, 0, 3, 1]]⟩,
  ⟨[0, 0, 0, 1], [false, true, true, true], [[0, 1, 3, 2], [3, 0, 4, 1]]⟩]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
private theorem certRows4_3_checked : (certRows4_3.all (checkRow 6)) = true := rfl

private def certRows4_4 : List Row := [
  ⟨[0, 0, 0, 2], [false, false, false, false], [[1, 0, 3, 2], [3, 2, 1, 0]]⟩,
  ⟨[0, 0, 0, 2], [false, true, false, false], [[2, 3, 1, 0]]⟩,
  ⟨[0, 0, 0, 2], [false, false, true, false], [[1, 0, 2, 4], [2, 1, 4, 3]]⟩,
  ⟨[0, 0, 0, 2], [false, true, true, false], [[0, 1, 3, 2], [0, 1, 4, 3], [4, 5, 0, 3]]⟩]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
private theorem certRows4_4_checked : (certRows4_4.all (checkRow 6)) = true := rfl

private def certRows4_5 : List Row := [
  ⟨[0, 0, 0, 2], [false, false, false, true], [[1, 0, 3, 4], [1, 0, 4, 5], [3, 2, 1, 4]]⟩,
  ⟨[0, 0, 0, 2], [false, true, false, true], [[0, 1, 2, 3], [2, 3, 0, 1]]⟩,
  ⟨[0, 0, 0, 2], [false, false, true, true], [[1, 0, 2, 3]]⟩,
  ⟨[0, 0, 0, 2], [false, true, true, true], [[0, 1, 2, 3], [2, 0, 3, 4]]⟩]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
private theorem certRows4_5_checked : (certRows4_5.all (checkRow 6)) = true := rfl

private def certRows4_6 : List Row := [
  ⟨[0, 0, 1, 0], [false, false, false, false], [[1, 3, 2, 0], [3, 1, 0, 2]]⟩,
  ⟨[0, 0, 1, 0], [false, true, false, false], [[1, 2, 4, 0], [2, 4, 3, 1]]⟩,
  ⟨[0, 0, 1, 0], [false, false, true, false], [[1, 3, 4, 0], [1, 4, 5, 0], [3, 1, 4, 2]]⟩,
  ⟨[0, 0, 1, 0], [false, true, true, false], [[1, 2, 3, 0]]⟩]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
private theorem certRows4_6_checked : (certRows4_6.all (checkRow 6)) = true := rfl

private def certRows4_7 : List Row := [
  ⟨[0, 0, 1, 0], [false, false, false, true], [[2, 1, 0, 3]]⟩,
  ⟨[0, 0, 1, 0], [false, true, false, true], [[0, 3, 2, 1], [0, 4, 3, 1], [4, 0, 3, 5]]⟩,
  ⟨[0, 0, 1, 0], [false, false, true, true], [[0, 2, 3, 1], [2, 0, 1, 3]]⟩,
  ⟨[0, 0, 1, 0], [false, true, true, true], [[0, 1, 2, 3], [3, 0, 1, 4]]⟩]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
private theorem certRows4_7_checked : (certRows4_7.all (checkRow 6)) = true := rfl

private def certRows4_8 : List Row := [
  ⟨[0, 0, 1, 1], [false, false, false, false], [[2, 1, 0, 3], [4, 3, 1, 2]]⟩,
  ⟨[0, 0, 1, 1], [false, true, false, false], [[0, 1, 3, 4], [0, 3, 1, 2], [0, 4, 1, 3], [1, 3, 2, 5], [0, 5, 3, 4], [3, 0, 4, 5], [0, 1, 3, 5], [1, 5, 2, 4], [0, 2, 1, 5], [0, 1, 4, 5], [1, 2, 4, 5], [1, 4, 2, 3], [0, 4, 2, 3]]⟩,
  ⟨[0, 0, 1, 1], [false, false, true, false], [[0, 2, 3, 1], [0, 3, 4, 2], [0, 4, 5, 3], [1, 0, 2, 5], [1, 3, 4, 0], [2, 1, 3, 0]]⟩,
  ⟨[0, 0, 1, 1], [false, true, true, false], [[0, 1, 2, 3], [1, 3, 4, 2]]⟩]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
private theorem certRows4_8_checked : (certRows4_8.all (checkRow 6)) = true := rfl

private def certRows4_9 : List Row := [
  ⟨[0, 0, 1, 1], [false, false, false, true], [[0, 2, 1, 3], [0, 3, 2, 4], [0, 4, 3, 5], [1, 0, 5, 2], [1, 3, 0, 4], [2, 1, 0, 3]]⟩,
  ⟨[0, 0, 1, 1], [false, true, false, true], [[0, 1, 3, 2], [1, 3, 2, 4]]⟩,
  ⟨[0, 0, 1, 1], [false, false, true, true], [[0, 2, 3, 4], [0, 4, 2, 5], [1, 0, 2, 4], [0, 2, 3, 5], [0, 4, 1, 5], [2, 1, 3, 4], [0, 3, 1, 4], [1, 0, 3, 4], [1, 0, 2, 3], [1, 4, 2, 5]]⟩,
  ⟨[0, 0, 1, 1], [false, true, true, true], [[0, 1, 2, 3], [2, 3, 1, 4]]⟩]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
private theorem certRows4_9_checked : (certRows4_9.all (checkRow 6)) = true := rfl

private def certRows4_10 : List Row := [
  ⟨[0, 0, 1, 2], [false, false, false, false], [[3, 2, 1, 0]]⟩,
  ⟨[0, 0, 1, 2], [false, true, false, false], [[0, 1, 3, 2], [2, 3, 1, 0]]⟩,
  ⟨[0, 0, 1, 2], [false, false, true, false], [[1, 0, 3, 2], [0, 3, 4, 1], [5, 4, 1, 0]]⟩,
  ⟨[0, 0, 1, 2], [false, true, true, false], [[0, 1, 2, 4], [1, 2, 4, 3]]⟩]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
private theorem certRows4_10_checked : (certRows4_10.all (checkRow 6)) = true := rfl

private def certRows4_11 : List Row := [
  ⟨[0, 0, 1, 2], [false, false, false, true], [[1, 0, 2, 3], [3, 2, 0, 1]]⟩,
  ⟨[0, 0, 1, 2], [false, true, false, true], [[0, 1, 3, 4], [0, 1, 4, 5], [2, 3, 1, 4]]⟩,
  ⟨[0, 0, 1, 2], [false, false, true, true], [[0, 2, 3, 4], [1, 0, 2, 3]]⟩,
  ⟨[0, 0, 1, 2], [false, true, true, true], [[0, 1, 2, 3]]⟩]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
private theorem certRows4_11_checked : (certRows4_11.all (checkRow 6)) = true := rfl

private def certRows4 : List Row := certRows4_0 ++ certRows4_1 ++ certRows4_2 ++ certRows4_3 ++ certRows4_4 ++ certRows4_5 ++ certRows4_6 ++ certRows4_7 ++ certRows4_8 ++ certRows4_9 ++ certRows4_10 ++ certRows4_11

private theorem certRows4_checked : (certRows4.all (checkRow 6)) = true := by
  simp only [certRows4, List.all_append, certRows4_0_checked, certRows4_1_checked, certRows4_2_checked, certRows4_3_checked, certRows4_4_checked, certRows4_5_checked, certRows4_6_checked, certRows4_7_checked, certRows4_8_checked, certRows4_9_checked, certRows4_10_checked, certRows4_11_checked, Bool.and_self]

private theorem bitLists_complete (l : List Bool) : l ∈ bitLists l.length := by
  induction l with
  | nil => simp [bitLists]
  | cons a l ih =>
    cases a
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨l, ih, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨l, ih, rfl⟩)

private def encodeMask (m : ℕ) (arc : ℕ → ℕ → Bool) : List Bool :=
  (optionalPairs m).map fun ij => arc ij.1 ij.2

private theorem increasingArc_eq (m : ℕ) (arc : ℕ → ℕ → Bool)
    (hpath : ∀ x, x + 1 < m → arc x (x + 1) = true)
    {x y : ℕ} (hxy : x < y) (hy : y < m) :
    increasingArc m (encodeMask m arc) x y = arc x y := by
  by_cases h : x + 1 = y
  · subst y
    simpa [increasingArc] using (hpath x hy).symm
  · have hmem : (x,y) ∈ optionalPairs m := by
      apply List.mem_flatMap.mpr
      refine ⟨x, List.mem_range.mpr (by omega), ?_⟩
      exact List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨List.mem_range.mpr hy, by
        simpa using (show x + 1 < y by omega)⟩, rfl⟩
    have hi := List.idxOf_lt_length_iff.mpr hmem
    rw [increasingArc, if_neg h]
    change (((optionalPairs m).map fun ij => arc ij.1 ij.2)[(optionalPairs m).idxOf (x,y)]?).getD
      false = arc x y
    rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem_map, List.getElem_idxOf]
    rfl

private theorem canonArc_eq (m : ℕ) (arc : ℕ → ℕ → Bool)
    (hpath : ∀ x, x + 1 < m → arc x (x + 1) = true)
    (hflip : ∀ x y, x < y → y < m → arc y x = !(arc x y))
    {x y : ℕ} (hx : x < m) (hy : y < m) (hne : x ≠ y) :
    canonArc m (encodeMask m arc) x y = arc x y := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [canonArc, if_pos h, increasingArc_eq m arc hpath h hy]
  · rw [canonArc, if_neg (not_lt_of_gt h), if_pos h, increasingArc_eq m arc hpath h hx,
      hflip y x h hx]

private theorem select_embedding (m : ℕ) (r : Row) (arc : ℕ → ℕ → Bool) (h : checkRow m r = true) :
    ∃ e ∈ r.embeddings, fits m r (encodeMask m arc) e = true := by
  have hmask : encodeMask m arc ∈ bitLists (optionalPairs m).length := by
    simpa [encodeMask] using bitLists_complete (encodeMask m arc)
  exact List.any_eq_true.mp ((List.all_eq_true.mp h) _ hmask)


private theorem insert_path {α : Type} (arc : α → α → Bool)
    (hT : ∀ a b, a≠b → arc a b=true ∨ arc b a=true) (a : α) (l : List α)
    (ha : a∉l) (hl : l.IsChain (fun u v => arc u v=true)) :
    ∃ q : List α, q.Perm (a::l) ∧ q.IsChain (fun u v => arc u v=true) ∧
      (q.head?=some a ∨ q.head?=l.head?) := by
  induction l with
  | nil => exact ⟨[a],List.Perm.refl _,by simp,Or.inl rfl⟩
  | cons b l ih =>
    have hne : a≠b := fun h => ha (by simp [h])
    by_cases h : arc a b=true
    · exact ⟨a :: b :: l, .refl _, List.isChain_cons_cons.mpr ⟨h, hl⟩, Or.inl rfl⟩
    · have hba := (hT a b hne).resolve_left h
      have hal : a∉l := fun hh => ha (List.mem_cons_of_mem _ hh)
      obtain ⟨q,hq,hqc,hhead⟩ := ih hal hl.tail
      refine ⟨b::q,(List.Perm.cons b hq).trans (List.Perm.swap a b l),hqc.cons ?_,Or.inr rfl⟩
      intro z hz
      rcases hhead with h'|h'
      · rw [h'] at hz
        have hz' : a=z := by simpa using hz
        simpa only [← hz'] using hba
      · rw [h'] at hz
        exact hl.rel_head? hz

private theorem reorder_path {α : Type} (arc : α → α → Bool)
    (hT : ∀ a b, a≠b → arc a b=true ∨ arc b a=true) (l : List α) (hl : l.Nodup) :
    ∃ q : List α, q.Perm l ∧ q.IsChain (fun u v => arc u v=true) := by
  induction l with
  | nil => exact ⟨[],List.Perm.refl _,by simp⟩
  | cons a l ih =>
    obtain ⟨ha,hnd⟩ := List.nodup_cons.mp hl
    obtain ⟨q,hq,hc⟩ := ih hnd
    have ha' : a∉q := fun h => ha (hq.mem_iff.mp h)
    obtain ⟨r,hr,hrc,_⟩ := insert_path arc hT a q ha' hc
    exact ⟨r,hr.trans (List.Perm.cons a hq),hrc⟩

private theorem redei (n : ℕ) (arc : Fin (n+1) → Fin (n+1) → Bool)
    (hT : ∀ u v, u≠v → arc u v=true ∨ arc v u=true) :
    ∃ p : Equiv.Perm (Fin (n+1)), ∀ j : Fin n, arc (p j.castSucc) (p j.succ)=true := by
  obtain ⟨q,hq,hc⟩ := reorder_path arc hT (List.finRange (n+1)) (List.nodup_finRange _)
  have hlen : q.length=n+1 := hq.length_eq.trans List.length_finRange
  have hnd := hq.nodup_iff.mpr (List.nodup_finRange _)
  let p (i : Fin (n+1)) := q.get (Fin.cast hlen.symm i)
  have hi : Function.Injective p := hnd.injective_get.comp (Fin.cast_injective hlen.symm)
  have hs : Function.Surjective p := by
    intro y
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hq.mem_iff.mpr (List.mem_finRange y))
    exact ⟨Fin.cast hlen i, by simpa [p] using hi⟩
  let e := Equiv.ofBijective p ⟨hi, hs⟩
  refine ⟨e,?_⟩
  intro j
  have hj : j.val+1 < q.length := by rw [hlen]; have := j.isLt; omega
  exact (List.isChain_iff_getElem.mp hc) j.val hj


private theorem sound_row {n m : ℕ} (hm : 1 ≤ m)
    (tour : Fin m → Fin m → Prop)
    (htot : ∀ x y, x ≠ y → ((tour x y ∧ ¬ tour y x) ∨ (tour y x ∧ ¬ tour x y)))
    (parent : Fin n → Fin n) (dirOut : Fin n → Bool)
    (hpar : ∀ i : Fin n, 0 < i.val → (parent i).val < i.val)
    (r : Row) (hcert : checkRow m r = true)
    (hLen : r.parents.length = n)
    (hParents : ∀ i : Fin n, 0 < i.val → r.parents[i.val]? = some (parent i).val)
    (hDirs : ∀ i : Fin n, 0 < i.val → r.directions[i.val]? = some (dirOut i)) :
    ∃ emb : Fin n ↪ Fin m, ∀ i : Fin n, 0 < i.val →
      if dirOut i then tour (emb (parent i)) (emb i) else tour (emb i) (emb (parent i)) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  let arc (x y : Fin (k+1)) := decide (tour x y)
  obtain ⟨p, hp⟩ := redei k arc (fun x y hxy => by
    rcases htot x y hxy with h | h
    · exact Or.inl (by simpa [arc] using h.1)
    · exact Or.inr (by simpa [arc] using h.1))
  let f (x : ℕ) : Fin (k + 1) := ⟨x % (k + 1), Nat.mod_lt _ (by omega)⟩
  let Q (x y : ℕ) := arc (p (f x)) (p (f y))
  have hf (x : ℕ) (hx : x < k+1) : (f x).val = x := Nat.mod_eq_of_lt hx
  have hpath (x : ℕ) (hx : x + 1 < k+1) : Q x (x + 1) = true := by
    let j : Fin k := ⟨x, by omega⟩
    have hfirst : f x = j.castSucc := Fin.ext (hf x (by omega))
    have hnext : f (x + 1) = j.succ := Fin.ext (hf (x + 1) hx)
    simpa only [Q, hfirst, hnext] using hp j
  have hflip (x y : ℕ) (hxy : x < y) (hy : y < k + 1) : Q y x = !Q x y := by
    have hne : f x ≠ f y := by
      intro he
      have hh := congrArg Fin.val he
      rw [hf x (hxy.trans hy), hf y hy] at hh
      omega
    rcases htot _ _ (fun he => hne (p.injective he)) with h | h
    · simp [Q, arc, h.1, h.2]
    · simp [Q, arc, h.1, h.2]
  obtain ⟨l, _, hl⟩ := select_embedding _ r Q hcert
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hl
  obtain ⟨⟨⟨hL, hN⟩, hB⟩, hStep⟩ := hl
  have hL' : l.length = n := hL.trans hLen
  let j (i : Fin n) : Fin l.length := i.cast hL'.symm
  let E (i : Fin n) : Fin (k + 1) :=
  ⟨l.get (j i), hB _ (List.get_mem l (j i))⟩
  have hE : Function.Injective E := by
    intro x y hxy
    exact Fin.cast_injective _ (hN.injective_get (congrArg Fin.val hxy))
  let emb : Fin n ↪ Fin (k + 1) := ⟨p ∘ E, p.injective.comp hE⟩
  refine ⟨emb, ?_⟩
  intro i hi
  have hj : i.val - 1 ∈ List.range (r.parents.length - 1) := List.mem_range.mpr (by
    rw [hLen]; have := i.isLt; omega)
  have he := hStep (i.val - 1) hj
  have hiEq : i.val - 1 + 1 = i.val := by omega
  simp only [hiEq, hParents i hi, hDirs i hi, Option.getD_some] at he
  have hpLt : (parent i).val < l.length := by rw [hL']; exact (parent i).isLt
  have hiLt : i.val < l.length := by rw [hL']; exact i.isLt
  rw [List.getElem?_eq_getElem hpLt, List.getElem?_eq_getElem hiLt] at he
  simp only [Option.getD_some] at he
  change (if dirOut i then canonArc (k+1) (encodeMask (k+1) Q) (E (parent i)).val (E i).val
    else canonArc (k+1) (encodeMask (k+1) Q) (E i).val (E (parent i)).val) = true at he
  have hne : (E (parent i)).val ≠ (E i).val := by
    intro h
    exact (Nat.ne_of_lt (hpar i hi)) (congrArg Fin.val (hE (Fin.ext h)))
  have hforward := canonArc_eq (k+1) Q hpath hflip (E (parent i)).isLt (E i).isLt hne
  have hback := canonArc_eq (k+1) Q hpath hflip (E i).isLt (E (parent i)).isLt hne.symm
  rw [hforward, hback] at he
  have hfE (i : Fin n) : f (E i).val = E i := Fin.ext (hf _ (E i).isLt)
  cases hdir : dirOut i <;> simpa [hdir, Q, arc, hfE, emb] using he

private theorem selectRow2 (d1 : Bool) :
    ∃ r ∈ certRows2, r.parents = [0,0] ∧ r.directions = [false,d1] := by
  let j : ℕ := (if d1 then 1 else 0)
  have hLen : certRows2.length = 2 := rfl
  have hJ : j < certRows2.length := by
    rw [hLen]
    have h1 : (if d1 then (1 : ℕ) else 0) ≤ 1 := by cases d1 <;> decide
    dsimp [j]
    omega
  refine ⟨certRows2[j]'hJ, List.getElem_mem hJ, ?_, ?_⟩
  all_goals cases d1 <;> rfl

private theorem selectRow3 (a : Fin 2) (d1 d2 : Bool) :
    ∃ r ∈ certRows3, r.parents = [0,0,a.val] ∧ r.directions = [false,d1,d2] := by
  let j : ℕ := a.val * 4 + (if d1 then 1 else 0) + (if d2 then 2 else 0)
  have hLen : certRows3.length = 8 := rfl
  have hJ : j < certRows3.length := by
    rw [hLen]
    have ha := a.isLt
    have h1 : (if d1 then (1 : ℕ) else 0) ≤ 1 := by cases d1 <;> decide
    have h2 : (if d2 then (2 : ℕ) else 0) ≤ 2 := by cases d2 <;> decide
    dsimp [j]
    omega
  refine ⟨certRows3[j]'hJ, List.getElem_mem hJ, ?_, ?_⟩
  all_goals fin_cases a <;> cases d1 <;> cases d2 <;> rfl

private theorem selectRow4 (a : Fin 2) (b : Fin 3) (d1 d2 d3 : Bool) :
    ∃ r ∈ certRows4, r.parents = [0,0,a.val,b.val] ∧ r.directions = [false,d1,d2,d3] := by
  let j : ℕ := (a.val * 3 + b.val) * 8 + (if d1 then 1 else 0) + (if d2 then 2 else 0) + (if d3 then 4 else 0)
  have hLen : certRows4.length = 48 := rfl
  have hJ : j < certRows4.length := by
    rw [hLen]
    have ha := a.isLt
    have hb := b.isLt
    have h1 : (if d1 then (1 : ℕ) else 0) ≤ 1 := by cases d1 <;> decide
    have h2 : (if d2 then (2 : ℕ) else 0) ≤ 2 := by cases d2 <;> decide
    have h3 : (if d3 then (4 : ℕ) else 0) ≤ 4 := by cases d3 <;> decide
    dsimp [j]
    omega
  refine ⟨certRows4[j]'hJ, List.getElem_mem hJ, ?_, ?_⟩
  all_goals fin_cases a <;> fin_cases b <;> cases d1 <;> cases d2 <;> cases d3 <;> rfl

theorem n234_sumner_tournament_ok : SumnerTournamentTreesDag.Specs.SmallTreesTwoToFourSumnerShardSpec := by
  intro n hn hn4 tour htot parent d hp
  classical
  have hcases : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · have h1 : (parent (1 : Fin 2)).val = 0 := by have h := hp 1 (by decide); omega
    obtain ⟨r, hr, hP, hD⟩ := selectRow2 (d 1)
    refine sound_row (by decide) tour htot parent d hp r
      ((List.all_eq_true.mp certRows2_checked) r hr) (by rw [hP]; rfl) ?_ ?_
    · intro i hi
      fin_cases i
      · exact (Nat.lt_irrefl _ hi).elim
      · simp [hP, h1]
    · intro i hi
      fin_cases i
      · exact (Nat.lt_irrefl _ hi).elim
      · simp [hD]
  · have h1 : (parent (1 : Fin 3)).val = 0 := by have h := hp 1 (by decide); omega
    let a : Fin 2 := ⟨(parent 2).val, hp 2 (by decide)⟩
    obtain ⟨r, hr, hP, hD⟩ := selectRow3 a (d 1) (d 2)
    refine sound_row (by decide) tour htot parent d hp r
      ((List.all_eq_true.mp certRows3_checked) r hr) (by rw [hP]; rfl) ?_ ?_
    · intro i hi
      fin_cases i
      · exact (Nat.lt_irrefl _ hi).elim
      · simp [hP, h1]
      · simp [hP, h1, a]
    · intro i hi
      fin_cases i
      · exact (Nat.lt_irrefl _ hi).elim
      · simp [hD]
      · simp [hD]
  · have h1 : (parent (1 : Fin 4)).val = 0 := by have h := hp 1 (by decide); omega
    let a : Fin 2 := ⟨(parent 2).val, hp 2 (by decide)⟩
    let b : Fin 3 := ⟨(parent 3).val, hp 3 (by decide)⟩
    obtain ⟨r, hr, hP, hD⟩ := selectRow4 a b (d 1) (d 2) (d 3)
    refine sound_row (by decide) tour htot parent d hp r
      ((List.all_eq_true.mp certRows4_checked) r hr) (by rw [hP]; rfl) ?_ ?_
    · intro i hi
      fin_cases i
      · exact (Nat.lt_irrefl _ hi).elim
      · simp [hP, h1]
      · simp [hP, h1, a]
      · simp [hP, h1, b]
    · intro i hi
      fin_cases i
      · exact (Nat.lt_irrefl _ hi).elim
      · simp [hD]
      · simp [hD]
      · simp [hD]

end SumnerTournamentTreesDag.SmallTreesTwoToFourSumnerShard
