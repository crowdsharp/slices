import KotzigUniquePathDag.Specs
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace KotzigUniquePathDag.PathLengthsThreeToFiveKotzigEliminator

open KotzigUniquePathDag.Specs

private abbrev Edge := ℕ × ℕ

private def atIndex [Inhabited α] (s : List α) (i : ℕ) : α := s.getD i default

private theorem atMem [Inhabited α] {s : List α} {i : ℕ} (hi : i < s.length) :
    atIndex s i ∈ s := by
  unfold atIndex
  rw [← List.getElem_eq_getD (h := hi)]
  exact List.getElem_mem _

private theorem atOfFn [Inhabited α] {n : ℕ} (f : Fin n → α) (i : Fin n) :
    atIndex (List.ofFn f) i.val = f i := by
  unfold atIndex
  rw [← List.getElem_eq_getD (h := by simp)]
  simp

private theorem atMap [Inhabited α] [Inhabited β] {s : List α} (f : α → β)
    {i : ℕ} (hi : i < s.length) : atIndex (s.map f) i = f (atIndex s i) := by
  unfold atIndex
  rw [← List.getElem_eq_getD (h := by simpa using hi), ← List.getElem_eq_getD (h := hi)]
  simp

private theorem prefixAt [Inhabited α] {L M : List α} (h : L <+: M) {i} (hi : i < L.length) :
    atIndex M i = atIndex L i := by
  obtain ⟨T, rfl⟩ := h
  simp only [atIndex, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private def choices : ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | r+1, n, used =>
    ((List.range (n+1)).filter (fun i => !(used.contains i))).flatMap (fun i =>
      (choices r (max n (i+1)) (i :: used)).map (i :: ·))

private def labelCount (n : ℕ) (p : List ℕ) : ℕ :=
  p.foldl (fun s i => max s (i + 1)) n

private theorem extendOne [Inhabited α] (L : List α) (x : α) (hL : L.Nodup) :
    ∃ M i, L <+: M ∧ M.Nodup ∧ i ≤ L.length ∧
      M.length = max L.length (i+1) ∧ i < M.length ∧ atIndex M i = x := by
  classical
  by_cases hm : x ∈ L
  · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
    refine ⟨L, i, List.prefix_rfl, hL, hi.le, (max_eq_left (by omega)).symm, hi, ?_⟩
    unfold atIndex
    rwa [← List.getElem_eq_getD (h := hi)]
  · refine ⟨L ++ [x], L.length, ⟨[x], rfl⟩, ?_, le_rfl, ?_, by simp, ?_⟩
    · exact List.nodup_append'.mpr ⟨hL, by simp, by simpa using hm⟩
    · simp
    · simp [atIndex, List.getD_eq_getElem?_getD]

private theorem encode [Inhabited α] (xs L : List α) (used : List ℕ) (hL : L.Nodup)
    (hx : xs.Nodup) (hu : ∀ i ∈ used, i < L.length)
    (ha : ∀ i ∈ used, ∀ x ∈ xs, atIndex L i ≠ x) :
    ∃ M q, q ∈ choices xs.length L.length used ∧ L <+: M ∧ M.Nodup ∧
      M.length = labelCount L.length q ∧ q.map (atIndex M) = xs ∧ ∀ i ∈ q, i < M.length := by
  induction xs generalizing L used with
  | nil => exact ⟨L, [], by simp [choices], List.prefix_rfl, hL, rfl, rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨T, i, hp, hT, hi, hlen, hiT, read⟩ := extendOne L x hL
    have hiu : i ∉ used := by
      intro hm
      exact ha i hm x (by simp) ((prefixAt hp (hu i hm)).symm.trans read)
    have htU : ∀ j ∈ i :: used, j < T.length := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hiT
      · exact (hu j hj).trans_le hp.length_le
    have htA : ∀ j ∈ i :: used, ∀ a ∈ xs, atIndex T j ≠ a := by
      intro j hj a hax
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [read]
        intro h
        exact (List.nodup_cons.mp hx).1 (h ▸ hax)
      · rw [prefixAt hp (hu j hj)]
        exact ha j hj a (by simp [hax])
    obtain ⟨M, q, hq, ht, hM, hsize, hmap, hb⟩ :=
      ih T (i :: used) hT (List.nodup_cons.mp hx).2 htU htA
    have hchoice : i :: q ∈ choices (xs.length + 1) L.length used := by
      rw [choices]
      apply List.mem_flatMap.mpr
      refine ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · simp [hiu]
      · exact List.mem_map.mpr ⟨q, by rwa [← hlen], rfl⟩
    refine ⟨M, i :: q, hchoice, hp.trans ht, hM, ?_, ?_, ?_⟩
    · simpa only [labelCount, List.foldl_cons, ← hlen] using hsize
    · simp only [List.map_cons, prefixAt ht hiT, read, hmap]
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hiT.trans_le ht.length_le
      · exact hb j hj

private def full (a b : ℕ) (p : List ℕ) : List ℕ := a :: (p ++ [b])

private def pathEdges (k : ℕ) (p : List ℕ) : List Edge :=
  (List.range k).map (fun i => (atIndex p i, atIndex p (i + 1)))

private def cycleEdges (k : ℕ) : List Edge :=
  ((List.range k).map (fun i => (i, i+1))) ++ [(0,k)]

private def EdgeOK [Inhabited α] (adj : α → α → Bool) (L : List α) (E : List Edge) : Prop :=
  ∀ e ∈ E, e.1 < L.length ∧ e.2 < L.length ∧
    adj (atIndex L e.1) (atIndex L e.2) = true

private theorem edgePrefix [Inhabited α] {adj : α → α → Bool} {L M : List α} {E}
    (hp : L <+: M) (h : EdgeOK adj L E) : EdgeOK adj M E := by
  intro e he
  obtain ⟨ha, hb, ha'⟩ := h e he
  exact ⟨ha.trans_le hp.length_le, hb.trans_le hp.length_le,
    by simpa only [prefixAt hp ha, prefixAt hp hb] using ha'⟩

private theorem completeEnough [Inhabited α] (t a b : ℕ) (adj : α → α → Bool) (L : List α)
    (ha : a < L.length) (hb : b < L.length) (hL : L.Nodup)
    (p : Fin (t+1+1) → α) (h0 : p 0 = atIndex L a) (h1 : p (Fin.last (t+1)) = atIndex L b)
    (hi : Function.Injective p) (hstep : ∀ i : Fin (t+1), adj (p i.castSucc) (p i.succ) = true) :
    ∃ M q, q ∈ choices t L.length [a,b] ∧ L <+: M ∧ M.Nodup ∧
      M.length = labelCount L.length q ∧ EdgeOK adj M (pathEdges (t+1) (full a b q)) := by
  let mid (i : Fin t) := p ⟨i.val + 1, by omega⟩
  have hm : (List.ofFn mid).Nodup := by
    apply List.nodup_ofFn_ofInjective
    intro x y he
    exact Fin.ext (by have h := congrArg Fin.val (hi he); change x.val+1 = y.val+1 at h; omega)
  have hmavoids (i) (hui : i ∈ [a,b]) (x) (hxm : x ∈ List.ofFn mid) :
      atIndex L i ≠ x := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hxm
    intro he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hui
    rcases hui with rfl | rfl
    · have eq := congrArg Fin.val (hi (h0.trans he))
      change 0 = j.val + 1 at eq
      omega
    · have eq := congrArg Fin.val (hi (h1.trans he))
      change t + 1 = j.val + 1 at eq
      have h := j.isLt
      omega
  obtain ⟨M, q, hq, hpre, hM, hsize, hmap, hbound⟩ := encode
    (List.ofFn mid) L [a,b] hL hm (by simp [ha,hb]) hmavoids
  have hlen : q.length = t := by simpa using congrArg List.length hmap
  have hfullLen : (full a b q).length = t + 1 + 1 := by simp [full, hlen]
  have hsplit : List.ofFn p = p 0 :: (List.ofFn mid ++ [p (Fin.last (t+1))]) := by
    rw [List.ofFn_succ', List.concat_eq_append]
    rw [List.ofFn_succ]
    rfl
  have hFull : (full a b q).map (atIndex M) = List.ofFn p := by
    simp only [full, List.map_cons, List.map_append, List.map_nil, hmap, hsplit,
      prefixAt hpre ha, prefixAt hpre hb, h0, h1]
  have allBound (i : ℕ) (h : i ∈ full a b q) : i < M.length := by
    simp only [full, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl
    · exact ha.trans_le hpre.length_le
    · exact hbound i h
    · exact hb.trans_le hpre.length_le
  refine ⟨M, q, by simpa only [List.length_ofFn] using hq, hpre, hM, hsize, ?_⟩
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  have hi₁ := List.mem_range.mp hi
  have hr (j : Fin (t+1+1)) :
      atIndex M (atIndex (full a b q) j.val) = p j := by
    rw [← atMap (atIndex M) (by rw [hfullLen]; exact j.isLt), hFull, atOfFn]
  let j : Fin (t+1) := ⟨i, hi₁⟩
  refine ⟨allBound _ (atMem (by omega)), allBound _ (atMem (by omega)), ?_⟩
  change adj (atIndex M (atIndex (full a b q) j.castSucc.val))
    (atIndex M (atIndex (full a b q) j.succ.val)) = true
  rw [hr, hr]
  exact hstep j

theorem uniquePath {k n : ℕ} {adj : Fin n → Fin n → Bool} (h : IsUniquePkGraph k n adj)
    {u v : Fin n} (huv : u ≠ v) :
    ∃! p : Fin (k + 1) → Fin n, p 0 = u ∧ p (Fin.last k) = v ∧
      Function.Injective p ∧ ∀ t : Fin k, adj (p t.castSucc) (p t.succ) = true := by
  let S := Finset.univ.filter (fun p : Fin (k + 1) → Fin n =>
    p 0 = u ∧ p (Fin.last k) = v ∧ Function.Injective p ∧
      ∀ t : Fin k, adj (p t.castSucc) (p t.succ) = true)
  have cardS : S.card = 1 := h.2.2 u v huv
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp cardS
  have hmem : p ∈ S := hp.symm ▸ Finset.mem_singleton_self p
  refine ⟨p, (Finset.mem_filter.mp hmem).2, ?_⟩
  intro q hq
  have hq' : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
  exact Finset.mem_singleton.mp (hp ▸ hq')

private def decode (k x : ℕ) : List ℕ :=
  (List.range (k+1)).map (fun i => x / 16^i % 16)

private def uses (E : List Edge) (e : Edge) : Bool := E.contains e || E.contains e.swap

private def collisionOK (k n : ℕ) (E : List Edge) (x y : ℕ) : Bool :=
  let p := decode k x
  let q := decode k y
  (p.all (fun i => decide (i < n))) &&
  (q.all (fun i => decide (i < n))) &&
  decide (p.Nodup ∧ q.Nodup ∧ p ≠ q ∧ atIndex p 0 = atIndex q 0 ∧
    atIndex p k = atIndex q k ∧ atIndex p 0 ≠ atIndex p k) &&
  (pathEdges k p).all (uses E) && (pathEdges k q).all (uses E)

private theorem decodeLength (k x : ℕ) : (decode k x).length = k + 1 := by
  simp [decode]

private theorem collisionImpossible {n k : ℕ} {adj : Fin n → Fin n → Bool}
    [Inhabited (Fin n)] (h : IsUniquePkGraph k n adj) (L : List (Fin n)) (E : List Edge)
    (hL : L.Nodup) (he : EdgeOK adj L E)
    (x y : ℕ) (hc : collisionOK k L.length E x y = true) : False := by
  let p := decode k x
  let q := decode k y
  simp only [collisionOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hpBound,hqBound⟩, hp₀,hq₀, hpq, hstart, hlast, hne⟩, hpe⟩, hqe⟩ := hc
  have edgeValid (e : Edge) (hv : uses E e = true) :
      adj (atIndex L e.1) (atIndex L e.2) = true := by
    simp only [uses, Bool.or_eq_true, List.contains_iff_mem] at hv
    rcases hv with hm | hm
    · exact (he e hm).2.2
    · exact (h.2.1 _ _).trans (he e.swap hm).2.2
  have getBound (s : List ℕ) (hs : s.length = k+1)
    (hb : s.all (fun i => decide (i < L.length)) = true) (i : Fin (k+1)) :
      atIndex s i.val < L.length :=
    of_decide_eq_true (List.all_eq_true.mp hb _ (atMem (hs.symm ▸ i.isLt)))
  have readInj (a b : ℕ) (ha : a < L.length) (hb : b < L.length) (heq : atIndex L a = atIndex L b) :
      a = b := (hL.getD_inj ha hb).mp heq
  let lift (s : List ℕ) (i : Fin (k+1)) := atIndex L (atIndex s i.val)
  have hLift (s : List ℕ) (hs : s.length = k+1) (hsn : s.Nodup)
      (hb : s.all (fun i => decide (i < L.length)) = true)
      (hse : (pathEdges k s).all (uses E) = true) :
      Function.Injective (lift s) ∧ ∀ i : Fin k, adj (lift s i.castSucc) (lift s i.succ) = true := by
    constructor
    · intro i j heq
      apply Fin.ext
      apply (hsn.getD_inj (hs.symm ▸ i.isLt) (hs.symm ▸ j.isLt)).mp
      exact readInj _ _ (getBound s hs hb i) (getBound s hs hb j) heq
    · intro i
      exact edgeValid _ (List.all_eq_true.mp hse _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩))
  have hLp := hLift p (decodeLength k x) hp₀ hpBound hpe
  have hLq := hLift q (decodeLength k y) hq₀ hqBound hqe
  have bNe : lift p 0 ≠ lift p (Fin.last k) :=
    fun hh => hne (readInj _ _ (getBound p (decodeLength k x) hpBound 0)
      (getBound p (decodeLength k x) hpBound (Fin.last k)) hh)
  obtain ⟨z, _, hz⟩ := uniquePath h bNe
  have hpz : lift p = z := hz _ ⟨rfl,rfl,hLp⟩
  have hqz : lift q = z := hz _ ⟨congrArg (atIndex L) hstart.symm, congrArg (atIndex L) hlast.symm,hLq⟩
  apply hpq
  apply List.ext_getElem ((decodeLength k x).trans (decodeLength k y).symm)
  intro i hi hj
  let j : Fin (k+1) := ⟨i, (decodeLength k x) ▸ hi⟩
  rw [List.getElem_eq_getD default, List.getElem_eq_getD default]
  exact readInj _ _ (getBound p (decodeLength k x) hpBound j) (getBound q (decodeLength k y) hqBound j)
    (congrFun (hpz.trans hqz.symm) j)

private inductive Plan
  | collision (x y : ℕ)
  | extend (a b : ℕ) (leaves : List (ℕ × ℕ))

/- Each row is keyed by the enumeration order of the first required path.
   A collision stores the two paths in base 16, with the first vertex in the lowest digit.
   An extension asks for a second required path and stores a collision for every extension. -/
private def rows : ℕ → List Plan
  | 3 => [.collision 8976 8496,
      .collision 16912 16944,
      .collision 8976 8496,
      .collision 16912 16944,
      .collision 16402 16434,
      .collision 17153 17185,
      .collision 21008 21040]
  | 4 => [.collision 274960 271120,
      .collision 340496 336656,
      .extend 1 3 [(213520, 205840), (340496, 341008), (213520, 205840), (340496, 341008), (336704, 336192), (144400, 144464), (406032, 406544), (205120, 213280), (340496, 341008), (213520, 205840), (340496, 344592), (336704, 336192), (274960, 283152), (406032, 414224), (205120, 213280), (340496, 341008), (213520, 205840), (213520, 217616), (144400, 144464), (274960, 283152), (406032, 406544), (205120, 205136), (205120, 205136), (406032, 406544), (206096, 205120), (213520, 205840), (406032, 406544), (214288, 205120), (213520, 205840), (406032, 406544), (144400, 136544), (144400, 156944), (274960, 288016), (471568, 472080)],
      .collision 274960 283152,
      .collision 274960 275728,
      .collision 213520 214288,
      .collision 332340 352820,
      .collision 274960 271120,
      .collision 336656 336704,
      .collision 274960 266800,
      .collision 274960 283152,
      .collision 274960 275728,
      .collision 340496 344592,
      .collision 340496 352784,
      .collision 144400 136000,
      .collision 206096 205120,
      .extend 0 3 [(274960, 271120), (340496, 336656), (274960, 271120), (340496, 344848), (336656, 336704), (344848, 332608), (353040, 332608), (144400, 136000), (274960, 275728), (274960, 271120), (340496, 344592), (336656, 336704), (274960, 283152), (406032, 414224), (144400, 136000), (340496, 341008), (274960, 271120), (213520, 217616), (344848, 332608), (274960, 283152), (344848, 353040), (136000, 143696), (144400, 136000), (274960, 275984), (336656, 336704), (274960, 271120), (406032, 402192), (144400, 136000), (274960, 271120), (406032, 410384), (136000, 136784), (402192, 402240), (353281, 328753), (422672, 422720)],
      .collision 340496 336704,
      .collision 144385 144465,
      .collision 340993 344865,
      .collision 213010 214370,
      .collision 136000 143696,
      .collision 213520 205840,
      .collision 206352 205136,
      .collision 74560 74576,
      .collision 340496 340544,
      .collision 406032 402240,
      .collision 144400 144464,
      .collision 344082 328754,
      .collision 274960 287248,
      .collision 327971 352547,
      .collision 274960 276048,
      .collision 213520 214608,
      .collision 327971 354083]
  | 5 => [.collision 5517840 5456400,
      .collision 6566416 6504976,
      .extend 0 2 [(2442000, 2176080), (6566416, 6574608), (4534800, 4411920), (4534800, 4411920), (6566416, 6574608), (5517840, 5648912), (3428880, 3568144), (4534800, 4411920), (5517840, 5387280), (4534800, 4411920), (5517840, 5387280), (6566416, 6574608), (6566416, 6574608), (6566416, 6574608), (4534800, 4411920), (4534800, 4411920), (4400400, 4399440), (6566416, 6574608), (5517840, 5648912), (6566416, 6574608), (5517840, 5665296), (5517840, 5387792), (4534800, 4411920), (5517840, 5387792), (6566416, 6574608), (6566416, 6574608), (6566416, 6574608), (4534800, 4411920), (3428880, 3429904), (3428880, 3429904), (6763024, 6763600), (7614992, 7623184), (2455056, 2189136), (6783504, 6783568), (5517840, 5387280), (6566416, 6574608), (5517840, 5514000), (4547088, 4530960), (6566416, 6574608), (6628112, 6636304), (3428880, 3307024), (5517840, 5387280), (5517840, 5387280), (4400400, 4399440), (4547088, 4400720), (6566416, 6574608), (6566416, 6574608), (6566416, 6574608), (4534800, 4411920), (4534800, 4411920), (4534800, 4411920), (6566416, 6574608), (4534800, 4411920), (6566416, 6631952), (4534800, 4411920), (5517840, 5387792), (5517840, 5387792), (5517840, 5387792), (6566416, 6574608), (6566416, 6574608), (6566416, 6574608), (5517840, 5648912), (5517840, 5648912), (5517840, 5648912), (7746064, 7746640), (7614992, 7746064), (7746064, 7746640), (7746064, 7746640), (4534800, 4411920), (5517840, 5387280), (4534800, 4411920), (5517840, 5387280), (5517840, 5387280), (5517840, 5387280), (5517840, 5387280), (2442000, 2311440), (4530960, 4400656), (4534800, 4411920), (4534800, 4411920), (5517840, 5387792), (5517840, 5648912), (3428880, 3568144), (4400400, 4530960), (4400400, 4400656), (4534800, 4411920), (4534800, 4411920), (3428880, 3429904), (5517840, 5648912), (5517840, 5665296), (6566416, 6574608), (6566416, 6574608), (6566416, 6574608), (6566416, 6574608), (4600336, 4534800), (6566416, 6574608), (6566416, 6574608), (6566416, 6631952), (6566416, 6574608), (6566416, 6574608), (6566416, 6763024), (6566416, 6574608), (6566416, 6574608), (3428880, 3294480), (4416016, 4400400), (5517840, 5387280), (6566416, 6574608), (6505744, 6497552), (6566416, 6574608), (3428880, 3307024), (4534800, 4411920), (4534800, 4411920), (4534800, 4411920), (6566416, 6574608), (4534800, 4411920), (4534800, 4600336), (4534800, 4411920), (5517840, 5387280), (5517840, 5387280), (2442000, 2176080), (4416016, 4416080), (6566416, 6574608), (6566416, 6574608), (6566416, 6574608), (3428880, 3429904), (3428880, 3429904), (3428880, 3429904), (5517840, 5648912), (5517840, 5648912), (5517840, 5648912), (6566416, 6574608), (6566416, 6574608), (6566416, 6574608), (2451216, 2192976), (6763024, 6763600), (7614992, 7623184), (6783504, 6783568), (5517840, 5514000), (4534800, 4411920), (4420112, 4530960), (5517840, 5387280), (5517840, 5387280), (7614992, 7623184), (4534800, 4411920), (3428880, 3294480), (4551184, 4400400), (5517840, 5388048), (7614992, 7623184), (3428880, 3430160), (3428880, 3311376), (5517840, 5514000), (2442000, 2311440), (4530960, 4400912), (5517840, 5387280), (6505729, 6497537), (7614992, 7623184), (4534800, 4411920), (4534800, 4411920), (4534800, 4411920), (5517840, 5388048), (7614992, 7623184), (5517840, 5714448), (3428880, 3637776), (6566416, 6574608), (6566416, 6574608), (6566416, 6574608), (6566416, 6574608), (6566416, 6574608), (6566416, 6574608), (6566416, 6574608), (6566416, 6574608), (6566416, 6574608), (6566416, 6574608), (6566416, 6574608), (6566416, 6574608), (6566416, 6574608), (4400400, 4530960), (3428880, 3294480), (4400400, 4400912), (4534800, 4411920), (4534800, 4411920), (4534800, 4411920), (5517840, 5387280), (3429889, 3298817), (7614992, 7623184), (3428880, 3430160), (5517840, 5714448), (7614992, 7623184), (5517840, 5734928), (2442000, 2176080), (5517840, 5387280), (4400400, 4399440), (4401168, 4532240), (6763024, 6763600), (6763024, 6763600), (4534800, 4411920), (6763024, 6763600), (7614992, 7623184), (7614992, 7623184), (7614992, 7623184), (7614992, 7623184), (4400400, 4399440), (4534800, 4411920), (3428880, 3430240), (4555280, 4401232), (8871954, 8872018), (7877136, 7877712), (8663568, 8671760), (6784257, 6784289), (7901712, 7901776)],
      .collision 5517840 5648912,
      .collision 5517840 5530128,
      .collision 4534800 4547088,
      .collision 6763024 6435920,
      .collision 5517840 5456400,
      .collision 6504976 6435856,
      .collision 5517840 5387280,
      .collision 5517840 5648912,
      .collision 5517840 5530128,
      .collision 6566416 6631952,
      .collision 6566416 6763024,
      .collision 3428880 3294480,
      .collision 4416016 4400400,
      .collision 3294480 3416400,
      .collision 6566416 6505744,
      .collision 4547088 4399440,
      .collision 2311440 2311760,
      .collision 6763024 6763600,
      .collision 5517840 5514768,
      .collision 4534800 4411920,
      .collision 4420112 4400656,
      .collision 2311696 2188368,
      .collision 5517840 5457424,
      .collision 7614992 7554576,
      .collision 3428880 3429904,
      .collision 3429904 3282512,
      .collision 5517840 5714448,
      .collision 7737908 7475284,
      .collision 5517840 5535248,
      .collision 4534800 4552208,
      .collision 7877136 7877712,
      .collision 4534800 4268880,
      .collision 2319376 2319440,
      .collision 1193040 1393440,
      .collision 5517840 5648912,
      .collision 2311696 2188368,
      .collision 4534800 4412944,
      .collision 6763024 6763600,
      .collision 5517840 5456400,
      .collision 6504976 6497296,
      .collision 5517840 5514000,
      .collision 5517840 5648912,
      .collision 5517840 5514000,
      .collision 6566416 6631952,
      .collision 6566416 6763024,
      .collision 5517840 5387280,
      .collision 6505744 6497552,
      .collision 5517840 5387280,
      .collision 6566416 6574608,
      .collision 3428880 3429904,
      .collision 6566416 6574608,
      .collision 6763024 6763600,
      .collision 6435856 6435920,
      .collision 4534800 4400656,
      .collision 5517840 5519120,
      .collision 5517840 5530128,
      .collision 5517840 5530128,
      .collision 5517840 5530128,
      .collision 5517840 5645072,
      .collision 4547088 4400720,
      .collision 5517840 5714448,
      .collision 7742224 7418960,
      .collision 6435920 6767392,
      .collision 5517840 5726736,
      .collision 7877136 7877712,
      .collision 4534800 4411920,
      .collision 6435856 6435920,
      .collision 5517840 5387280,
      .collision 5517840 5648912,
      .collision 6435856 6435920,
      .collision 6631952 6632464,
      .collision 6763024 6763536,
      .collision 5517840 5456400,
      .collision 5517840 5518864,
      .collision 3428880 3294480,
      .collision 5517840 5648912,
      .collision 5517840 5514768,
      .collision 5517840 5456400,
      .collision 6763024 6435920,
      .collision 5517840 5317440,
      .collision 5517840 5518864,
      .collision 2442000 2176080,
      .collision 4416016 4416080,
      .collision 6636304 6370384,
      .collision 4547088 4400720,
      .collision 6763024 6763600,
      .collision 2311696 2188368,
      .collision 5517840 5457424,
      .collision 5517840 5519120,
      .collision 5517840 5530128,
      .collision 5517840 5530128,
      .collision 5517840 5530128,
      .collision 6566416 6636304,
      .collision 6566416 6574608,
      .collision 5517840 5714448,
      .collision 5517840 5531408,
      .collision 6566416 6759232,
      .collision 7680528 7750480,
      .collision 7877136 7877712,
      .collision 3294480 3416400,
      .collision 6505744 6435920,
      .collision 3294480 3282000,
      .collision 6566416 6505744,
      .collision 4400656 4399440,
      .collision 2311440 2311696,
      .collision 2311440 2323984,
      .collision 5517840 5387280,
      .collision 5517840 5387792,
      .collision 5517840 5387280,
      .collision 6566416 6574608,
      .collision 4400656 4531728,
      .collision 6566416 6574608,
      .collision 3428880 3629584,
      .extend 0 2 [(5517840, 5387280), (5517840, 5530128), (5517840, 5456400), (4534800, 4547088), (6566416, 6504976), (5517840, 5648912), (7746064, 7484432), (4534800, 4411920), (6435856, 6435920), (4534800, 4268880), (6435856, 6435920), (2319376, 2319440), (6566416, 6574608), (7484432, 7484496), (5517840, 5456400), (4534800, 4416016), (2311440, 2310480), (5517840, 5530128), (5517840, 5648912), (6566416, 6636048), (5517840, 5665296), (6504976, 6497296), (4534800, 4411920), (7484432, 7484944), (2311696, 2188368), (6566416, 6574608), (5517840, 5534224), (6631952, 6632464), (3429904, 3282000), (2577424, 2577936), (6763024, 6763536), (5517840, 5535248), (5517840, 5387280), (8533008, 8533072), (5517840, 5387280), (5517840, 5530128), (5517840, 5514000), (5517840, 5645072), (5517840, 5514000), (5517840, 5387280), (7484432, 7484496), (5517840, 5387280), (6435856, 6435920), (2311440, 2310480), (6435856, 6435920), (2311696, 2188368), (6566416, 6574608), (7484432, 7484496), (5517840, 5456400), (2315280, 2311440), (4534800, 4268880), (5517840, 5530128), (6631952, 6632464), (6566416, 6631952), (5517840, 5665296), (6504976, 6497296), (5517840, 5387280), (7484432, 7484944), (2319376, 2319440), (6566416, 6574608), (5517840, 5534224), (5517840, 5648912), (5517840, 5648912), (5517840, 5648912), (7746064, 7746576), (7614992, 7746064), (5517840, 5387280), (7746064, 7746576), (4534800, 4411920), (6435856, 6435920), (2315280, 2311440), (2511888, 2311440), (5517840, 5518864), (5517840, 5387280), (7484432, 7484496), (5517840, 5387280), (6435856, 6435920), (2315280, 2311440), (4534800, 4547088), (5517840, 5518864), (5517840, 5648912), (7746064, 7484432), (2311440, 2176080), (6435856, 6435920), (2315280, 2176080), (4534800, 4416016), (3429904, 3282000), (5517840, 5648912), (5517840, 5665296), (2311696, 2176080), (6566416, 6574608), (7484432, 7484496), (5517840, 5530384), (4600336, 4534800), (4600336, 4420112), (3433744, 3282000), (6566416, 6631952), (6566416, 6648336), (5517840, 5531408), (6566416, 6763024), (6566416, 6574608), (6566416, 6783504), (5517840, 5514000), (2503696, 2311440), (2311440, 2310480), (5517840, 5530128), (5517840, 5518864), (2311440, 2311696), (7484432, 7484496), (5517840, 5456400), (4534800, 4400656), (4534800, 4268880), (5517840, 5530128), (5517840, 5518864), (4534800, 4600336), (7746064, 7484432), (2176080, 2298960), (6435856, 6435920), (2176080, 2298960), (6435856, 6435920), (2311696, 2188368), (2319376, 2319440), (7484432, 7484496), (6636304, 6370384), (3429904, 3282000), (7484432, 7484496), (5517840, 5648912), (5517840, 5648912), (5517840, 5648912), (2311760, 2180688), (2311760, 2180688), (5517840, 5534224), (4548368, 4290128), (6763024, 6763536), (6636048, 6767120), (8533008, 8533072), (5517840, 5514000), (4534800, 4411920), (7484432, 7484496), (6312978, 6313010), (5517840, 5387280), (5517840, 5534224), (2315280, 2311440), (3294480, 3282000), (2577424, 2311440), (5517840, 5519120), (3294992, 3282000), (5517840, 5387280), (8533008, 8533072), (6504976, 6497296), (5517840, 5387280), (7484432, 7484496), (5518849, 5268257), (5517840, 5387280), (5517840, 5534224), (2315280, 2311440), (5517840, 5456400), (4534800, 4551184), (5517840, 5519120), (7614992, 7553552), (5517840, 5714448), (8860176, 8533008), (2176080, 2298960), (6566416, 6574608), (7484432, 7484496), (2176080, 2298960), (6566416, 6574608), (7484432, 7484496), (2311440, 2310480), (4534800, 4268880), (7484432, 7484496), (2311952, 2192464), (2323472, 2323536), (6566416, 6574608), (8533008, 8533072), (2311440, 2176080), (3294480, 3282000), (7484432, 7484496), (6631952, 6632464), (5517840, 5456400), (4534800, 4420112), (2311520, 2180448), (2311520, 2180448), (5517840, 5534224), (3430160, 3282000), (5517840, 5714448), (7614992, 7684624), (5517840, 5734928), (2176080, 2298960), (3282000, 3282784), (5517840, 5387280), (8533008, 8533072), (6763024, 6763536), (6763024, 6763536), (4534800, 4411920), (6763024, 6763536), (2312032, 2180960), (2312032, 2180960), (7614992, 7623184), (5517840, 5538320), (2311440, 2310480), (7680528, 7681040), (3282000, 3430240), (8533008, 8533072), (6312978, 6313010), (7877136, 7877648), (6784016, 6784080), (5517840, 5387280), (9581584, 9581648)],
      .collision 5517840 5518864,
      .collision 5517840 5514000,
      .collision 6504976 6435920,
      .collision 2311696 2176080,
      .collision 5517840 5530128,
      .collision 6566416 6763024,
      .collision 3429904 3282512,
      .collision 3429904 3282000,
      .collision 5517840 5519120,
      .collision 5517840 5645072,
      .collision 6636048 6435920,
      .collision 4547088 4420112,
      .collision 6566416 6636304,
      .collision 6566416 6636048,
      .collision 2323536 2311760,
      .collision 2176080 2192976,
      .collision 5517840 5665296,
      .collision 6767873 6636321,
      .collision 7877136 7877712,
      .collision 5517840 5513568,
      .collision 4534800 4411920,
      .collision 4420112 4399456,
      .collision 3282000 3416416,
      .collision 4534800 4268880,
      .collision 2323472 2323536,
      .collision 4400400 4399440,
      .collision 4399440 4399456,
      .collision 5517840 5714448,
      .collision 4400912 4399456,
      .collision 2311952 2192464,
      .collision 4534800 4413200,
      .collision 7877136 7877712,
      .collision 6435856 6435920,
      .collision 6436112 6435920,
      .collision 5517840 5519120,
      .collision 5517840 5514000,
      .collision 5517840 5456400,
      .collision 7614992 7553552,
      .collision 4400400 4530960,
      .collision 5517840 5517920,
      .collision 5517840 5714448,
      .collision 7484496 7418960,
      .collision 5517840 5534224,
      .collision 4534800 4551184,
      .collision 7877136 7484496,
      .collision 1193040 1193056,
      .collision 2315280 2311440,
      .collision 5517840 5519120,
      .collision 5517840 5514000,
      .collision 5517840 5456400,
      .collision 7553552 7484496,
      .collision 2311440 2176080,
      .collision 6566416 6574608,
      .collision 5517840 5714448,
      .collision 2311952 2176080,
      .collision 5517840 5534224,
      .collision 7614992 7680528,
      .collision 7614992 7877136,
      .collision 2311440 2311520,
      .collision 2311440 2310480,
      .collision 5517840 5519120,
      .collision 6628112 6636304,
      .collision 1193040 1197408,
      .collision 4420112 4420176,
      .collision 2176080 2298960,
      .collision 1193040 1197408,
      .collision 2323536 2311520,
      .collision 7684880 7418960,
      .collision 4551184 4400976,
      .collision 2312016 2311520,
      .collision 7877136 7877712,
      .collision 7733539 7406915,
      .collision 3282000 3282784,
      .collision 4534800 4399440,
      .collision 5517840 5519376,
      .collision 1193040 1255264,
      .collision 5517840 5515104,
      .collision 4534800 4411920,
      .collision 4424208 4400992,
      .collision 2176080 2298960,
      .collision 1193040 1197920,
      .collision 5517840 5457760,
      .collision 2327632 2312032,
      .collision 2311440 2176080,
      .collision 3428880 3430240,
      .collision 6770706 6313010,
      .collision 5517840 5779984,
      .collision 2176080 2197344,
      .collision 1193040 1214304,
      .collision 5517840 5539680,
      .collision 4534800 4556640,
      .collision 8991248 8991824]
  | _ => []

private def firstTarget (k : ℕ) : ℕ := if k = 5 then 3 else 2

private def checkLeaves (k n : ℕ) (E : List Edge) (a b : ℕ) (leaves : List (ℕ × ℕ)) : Bool :=
  decide (a < n ∧ b < n ∧ a ≠ b) &&
  (choices (k-1) n [a,b]).zipIdx.all (fun (q, i) =>
    let (x,y) := leaves.getD i (0,0)
    collisionOK k (labelCount n q) (E ++ pathEdges k (full a b q)) x y)

private def checkTop (k : ℕ) : Bool :=
  let b := firstTarget k
  (choices (k-1) (k+1) [0,b]).zipIdx.all (fun (q,i) =>
    let E := cycleEdges k ++ pathEdges k (full 0 b q)
    let N := labelCount (k+1) q
    match (rows k).getD i (.collision 0 0) with
    | .collision x y => collisionOK k N E x y
    | .extend a b leaves => checkLeaves k N E a b leaves)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem checkedSmall (k : ℕ) (hk3 : 3 ≤ k) (hk5 : k ≤ 5) : checkTop k = true := by
  interval_cases k <;> rfl

private theorem contradictLeaves {n t : ℕ} {adj : Fin n → Fin n → Bool} [Inhabited (Fin n)]
    (h : IsUniquePkGraph (t+1) n adj) (L : List (Fin n)) (hL : L.Nodup)
    (E : List Edge) (he : EdgeOK adj L E) (a b : ℕ) (leaves : List (ℕ × ℕ))
    (hc : checkLeaves (t+1) L.length E a b leaves = true) : False := by
  simp only [checkLeaves, Bool.and_eq_true, decide_eq_true_eq, Nat.add_sub_cancel] at hc
  obtain ⟨⟨ha,hb,hne⟩, hcheck⟩ := hc
  have huv : atIndex L a ≠ atIndex L b := fun hp => hne ((hL.getD_inj ha hb).mp hp)
  obtain ⟨p, ⟨h0,h1,hi,hstep⟩, _⟩ := uniquePath h huv
  obtain ⟨M, q, hq, hpre, hM, hsize, hn⟩ := completeEnough t a b adj L ha hb hL p h0 h1 hi hstep
  obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.mp hq
  have hm : (q,i) ∈ (choices t L.length [a,b]).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr hi'
  have hRow := List.all_eq_true.mp hcheck _ hm
  generalize leaves.getD i (0,0) = v at hRow
  rcases v with ⟨x,y⟩
  apply collisionImpossible h M _ hM _ x y (hsize.symm ▸ hRow)
  intro e he'
  rcases List.mem_append.mp he' with hm | hm
  · exact edgePrefix hpre he e hm
  · exact hn e hm

theorem k345_kotzig_pk_ok : KotzigUniquePathDag.Specs.PathLengthsThreeToFiveKotzigEliminatorSpec := by
  intro k n adj hk3 hk5 hn h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let : Inhabited (Fin n) := ⟨⟨0, by omega⟩⟩
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := fun he => by have e := congrArg Fin.val he; simp [u,v] at e
  obtain ⟨p, ⟨_,_,_,hp⟩, _⟩ := uniquePath h huv
  let s : Fin (t+1) := ⟨0, by omega⟩
  have hs : p s.castSucc ≠ p s.succ := by
    intro e
    have he := hp s
    rw [e, h.1] at he
    contradiction
  obtain ⟨c, ⟨h0,h1,hc,hcstep⟩, _⟩ := uniquePath h hs
  have hcClose : adj (c 0) (c (Fin.last (t+1))) = true := by simpa only [h0,h1] using hp s
  let L := List.ofFn c
  have hL : L.Nodup := List.nodup_ofFn_ofInjective hc
  have lenL : L.length = t+1+1 := by simp [L]
  have hcGraph : EdgeOK adj L (cycleEdges (t+1)) := by
    intro e he
    simp only [cycleEdges,List.mem_append,List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      have ih := List.mem_range.mp hi
      let j : Fin (t+1) := ⟨i,ih⟩
      refine ⟨by rw [lenL]; omega, by rw [lenL]; omega, ?_⟩
      change adj (atIndex L j.castSucc.val) (atIndex L j.succ.val) = true
      rw [atOfFn c j.castSucc, atOfFn c j.succ]
      exact hcstep j
    · refine ⟨by rw [lenL]; omega, by rw [lenL]; omega, ?_⟩
      change adj (atIndex L (0 : Fin (t+1+1)).val) (atIndex L (Fin.last (t+1)).val) = true
      rw [atOfFn c 0, atOfFn c (Fin.last (t+1))]
      exact hcClose
  let b := firstTarget (t+1)
  have hb : b < L.length := by unfold b firstTarget; rw [lenL]; split <;> omega
  have ha : 0 < L.length := by rw [lenL]; omega
  have hne : 0 ≠ b := by unfold b firstTarget; split <;> decide
  have hbNe : atIndex L 0 ≠ atIndex L b := fun he => hne ((hL.getD_inj ha hb).mp he)
  obtain ⟨q, ⟨hq0,hq1,hqInj,hqStep⟩, _⟩ := uniquePath h hbNe
  obtain ⟨M, mid, hmid, hpref, hM, hsz, heNew⟩ :=
    completeEnough t 0 b adj L ha hb hL q hq0 hq1 hqInj hqStep
  let E := cycleEdges (t+1) ++ pathEdges (t+1) (full 0 b mid)
  have hEdges : EdgeOK adj M E := by
    intro e he
    rcases List.mem_append.mp he with hm | hm
    · exact edgePrefix hpref hcGraph e hm
    · exact heNew e hm
  have htop := checkedSmall (t+1) hk3 hk5
  simp only [checkTop, Nat.add_sub_cancel] at htop
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmid
  have hm : (mid,i) ∈ (choices t (t+1+1) [0,b]).zipIdx := by
    rw [← lenL]
    exact List.mem_zipIdx_iff_getElem?.mpr hi
  have hcert := List.all_eq_true.mp htop _ hm
  have hsz' : M.length = labelCount (t+1+1) mid := by rw [← lenL]; exact hsz
  generalize heRow : (rows (t+1)).getD i (.collision 0 0) = row at hcert
  cases row with
  | collision x y => exact collisionImpossible h M E hM hEdges x y (hsz'.symm ▸ hcert)
  | extend a b leaves => exact contradictLeaves h M hM E hEdges a b leaves (hsz'.symm ▸ hcert)

end KotzigUniquePathDag.PathLengthsThreeToFiveKotzigEliminator
