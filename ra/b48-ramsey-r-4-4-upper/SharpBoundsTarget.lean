import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ra/b48-ramsey-r-4-4-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for `R(4, 4) ≤ C`:
    there exists `N ≤ C` such that every symmetric 2-coloring of `K_N` contains
    either a red `K_4` or a blue `K_4`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ N : ℕ, (N : ℝ) ≤ C ∧
    ∀ c : Fin N → Fin N → Bool,
      (∀ i j : Fin N, c i j = c j i) →
      (∃ S : Finset (Fin N), S.card = 4 ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y = true) ∨
      (∃ T : Finset (Fin N), T.card = 4 ∧
        ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x y = false)

private theorem existsEvenDegree {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → Bool) (hsym : ∀ u v, c u v = c v u) (hV : Odd (Fintype.card V)) :
    ∃ u : V, Even (Finset.univ.filter (fun v => v ≠ u ∧ c u v = true)).card := by
  let G : SimpleGraph V := {
    Adj := fun u v => u ≠ v ∧ c u v = true
    symm := ⟨fun u v h => ⟨h.1.symm, (hsym v u).trans h.2⟩⟩
    loopless := ⟨fun u h => h.1 rfl⟩
  }
  letI : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ c u v = true))
  have hdeg (u : V) : G.degree u = (Finset.univ.filter (fun v => v ≠ u ∧ c u v = true)).card := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    apply congrArg Finset.card
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (u ≠ v ∧ c u v = true) ↔ (v ≠ u ∧ c u v = true)
    exact and_congr ne_comm Iff.rfl
  by_contra! h
  have hodd (v : V) : Odd (G.degree v) := by
    rw [hdeg]
    exact h v
  have he := G.even_card_odd_degree_vertices
  rw [Finset.filter_true_of_mem (fun v _ => hodd v), Finset.card_univ] at he
  exact (Nat.not_even_iff_odd.mpr hV) he

private def Mono {V : Type} (c : V → V → Bool) (color : Bool) (k : ℕ)
    (S : Finset V) : Prop :=
  ∃ T : Finset V, T ⊆ S ∧ T.card = k ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x y = color

private def RamseyBound (n a b : ℕ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (c : V → V → Bool), (∀ u v, c u v = c v u) →
    ∀ S : Finset V, n ≤ S.card → Mono c true a S ∨ Mono c false b S

private def around {V : Type} [DecidableEq V] (c : V → V → Bool) (color : Bool)
    (S : Finset V) (v : V) : Finset V :=
  (S.erase v).filter (fun u => c v u = color)

private theorem restrictMono {V : Type} {c : V → V → Bool} {b : Bool} {k : ℕ}
    {S T : Finset V} (h : Mono c b k S) (hst : S ⊆ T) : Mono c b k T := by
  obtain ⟨U, hU, hcard, hcol⟩ := h
  exact ⟨U, hU.trans hst, hcard, hcol⟩

private theorem around_subset {V : Type} [DecidableEq V] (c : V → V → Bool)
    (b : Bool) (S : Finset V) (v : V) : around c b S v ⊆ S :=
  fun _ h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2

private theorem around_partition {V : Type} [DecidableEq V] (c : V → V → Bool)
    (S : Finset V) {v : V} (hv : v ∈ S) :
    (around c true S v).card + (around c false S v).card = S.card - 1 := by
  have he : ((S.erase v).filter (fun u => ¬ c v u = true)) = around c false S v := by
    ext u
    simp only [around, Finset.mem_filter]
    cases c v u <;> simp
  have hpart := Finset.card_filter_add_card_filter_not (s := S.erase v)
    (fun u => c v u = true)
  rw [he, Finset.card_erase_of_mem hv] at hpart
  exact hpart

private theorem addCenter {V : Type} [DecidableEq V] {c : V → V → Bool}
    (hs : ∀ u v, c u v = c v u) {b : Bool} {k : ℕ} {S : Finset V}
    {v : V} (hv : v ∈ S) (h : Mono c b k (around c b S v)) : Mono c b (k + 1) S := by
  obtain ⟨T, hT, hcard, hcol⟩ := h
  have hvT : v ∉ T := by
    intro hv'
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hT hv')).1).1 rfl
  refine ⟨insert v T, ?_, by rw [Finset.card_insert_of_notMem hvT, hcard], ?_⟩
  · exact Finset.insert_subset hv (hT.trans (around_subset c b S v))
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · rcases Finset.mem_insert.mp hy with rfl | hyT
      · exact False.elim (hxy rfl)
      · exact (Finset.mem_filter.mp (hT hyT)).2
    · rcases Finset.mem_insert.mp hy with rfl | hyT
      · exact (hs _ _).trans (Finset.mem_filter.mp (hT hxT)).2
      · exact hcol x hxT y hyT hxy

private theorem upperRec {na nb a b : ℕ} (hpos : 0 < na + nb)
    (hr : RamseyBound na a (b + 1)) (hb : RamseyBound nb (a + 1) b) :
    RamseyBound (na + nb) (a + 1) (b + 1) := by
  intro V _ c hs S hS
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (hpos.trans_le hS)
  have hpart := around_partition c S hv
  by_cases hred : na ≤ (around c true S v).card
  · rcases hr V c hs _ hred with h | h
    · exact Or.inl (addCenter hs hv h)
    · exact Or.inr (restrictMono h (around_subset c true _ _))
  · have hblue : nb ≤ (around c false S v).card := by omega
    rcases hb V c hs _ hblue with h | h
    · exact Or.inl (restrictMono h (around_subset c false _ _))
    · exact Or.inr (addCenter hs hv h)

private theorem upperTwo (m : ℕ) : RamseyBound m 2 m := by
  intro V _ c hs S hS
  by_cases h : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ c x y = true
  · obtain ⟨x, hx, y, hy, hxy, hc⟩ := h
    refine Or.inl ⟨{x,y}, ?_, Finset.card_pair hxy, ?_⟩
    · exact Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact False.elim (hab rfl) | exact hc | exact (hs _ _).trans hc
  · obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hS
    refine Or.inr ⟨T, hTS, hT, fun x hx y hy hxy => ?_⟩
    cases hcol : c x y with
    | false => rfl
    | true => exact False.elim (h ⟨x, hTS hx, y, hTS hy, hxy, hcol⟩)

private theorem swapUpper {n a b : ℕ} (h : RamseyBound n a b) : RamseyBound n b a := by
  intro V _ c hs S hS
  have hs' (u v) : (!(c u v)) = ! (c v u) := congrArg Bool.not (hs u v)
  rcases h V (fun x y => !(c x y)) hs' S hS with h | h
  · obtain ⟨T, hT, hk, hc⟩ := h
    exact Or.inr ⟨T, hT, hk, fun x hx y hy hxy => by
      have he := hc x hx y hy hxy
      cases hval : c x y <;> simp [hval] at he ⊢⟩
  · obtain ⟨T, hT, hk, hc⟩ := h
    exact Or.inl ⟨T, hT, hk, fun x hx y hy hxy => by
      have he := hc x hx y hy hxy
      cases hval : c x y <;> simp [hval] at he ⊢⟩

private theorem ramsey33 : RamseyBound 6 3 3 :=
  upperRec (by decide) (upperTwo 3) (swapUpper (upperTwo 3))

private theorem ramseyNine {V : Type} [DecidableEq V] [Fintype V]
    (c : V → V → Bool) (hs : ∀ u v, c u v = c v u) (hV : Fintype.card V = 9) :
    Mono c true 3 Finset.univ ∨ Mono c false 4 Finset.univ := by
  obtain ⟨v, hv⟩ := existsEvenDegree c hs (by rw [hV]; decide)
  have hd : Even (around c true Finset.univ v).card := by
    convert hv using 2
    ext u
    simp [around]
  have hpart := around_partition c Finset.univ (Finset.mem_univ v)
  rw [Finset.card_univ, hV] at hpart
  by_cases hlarge : 4 ≤ (around c true Finset.univ v).card
  · rcases upperTwo 4 V c hs _ hlarge with h | h
    · exact Or.inl (addCenter hs (Finset.mem_univ v) h)
    · exact Or.inr (restrictMono h (around_subset c true _ _))
  · have hblue : 6 ≤ (around c false Finset.univ v).card := by
      obtain ⟨k, hk⟩ := hd
      omega
    rcases ramsey33 V c hs _ hblue with h | h
    · exact Or.inl (restrictMono h (around_subset c false _ _))
    · exact Or.inr (addCenter hs (Finset.mem_univ v) h)

private theorem liftMono {V W : Type} [DecidableEq V] (e : W ↪ V) (c : V → V → Bool)
    {b : Bool} {k : ℕ} {S : Finset V} {U : Finset W}
    (h : Mono (fun x y => c (e x) (e y)) b k U) (he : ∀ u ∈ U, e u ∈ S) :
    Mono c b k S := by
  obtain ⟨T, ht, hk, hc⟩ := h
  refine ⟨T.map e, ?_, by rw [Finset.card_map, hk], ?_⟩
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    exact he x (ht hx)
  · intro v hv w hw hvw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hw
    exact hc x hx y hy (fun heq => hvw (congrArg e heq))

private theorem ramsey34 : RamseyBound 9 3 4 := by
  intro V _ c hs S hS
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hS
  let e : (↥T) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hcolor (u v : ↥T) : c (e u) (e v) = c (e v) (e u) := hs _ _
  have hmem (u : ↥T) (_ : u ∈ (Finset.univ : Finset (↥T))) : e u ∈ S := hTS u.property
  have hcard : Fintype.card (↥T) = 9 := (Fintype.card_coe T).trans hT
  exact (ramseyNine _ hcolor hcard).imp (fun h => liftMono e c h hmem) (fun h => liftMono e c h hmem)

private theorem ramsey44 : RamseyBound 18 4 4 :=
  upperRec (by decide) ramsey34 (swapUpper ramsey34)

theorem target_bound : target_pred (18) := by
  refine ⟨18, le_rfl, ?_⟩
  intro c hs
  have hcard : 18 ≤ (Finset.univ : Finset (Fin 18)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
  rcases ramsey44 (Fin 18) c hs Finset.univ hcard with ⟨T, _, hk, hc⟩ | ⟨T, _, hk, hc⟩
  · exact Or.inl ⟨T, hk, hc⟩
  · exact Or.inr ⟨T, hk, hc⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
