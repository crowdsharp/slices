import GilbertPollakSteinerDag.Specs
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace GilbertPollakSteinerDag.ThreeTerminalsFermatTorricelliEliminator

open scoped InnerProductSpace
open Filter Set

abbrev E := EuclideanSpace ℝ (Fin 2)

private theorem norm_line_deriv (a v : E) (ha : a ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖a + t • v‖) (⟪a, v⟫_ℝ / ‖a‖) 0 := by
  have he (t : ℝ) : ‖a + t • v‖ ^ 2 =
      ‖a‖ ^ 2 + (2 * ⟪a, v⟫_ℝ) * t + t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hd : HasDerivAt (fun t : ℝ => ‖a‖ ^ 2 + (2 * ⟪a, v⟫_ℝ) * t + t ^ 2 * ‖v‖ ^ 2)
      (2 * ⟪a, v⟫_ℝ) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (‖a‖ ^ 2)).add
      (hasDerivAt_const_mul (x := (0 : ℝ)) (2 * ⟪a, v⟫_ℝ))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖v‖ ^ 2)) using 1 <;> first | rfl | simp
  have hd' : HasDerivAt (fun t : ℝ => ‖a + t • v‖ ^ 2) (2 * ⟪a, v⟫_ℝ) 0 := by simpa only [he] using hd
  have hs' := hd'.sqrt (by simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
  have heq : 2 * ⟪a, v⟫_ℝ / (2 * ‖a‖) = ⟪a, v⟫_ℝ / ‖a‖ := by ring
  simpa [Real.sqrt_sq (norm_nonneg _), heq] using hs'

private noncomputable def objective (X : Fin 3 → E) (z : E) : ℝ :=
  ∑ i, ‖z - X i‖

private theorem exists_minimizer (X : Fin 3 → E) : ∃ z, ∀ y, objective X z ≤ objective X y := by
  let a := X 0
  let B := objective X a
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hMem : a ∈ Metric.closedBall a B := by simpa using hB
  have hCon : Continuous (objective X) := by unfold objective; fun_prop
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall a B).exists_isMinOn ⟨a, hMem⟩ hCon.continuousOn
  refine ⟨z, fun y => ?_⟩
  by_cases hy : y ∈ Metric.closedBall a B
  · exact hz hy
  · have hd : B ≤ ‖y - a‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      exact le_of_lt (lt_of_not_ge hy)
    exact (hz hMem).trans (hd.trans (Finset.single_le_sum
      (f := fun i => ‖y - X i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (0 : Fin 3))))

private theorem equilibrium (X : Fin 3 → E) (z : E) (hz : ∀ y, objective X z ≤ objective X y)
    (hX : ∀ i, z ≠ X i) :
    ∑ i : Fin 3, (‖z - X i‖ : ℝ)⁻¹ • (z - X i) = 0 := by
  let w : E := ∑ i : Fin 3, (‖z - X i‖ : ℝ)⁻¹ • (z - X i)
  have hd (i : Fin 3) : HasDerivAt
      (fun t : ℝ => ‖(z + t • w) - X i‖) (⟪z - X i, w⟫_ℝ / ‖z - X i‖) 0 := by
    have h := norm_line_deriv (z - X i) w (sub_ne_zero.mpr (hX i))
    simpa only [sub_add_eq_add_sub] using h
  have hdSum : HasDerivAt (fun t : ℝ => objective X (z + t • w))
      (∑ i : Fin 3, ⟪z - X i, w⟫_ℝ / ‖z - X i‖) 0 := by
    exact HasDerivAt.fun_sum (fun i _ => hd i)
  have hmin : IsLocalMin (fun t : ℝ => objective X (z + t • w)) 0 :=
    Filter.Eventually.of_forall (fun t => by simpa using hz (z + t • w))
  have hZero := hmin.hasDerivAt_eq_zero hdSum
  have hInner : ⟪w, w⟫_ℝ = 0 := by
    calc
      _ = ∑ i : Fin 3, ⟪z - X i, w⟫_ℝ / ‖z - X i‖ := by
        conv_lhs => rw [show w = ∑ i : Fin 3, (‖z - X i‖ : ℝ)⁻¹ • (z - X i) from rfl, sum_inner]
        simp only [real_inner_smul_left, div_eq_mul_inv, mul_comm]
        rfl
      _ = _ := hZero
  rw [real_inner_self_eq_norm_sq] at hInner
  exact norm_eq_zero.mp (by nlinarith only [hInner])

private theorem ordered_pair (a b angleSide : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hn : 0 ≤ angleSide) (hsq : angleSide ^ 2 = a ^ 2 + a * b + b ^ 2) :
    angleSide ≤ b + (Real.sqrt 3 - 1) * a := by
  have ht := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsn := Real.sqrt_nonneg 3
  have hc : 0 ≤ 2 * Real.sqrt 3 - 3 := by nlinarith
  have hp : 0 ≤ b + (Real.sqrt 3 - 1) * a := by
    nlinarith only [ha, hab, mul_nonneg (show 0 ≤ Real.sqrt 3 - 1 by linarith) ha]
  apply (sq_le_sq₀ hn hp).mp
  have hmul := mul_nonneg (mul_nonneg hc ha) (sub_nonneg.mpr hab)
  nlinarith only [hmul, hsq, congrArg (fun r : ℝ => r * a ^ 2) ht]

private theorem balanced_pair_bound {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hinner : ⟪u, v⟫_ℝ = -1 / 2) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖a • u - b • v‖ ≤ b + (Real.sqrt 3 - 1) * a := by
  apply ordered_pair a b _ ha hab (norm_nonneg _)
  rw [norm_sub_sq_real, norm_smul, norm_smul, hu, hv, real_inner_smul_left, real_inner_smul_right,
    hinner, Real.norm_of_nonneg ha, Real.norm_of_nonneg (ha.trans hab)]
  ring

private theorem balance_same_angles {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (hs : u + v + w = 0) : ⟪u, v⟫_ℝ = -1 / 2 := by
  have h : u + v = -w := eq_neg_of_add_eq_zero_left hs
  have he := norm_add_sq_real u v
  rw [h, norm_neg, hu, hv, hw] at he
  linarith

theorem balanced_three_spokes {u v w : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) (hs : u + v + w = 0) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hac : a ≤ c) :
    (Real.sqrt 3 / 2) * (‖a • u - b • v‖ + ‖a • u - c • w‖) ≤ a + b + c := by
  have h1 := balanced_pair_bound hu hv (balance_same_angles hu hv hw hs) ha hab
  have h2 := balanced_pair_bound hu hw (balance_same_angles hu hw hv (by simpa [add_right_comm] using hs)) ha hac
  have hS := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h₁ := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.sqrt 3 / 2)
  have h₂ := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Real.sqrt 3 / 2)
  have hR : 0 ≤ 1 - Real.sqrt 3 / 2 := by nlinarith [Real.sqrt_nonneg 3]
  have h₃ := mul_nonneg hR (show 0 ≤ b + c - 2 * a by linarith)
  nlinarith only [h₁, h₂, h₃, congrArg (fun x : ℝ => x * a) hS]





private theorem sum_three {M : Type*} [AddCommMonoid M] (f : Fin 3 → M)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ a, f a = f i + f j + f k := by
  classical
  have hs : ({i, j, k} : Finset (Fin 3)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [Finset.card_insert_of_notMem, hij, hik, hjk, Finset.card_singleton]
  conv_lhs => rw [← hs]
  simp [Finset.sum_insert, hij, hik, hjk, add_assoc]

theorem three_terminal_spoke_reduction (X : Fin 3 → E) (p : E) :
    ∃ i : Fin 3, ∀ j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (Real.sqrt 3 / 2) * (dist (X i) (X j) + dist (X i) (X k)) ≤
        ∑ a, dist p (X a) := by
  obtain ⟨z, hz⟩ := exists_minimizer X
  have hp : objective X z ≤ ∑ a, dist p (X a) := by simpa [objective, dist_eq_norm] using hz p
  by_cases hroot : ∃ i, z = X i
  · obtain ⟨i, hi⟩ := hroot
    refine ⟨i, fun j k hij hik hjk => ?_⟩
    apply le_trans _ hp
    have hle : Real.sqrt 3 / 2 ≤ 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    rw [objective, sum_three _ hij hik hjk, hi, sub_self, norm_zero, zero_add, dist_eq_norm, dist_eq_norm]
    exact mul_le_of_le_one_left (by positivity) hle
  have hne (i : Fin 3) : z ≠ X i := fun hi => hroot ⟨i, hi⟩
  let r (i : Fin 3) := ‖z - X i‖
  let u (i : Fin 3) : E := (r i)⁻¹ • (z - X i)
  have hr (i : Fin 3) : 0 < r i := norm_pos_iff.mpr (sub_ne_zero.mpr (hne i))
  have hU (i : Fin 3) : ‖u i‖ = 1 := by
    change ‖(r i)⁻¹ • (z - X i)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr i).le)]
    exact inv_mul_cancel₀ (hr i).ne'
  have hru (i : Fin 3) : r i • u i = z - X i := by
    change r i • ((r i)⁻¹ • (z - X i)) = _
    rw [smul_smul, mul_inv_cancel₀ (hr i).ne', one_smul]
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  refine ⟨i, fun j k hij hik hjk => ?_⟩
  apply le_trans _ hp
  have hBal := equilibrium X z hz hne
  change (∑ i, u i) = 0 at hBal
  rw [sum_three u hij hik hjk] at hBal
  have hd (j : Fin 3) : ‖r i • u i - r j • u j‖ = dist (X i) (X j) := by
    rw [hru, hru, dist_eq_norm]
    rw [show z - X i - (z - X j) = X j - X i by abel, norm_sub_rev]
  have h := balanced_three_spokes (hU i) (hU j) (hU k) hBal (hr i).le
    (hi j (Finset.mem_univ j)) (hi k (Finset.mem_univ k))
  rw [hd, hd] at h
  exact h.trans_eq (sum_three r hij hik hjk).symm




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



open SimpleGraph

private theorem firstHit {V : Type} {G : SimpleGraph V} {a b : V} (q : G.Walk a b)
    {x y : V} (p : G.Walk x y) (hb : b ∈ p.support) :
    ∃ z, ∃ _hz : z ∈ p.support, ∃ r : G.Walk a z,
      List.Sublist r.edges q.edges ∧ ∀ e ∈ r.edges, e ∉ p.edges := by
  classical
  induction q with
  | nil =>
    exact ⟨_, hb, .nil, List.nil_sublist _, by simp⟩
  | @cons a b c he q ih =>
    by_cases ha : a ∈ p.support
    · exact ⟨a, ha, .nil, List.nil_sublist _, by simp⟩
    · obtain ⟨z, hz, r, hsub, hd⟩ := ih hb
      refine ⟨z, hz, .cons he r, hsub.cons_cons _, ?_⟩
      intro e hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact fun hp => ha (p.fst_mem_support_of_mem_edges hp)
      · exact hd e hm

private theorem route_cost {V : Type} {G : SimpleGraph V} {a b : V} (pt : V → E)
    (q : G.Walk a b) :
    dist (pt a) (pt b) ≤
      (q.edges.map (Sym2.lift ⟨fun a b => dist (pt a) (pt b), fun _ _ => dist_comm _ _⟩)).sum := by
  induction q with
  | nil => simp
  | cons _ q ih =>
    simp only [Walk.edges_cons, List.map_cons, Sym2.lift_mk, List.sum_cons]
    exact (dist_triangle _ _ _).trans (add_le_add_right ih _)

private theorem three_spoke_graph {V : Type} {G : SimpleGraph V} [DecidableEq V]
    (pt : V → E) (B : Finset (Sym2 V)) (hB : G.edgeSet ⊆ (B : Set (Sym2 V)))
    {a b c : V} (hab : G.Reachable a b) (hca : G.Reachable c a) :
    ∃ z, dist (pt z) (pt a) + dist (pt z) (pt b) + dist (pt z) (pt c) ≤
      ∑ e ∈ B, Sym2.lift ⟨fun a b => dist (pt a) (pt b), fun _ _ => dist_comm _ _⟩ e := by
  classical
  let w : Sym2 V → ℝ := Sym2.lift ⟨fun a b => dist (pt a) (pt b), fun _ _ => dist_comm _ _⟩
  obtain ⟨p₀⟩ := hab
  obtain ⟨q₀⟩ := hca
  let p := p₀.bypass
  let q := q₀.bypass
  obtain ⟨z, hz, r, hSub, hDis⟩ := firstHit q p p.start_mem_support
  let u := p.takeUntil z hz
  let v := p.dropUntil z hz
  have hSplit : u.edges ++ v.edges = p.edges := by
    rw [← Walk.edges_append, Walk.take_spec]
  have hEdges : (p.edges ++ r.edges).Nodup :=
    List.Nodup.append p₀.bypass_isPath.isTrail.edges_nodup
      (hSub.nodup q₀.bypass_isPath.isTrail.edges_nodup) (fun _ h₁ h₂ => hDis _ h₂ h₁)
  let T := (p.edges ++ r.edges).toFinset
  have hT : T ⊆ B := by
    intro e he
    rcases List.mem_append.mp (List.mem_toFinset.mp he) with he | he
    · exact hB (p.edges_subset_edgeSet he)
    · exact hB (r.edges_subset_edgeSet he)
  have hWeight : (∑ e ∈ T, w e) = ((p.edges ++ r.edges).map w).sum := by
    change (∑ e ∈ (p.edges ++ r.edges).toFinset, w e) = _
    rw [← List.toFinset_eq hEdges]
    rfl
  have hNonneg (e : Sym2 V) : 0 ≤ w e := by
    induction e using Sym2.ind with
    | h a b => exact (dist_nonneg : 0 ≤ dist (pt a) (pt b))
  have hSum := Finset.sum_le_sum_of_subset_of_nonneg hT (fun e _ _ => hNonneg e)
  rw [hWeight, List.map_append, List.sum_append, ← hSplit, List.map_append, List.sum_append] at hSum
  have h₁ : dist (pt z) (pt a) ≤ (u.edges.map w).sum := by
    rw [dist_comm]; exact route_cost pt u
  have h₂ : dist (pt z) (pt b) ≤ (v.edges.map w).sum := route_cost pt v
  have h₃ : dist (pt z) (pt c) ≤ (r.edges.map w).sum := by
    rw [dist_comm]; exact route_cost pt r
  exact ⟨z, by linarith only [hSum, h₁, h₂, h₃]⟩

private theorem norm_two_coordinates (x y : Fin 2 → ℝ) :
    dist (WithLp.toLp 2 x : E) (WithLp.toLp 2 y) = Specs.euclidDist2 x y := by
  rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  unfold Specs.euclidDist2
  change Real.sqrt (dist (x 0) (y 0) ^ 2 + dist (x 1) (y 1) ^ 2) = _
  simp [Real.dist_eq, sq_abs]

theorem n3_fermat_torricelli_gp_ok : Specs.ThreeTerminalsFermatTorricelliEliminatorSpec := by
  classical
  intro k X pt S hpts hconn
  let a (i : Fin 3) : Fin (3 + k) := ⟨i, by omega⟩
  let Y (i : Fin 3) : E := WithLp.toLp 2 (X i)
  let P (j : Fin (3 + k)) : E := WithLp.toLp 2 (pt j)
  let G : SimpleGraph (Fin (3 + k)) :=
    { Adj := edgeRel S
      symm := ⟨fun _ _ h => edgeFlip h⟩
      loopless := ⟨fun u h => by
        obtain ⟨e, _, hh⟩ := h
        have hp : e.val.1 = e.val.2 := hh.elim
          (fun h => h.1.trans h.2.symm) (fun h => h.1.trans h.2.symm)
        exact e.property.ne hp⟩ }
  have hReach (i j : Fin 3) : G.Reachable (a i) (a j) :=
    (G.reachable_iff_reflTransGen _ _).2 (hconn i j _ _ rfl rfl)
  let emb : Edge (Fin (3 + k)) ↪ Sym2 (Fin (3 + k)) :=
    ⟨fun e => s(e.val.1, e.val.2), fun e f h => by
      rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Subtype.ext (Prod.ext h₁ h₂)
      · exact (not_lt_of_ge ((h₁ ▸ h₂ ▸ e.property).le) f.property).elim⟩
  have hB : G.edgeSet ⊆ (↑(S.map emb) : Set _) := by
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      change edgeRel S u v at he
      obtain ⟨e, hm, hc⟩ := he
      refine Finset.mem_map.mpr ⟨e, hm, ?_⟩
      exact Sym2.eq_iff.mpr hc
  obtain ⟨z, hz⟩ := three_spoke_graph P (S.map emb) hB (hReach 0 1) (hReach 2 0)
  have hp (i : Fin 3) : P (a i) = Y i := by exact congrArg (WithLp.toLp 2) (hpts i _ rfl)
  rw [Finset.sum_map] at hz
  have hSum : (∑ e ∈ S, Sym2.lift ⟨fun u v => dist (P u) (P v), fun _ _ => dist_comm _ _⟩ (emb e)) =
      ∑ e ∈ S, dist (P e.val.1) (P e.val.2) := Finset.sum_congr rfl (fun _ _ => rfl)
  rw [hSum, hp, hp, hp] at hz
  obtain ⟨i, hi⟩ := three_terminal_spoke_reduction Y (P z)
  obtain ⟨j, hij, l, hil, hjl⟩ : ∃ j, i ≠ j ∧ ∃ l : Fin 3, i ≠ l ∧ j ≠ l := by
    fin_cases i
    · exact ⟨1, by decide, 2, by decide, by decide⟩
    · exact ⟨0, by decide, 2, by decide, by decide⟩
    · exact ⟨0, by decide, 1, by decide, by decide⟩
  let d (a b : Fin 3) := dist (Y a) (Y b)
  obtain ⟨T, hT, hcost⟩ := route_edges d (fun _ _ => dist_nonneg) (fun _ _ => dist_comm _ _) [i,l] j
  have hConn (v : Fin 3) : Relation.ReflTransGen (edgeRel T) j v := by
    by_cases hv : j = v
    · subst v; exact .refl
    · apply hT
      have hv' : v ∈ ({i,j,l} : Finset (Fin 3)) := by
        have h : ({i,j,l} : Finset (Fin 3)) = Finset.univ := by
          apply Finset.eq_univ_of_card
          simp [Finset.card_insert_of_notMem, hij, hil, hjl]
        rw [h]
        exact Finset.mem_univ _
      simpa [hv, Ne.symm hv] using hv'
  refine ⟨T, fun u v => (reachFlip (hConn u)).trans (hConn v), ?_⟩
  have hgeom := hi j l hij hil hjl
  rw [sum_three (fun a => dist (P z) (Y a)) (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)] at hgeom
  have hcost' : ∑ e ∈ T, d e.val.1 e.val.2 ≤ d i j + d i l := by
    simpa [cost, d, dist_comm (Y j) (Y i)] using hcost
  have hf : 0 ≤ Real.sqrt 3 / 2 := by positivity
  have hm := mul_le_mul_of_nonneg_left hcost' hf
  unfold d at hm
  have hh := hm.trans (hgeom.trans hz)
  simpa only [Y, P, norm_two_coordinates] using hh

end GilbertPollakSteinerDag.ThreeTerminalsFermatTorricelliEliminator
