import ErdosHajnalInducedDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open scoped Classical
namespace ErdosHajnalInducedDag.UpToThreeVerticesCographErdosHajnalEliminator

open ErdosHajnalInducedDag.Specs

private def Cross {V : Type*} (adj : V → V → Bool) (A B : Finset V) (b : Bool) : Prop :=
  ∀ u ∈ A, ∀ v ∈ B, adj u v = b

private def Splits {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (S : Finset V) (b : Bool) : Prop :=
  ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧ Cross adj A B b

private def P4Free {V : Type*} (adj : V → V → Bool) : Prop :=
  ¬ ∃ f : Fin 4 → V, Function.Injective f ∧
    adj (f 0) (f 1) = true ∧ adj (f 1) (f 2) = true ∧ adj (f 2) (f 3) = true ∧
    adj (f 0) (f 2) = false ∧ adj (f 0) (f 3) = false ∧ adj (f 1) (f 3) = false

private theorem edge_of_no_induced_path {V : Type*} {adj : V → V → Bool} (hP : P4Free adj)
    {x u w v : V} (hxu : x ≠ u) (hxw : x ≠ w) (hxv : x ≠ v)
    (huw : u ≠ w) (huv : u ≠ v) (hwv : w ≠ v)
    (he₀ : adj x u = true) (he₁ : adj u w = true) (he₂ : adj w v = true)
    (hn₀ : adj x w = false) (hn₁ : adj x v = false) : adj u v = true := by
  by_contra he
  have hn₂ : adj u v = false := by cases h : adj u v <;> simp_all
  let f : Fin 4 → V := ![x, u, w, v]
  apply hP
  refine ⟨f, ?_, he₀, he₁, he₂, hn₀, hn₁, hn₂⟩
  intro i j hh
  fin_cases i <;> fin_cases j <;> simp_all [f]

private theorem splits_of_p4_free {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (hloop : ∀ x, adj x x = false) (hsym : ∀ x y, adj x y = adj y x)
    (hP : P4Free adj) (S : Finset V) (hS : 2 ≤ S.card) :
    ∃ b : Bool, Splits adj S b := by
  classical
  by_cases hedge : ∃ x ∈ S, ∃ y ∈ S, adj x y = true
  · obtain ⟨x, hx, y, hy, hxy⟩ := hedge
    have hne : x ≠ y := fun h => by subst y; simp [hloop] at hxy
    let U := S.powerset.filter (fun T => Splits adj T true)
    have hU : U.Nonempty := by
      refine ⟨{x, y}, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_powerset.mpr (by intro z hz; simp at hz; rcases hz with rfl | rfl; exacts [hx, hy])
      · exact ⟨{x}, {y}, by simp, by simp, by simp [hne], by ext z; simp,
          by intro u hu v hv; simp_all⟩
    obtain ⟨T, hT, hmax⟩ := U.exists_max_image Finset.card hU
    obtain ⟨hTsub, hTjoin⟩ := Finset.mem_filter.mp hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hTsub
    by_cases hEq : T = S
    · exact ⟨true, hEq ▸ hTjoin⟩
    have hC : (S \ T).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hEq (Finset.Subset.antisymm hTS h))
    by_cases hedge' : ∃ z ∈ S \ T, ∃ u ∈ T, adj z u = true
    · obtain ⟨z, hzC, u, huT, hzu⟩ := hedge'
      obtain ⟨hzS, hzT⟩ := Finset.mem_sdiff.mp hzC
      obtain ⟨A, B, hA, hB, hdAB, hAB, hcross⟩ := hTjoin
      have aT : A ⊆ T := hAB ▸ Finset.subset_union_left
      have bT : B ⊆ T := hAB ▸ Finset.subset_union_right
      have zA : z ∉ A := fun h => hzT (aT h)
      have zB : z ∉ B := fun h => hzT (bT h)
      have extend (X Y : Finset V) (hX : X.Nonempty) (hY : Y.Nonempty)
          (hXYd : Disjoint X Y) (hXY : X ∪ Y = T) (hcross' : Cross adj X Y true)
          (hzX : z ∉ X) (hzXX : ∀ v ∈ X, adj z v = true) :
          Splits adj (insert z T) true := by
        refine ⟨X, insert z Y, hX, ⟨z, Finset.mem_insert_self _ _⟩, ?_, ?_, ?_⟩
        · exact Finset.disjoint_left.mpr fun v hv hv' =>
            (Finset.mem_insert.mp hv').elim (fun h => hzX (h ▸ hv))
              (fun h => Finset.disjoint_left.mp hXYd hv h)
        · rw [Finset.union_insert, hXY]
        · intro v hv w hw
          rcases Finset.mem_insert.mp hw with hw | hw
          · simpa only [hw] using (hsym v z).trans (hzXX v hv)
          · exact hcross' v hv w hw
      have extendBoth (hzA : ¬ ∀ a ∈ A, adj z a = true) (hzB : ¬ ∀ b ∈ B, adj z b = true) :
          Splits adj (insert z T) true := by
        push Not at hzA hzB
        obtain ⟨a, haA, hza'⟩ := hzA
        obtain ⟨b, hbB, hzb'⟩ := hzB
        have hza : adj z a = false := by
          cases he : adj z a
          · rfl
          · exact (hza' he).elim
        have hzb : adj z b = false := by
          cases he : adj z b
          · rfl
          · exact (hzb' he).elim
        let X := T.filter (fun t => adj z t = true)
        let Y := T.filter (fun t => adj z t = false)
        have hxz : ∀ t ∈ T, z ≠ t := fun t ht he => hzT (he.symm ▸ ht)
        have hdiff : ∀ v ∈ X, ∀ w ∈ Y, v ≠ w := by
          intro v hv w hw he
          have hv' := (Finset.mem_filter.mp hv).2
          have hw' := (Finset.mem_filter.mp hw).2
          simp [he, hw'] at hv'
        have hDis : Disjoint X (insert z Y) := by
          apply Finset.disjoint_left.mpr
          intro v hv hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hzT (Finset.mem_filter.mp hv).1
          · exact hdiff v hv v hw rfl
        have hun : X ∪ insert z Y = insert z T := by
          rw [Finset.union_insert]
          congr 1
          ext w
          cases h : adj z w <;> simp [X, Y, h]
        refine ⟨X, insert z Y, ⟨u, Finset.mem_filter.mpr ⟨huT, hzu⟩⟩,
          ⟨z, Finset.mem_insert_self _ _⟩, hDis, hun, ?_⟩
        intro v hv w hw
        have ⟨hvT, hzv⟩ := Finset.mem_filter.mp hv
        rcases Finset.mem_insert.mp hw with hw | hw
        · simpa only [hw] using (hsym v z).trans hzv
        have ⟨hwT, hzw⟩ := Finset.mem_filter.mp hw
        have hvAB := Finset.mem_union.mp (hAB.symm ▸ hvT)
        have hwAB := Finset.mem_union.mp (hAB.symm ▸ hwT)
        have hneAB {v w : V} (hv : v ∈ A) (hw : w ∈ B) : v ≠ w :=
          fun h => Finset.disjoint_left.mp hdAB hv (h.symm ▸ hw)
        rcases hvAB with hvA | hvB <;> rcases hwAB with hwA | hwB
        · exact edge_of_no_induced_path hP (hxz v hvT) (hxz b (bT hbB)) (hxz w hwT)
            (hneAB hvA hbB) (hdiff v hv w hw) (hneAB hwA hbB).symm
            hzv (hcross v hvA b hbB) ((hsym b w).trans (hcross w hwA b hbB)) hzb hzw
        · exact hcross v hvA w hwB
        · exact (hsym v w).trans (hcross w hwA v hvB)
        · exact edge_of_no_induced_path hP (hxz v hvT) (hxz a (aT haA)) (hxz w hwT)
            (hneAB haA hvB).symm (hdiff v hv w hw) (hneAB haA hwB)
            hzv ((hsym v a).trans (hcross a haA v hvB)) (hcross a haA w hwB) hza hzw
      have hj : Splits adj (insert z T) true := by
        by_cases hAz : ∀ a ∈ A, adj z a = true
        · exact extend A B hA hB hdAB hAB hcross zA hAz
        by_cases hBz : ∀ b ∈ B, adj z b = true
        · exact extend B A hB hA hdAB.symm (by simpa only [Finset.union_comm B A] using hAB)
            (fun x hx y hy => (hsym x y).trans (hcross y hy x hx)) zB hBz
        · exact extendBoth hAz hBz
      have hmem : insert z T ∈ U := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hzS hTS), hj⟩
      have h := hmax (insert z T) hmem
      rw [Finset.card_insert_of_notMem hzT] at h
      omega
    · refine ⟨false, T, S \ T, ?_, hC, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTS, ?_⟩
      · obtain ⟨A, B, ⟨a, ha⟩, _, _, he, _⟩ := hTjoin
        exact ⟨a, he ▸ Finset.mem_union_left _ ha⟩
      · intro a ha b hb
        have he : adj b a ≠ true := fun h => hedge' ⟨b, hb, a, ha, h⟩
        cases h : adj b a
        · exact (hsym a b).trans h
        · exact (he h).elim
  · obtain ⟨x, hx⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    let T := S.erase x
    have hT : T.Nonempty := Finset.card_pos.mp (by
      dsimp [T]; rw [Finset.card_erase_of_mem hx]; omega)
    refine ⟨false, {x}, T, by simp, hT, by simp [T], by simp [T, Finset.insert_erase hx], ?_⟩
    intro u hu v hv
    have huS : u ∈ S := (Finset.mem_singleton.mp hu).symm ▸ hx
    have hvS := (Finset.mem_erase.mp hv).2
    have he : adj u v ≠ true := fun h => hedge ⟨u, huS, v, hvS, h⟩
    cases h : adj u v <;> simp_all


private def Color {V : Type*} (adj : V → V → Bool) (b : Bool) (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → adj x y = b

private theorem combineBounds {V : Type*} [DecidableEq V] {adj : V → V → Bool}
    (hsym : ∀ x y, adj x y = adj y x) {b : Bool} {A B C D I J : Finset V}
    (hAB : Disjoint A B) (hcross : Cross adj A B b)
    (hCA : C ⊆ A) (hDB : D ⊆ B) (hIA : I ⊆ A) (hJB : J ⊆ B)
    (hC : Color adj b C) (hD : Color adj b D) (hI : Color adj (!b) I) (hJ : Color adj (!b) J)
    (hAc : A.card ≤ C.card * I.card) (hBc : B.card ≤ D.card * J.card) :
    ∃ U W : Finset V, U ⊆ A ∪ B ∧ W ⊆ A ∪ B ∧ Color adj b U ∧ Color adj (!b) W ∧
      (A ∪ B).card ≤ U.card * W.card := by
  have hcd : Disjoint C D := Finset.disjoint_left.mpr
    (fun _ hx hy => Finset.disjoint_left.mp hAB (hCA hx) (hDB hy))
  have hU : Color adj b (C ∪ D) := by
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hC x hx y hy hxy
    · exact hcross x (hCA hx) y (hDB hy)
    · exact (hsym x y).trans (hcross y (hCA hy) x (hDB hx))
    · exact hD x hx y hy hxy
  obtain ⟨W, hWsub, hW, hIW, hJW⟩ : ∃ W : Finset V,
      W ⊆ A ∪ B ∧ Color adj (!b) W ∧ I.card ≤ W.card ∧ J.card ≤ W.card := by
    rcases le_total I.card J.card with hle | hle
    · exact ⟨J, hJB.trans Finset.subset_union_right, hJ, hle, le_rfl⟩
    · exact ⟨I, hIA.trans Finset.subset_union_left, hI, le_rfl, hle⟩
  refine ⟨C ∪ D, W, Finset.union_subset_union hCA hDB, hWsub, hU, hW, ?_⟩
  rw [Finset.card_union_of_disjoint hAB, Finset.card_union_of_disjoint hcd, Nat.add_mul]
  exact Nat.add_le_add (hAc.trans (Nat.mul_le_mul_left _ hIW)) (hBc.trans (Nat.mul_le_mul_left _ hJW))

private theorem homogeneous_product {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (hloop : ∀ x, adj x x = false) (hsym : ∀ x y, adj x y = adj y x)
    (hP : P4Free adj) (S : Finset V) : ∃ C I : Finset V,
      C ⊆ S ∧ I ⊆ S ∧ Color adj true C ∧ Color adj false I ∧ S.card ≤ C.card * I.card := by
  generalize h : S.card = n
  induction n using Nat.strongRecOn generalizing S with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨b, A, B, hA, hB, hAB, hS, hcross⟩ := splits_of_p4_free adj hloop hsym hP S (by omega)
      have hsum : A.card + B.card = n := by rw [← Finset.card_union_of_disjoint hAB, hS, h]
      obtain ⟨C, I, hCsub, hIsub, hC, hI, hAc⟩ := ih A.card (by
        have := Finset.card_pos.mpr hB; omega) A rfl
      obtain ⟨D, J, hDsub, hJsub, hD, hJ, hBc⟩ := ih B.card (by
        have := Finset.card_pos.mpr hA; omega) B rfl
      cases b
      · obtain ⟨U, W, hUsub, hWsub, hU, hW, hb⟩ :=
          combineBounds hsym hAB hcross hIsub hJsub hCsub hDsub hI hJ hC hD
            (by simpa only [Nat.mul_comm] using hAc) (by simpa only [Nat.mul_comm] using hBc)
        exact ⟨W, U, hS ▸ hWsub, hS ▸ hUsub, hW, hU, by simpa only [hS, h, Nat.mul_comm] using hb⟩
      · obtain ⟨U, W, hUsub, hWsub, hU, hW, hb⟩ :=
          combineBounds hsym hAB hcross hCsub hDsub hIsub hJsub hC hD hI hJ hAc hBc
        exact ⟨U, W, hS ▸ hUsub, hS ▸ hWsub, hU, hW, by simpa only [hS, h] using hb⟩
    · have hc (b : Bool) : Color adj b S := by
        intro x hx y hy hne
        have hsub : ({x,y} : Finset V) ⊆ S := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          exact ha.elim (fun he => he.symm ▸ hx) (fun he => he.symm ▸ hy)
        have hcard := Finset.card_le_card hsub
        simp [Finset.card_insert_of_notMem, hne] at hcard
        omega
      exact ⟨S, S, le_rfl, le_rfl, hc true, hc false,
        (show n ≤ S.card by omega).trans (Nat.le_mul_self _)⟩


private theorem half_power : ErdosHajnalInducedDag.Specs.P4FreeCographHalfPowerEliminatorSpec := by
  intro n adj hn hloop hsym hP
  obtain ⟨C, I, _, _, hc, hi, hsize⟩ :=
    homogeneous_product adj hloop hsym hP Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hsize
  rw [← Real.sqrt_eq_rpow]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hspos := Real.sqrt_pos.2 hnpos
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
  have hnr : (n : ℝ) ≤ (C.card : ℝ) * I.card := by exact_mod_cast hsize
  rcases le_total C.card I.card with hle | hle
  · refine ⟨I, ?_, Or.inr ?_⟩
    · have hcr : (C.card : ℝ) ≤ I.card := by exact_mod_cast hle
      by_contra! h
      nlinarith only [hs, hnr, mul_nonneg (show (0 : ℝ) ≤ I.card by positivity) (sub_nonneg.mpr hcr),
        mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt (n : ℝ) + I.card by positivity)]
    · intro x hx y hy
      by_cases he : x = y
      · exact he.symm ▸ hloop x
      · exact hi x hx y hy he
  · refine ⟨C, ?_, Or.inl hc⟩
    have hcr : (I.card : ℝ) ≤ C.card := by exact_mod_cast hle
    by_contra! h
    nlinarith only [hs, hnr, mul_nonneg (show (0 : ℝ) ≤ C.card by positivity) (sub_nonneg.mpr hcr),
      mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt (n : ℝ) + C.card by positivity)]


private def TriangleFree {n : ℕ} (adj : Fin n → Fin n → Bool) : Prop :=
  ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
    adj x y = true → adj x z = true → adj y z = false

private theorem triangleFree_bound (n : ℕ) (adj : Fin n → Fin n → Bool)
    (hn : 1 ≤ n) (hloop : ∀ x, adj x x = false) (hsym : ∀ x y, adj x y = adj y x)
    (htri : TriangleFree adj) :
    ∃ S : Finset (Fin n), (n : ℝ) ^ (1 / 3 : ℝ) ≤ S.card ∧ HasHomogeneousSet n adj S := by
  classical
  let F := (Finset.univ : Finset (Fin n)).powerset.filter (fun S => Color adj false S)
  have hF : F.Nonempty := ⟨∅, by simp [F, Color]⟩
  obtain ⟨I, hI, hmax⟩ := F.exists_max_image Finset.card hF
  have hIind := (Finset.mem_filter.mp hI).2
  let neighbors (v : Fin n) := Finset.univ.filter (fun w => adj v w = true)
  have hnbr (v : Fin n) : (neighbors v).card ≤ I.card := by
    apply hmax
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have hvx : v ≠ x := by
      intro he
      subst x
      exact Bool.false_ne_true ((hloop v).symm.trans hx')
    have hvy : v ≠ y := by
      intro he
      subst y
      exact Bool.false_ne_true ((hloop v).symm.trans hy')
    exact htri v x y hvx hvy hxy hx' hy'
  have hcover : (Finset.univ : Finset (Fin n)) ⊆ I.biUnion (fun v => insert v (neighbors v)) := by
    intro x _
    by_contra h
    have hx : x ∉ I := fun hx => h (Finset.mem_biUnion.mpr
      ⟨x, hx, Finset.mem_insert_self _ _⟩)
    have hs (v : Fin n) (hv : v ∈ I) : adj v x = false := by
      cases he : adj v x
      · rfl
      · exact (h (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)⟩)).elim
    have hmem : insert x I ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      intro u hu v hv hne
      rcases Finset.mem_insert.mp hu with hu | hu
      · subst u
        rcases Finset.mem_insert.mp hv with hv | hv
        · exact (hne hv.symm).elim
        · exact (hsym x v).trans (hs v hv)
      · rcases Finset.mem_insert.mp hv with hv | hv
        · simpa only [hv] using hs u hu
        · exact hIind u hu v hv hne
    have hc := hmax (insert x I) hmem
    rw [Finset.card_insert_of_notMem hx] at hc
    omega
  by_cases hi2 : 2 ≤ I.card
  · have hsize : n ≤ I.card * (I.card + 1) := calc
      n = (Finset.univ : Finset (Fin n)).card := by simp
      _ ≤ (I.biUnion fun v => insert v (neighbors v)).card := Finset.card_le_card hcover
      _ ≤ ∑ v ∈ I, (insert v (neighbors v)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ I, (I.card + 1) := Finset.sum_le_sum fun v _ =>
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hnbr v) 1)
      _ = _ := by simp
    have hstep : I.card + 1 ≤ I.card ^ 2 := by
      have hp := Nat.mul_le_mul_left I.card hi2
      rw [pow_two]
      omega
    have hc : n ≤ I.card ^ 3 := by
      simpa only [pow_succ, Nat.mul_comm] using hsize.trans (Nat.mul_le_mul_left I.card hstep)
    refine ⟨I, ?_, Or.inr ?_⟩
    · have hcR : (n : ℝ) ≤ (I.card : ℝ) ^ 3 := by exact_mod_cast hc
      calc
        _ ≤ ((I.card : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hcR (by norm_num)
        _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
    · intro x hx y hy
      by_cases h : x = y
      · simpa only [h] using hloop y
      · exact hIind x hx y hy h
  · refine ⟨Finset.univ, ?_, Or.inl ?_⟩
    · have hr : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simpa only [Finset.card_univ, Fintype.card_fin, Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hr (show (1 / 3 : ℝ) ≤ 1 by norm_num))
    · intro x _ y _ hxy
      cases he : adj x y
      · have hm : ({x, y} : Finset (Fin n)) ∈ F := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
          intro u hu v hv hne
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · exact (hne (hu.trans hv.symm)).elim
          · simpa only [hu, hv] using he
          · simpa only [hu, hv] using (hsym y x).trans he
          · exact (hne (hu.trans hv.symm)).elim
        have hc := hmax _ hm
        simp [Finset.card_insert_of_notMem, hxy] at hc
        omega
      · rfl

private def pathFour (i j : Fin 4) : Bool := decide (i.val + 1 = j.val ∨ j.val + 1 = i.val)

private theorem induced_path_values {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hloop : ∀ x, adj x x = false)
    (hsym : ∀ x y, adj x y = adj y x) (f : Fin 4 → Fin n)
    (h01 : adj (f 0) (f 1) = true) (h12 : adj (f 1) (f 2) = true)
    (h23 : adj (f 2) (f 3) = true) (h02 : adj (f 0) (f 2) = false)
    (h03 : adj (f 0) (f 3) = false) (h13 : adj (f 1) (f 3) = false) :
    ∀ i j, adj (f i) (f j) = pathFour i j := by
  have h10 := (hsym (f 1) (f 0)).trans h01
  have h21 := (hsym (f 2) (f 1)).trans h12
  have h32 := (hsym (f 3) (f 2)).trans h23
  have h20 := (hsym (f 2) (f 0)).trans h02
  have h30 := (hsym (f 3) (f 0)).trans h03
  have h31 := (hsym (f 3) (f 1)).trans h13
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [pathFour, hloop, h01, h12, h23, h02, h03, h13, h10, h21, h32, h20, h30, h31]

private theorem triangleFree_of_no_triple {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ x y, adj x y = adj y x)
    (hno : ¬ ∃ f : Fin 3 → Fin n, Function.Injective f ∧
      ∀ i j : Fin 3, i ≠ j → adj (f i) (f j) = true) : TriangleFree adj := by
  intro x y z hxy hxz hyz hab hac
  cases hbc : adj y z
  · rfl
  · exfalso
    apply hno
    let f : Fin 3 → Fin n := ![x,y,z]
    have hba := (hsym y x).trans hab
    have hca := (hsym z x).trans hac
    have hcb := (hsym z y).trans hbc
    refine ⟨f, ?_, ?_⟩
    · intro i j he
      fin_cases i <;> fin_cases j <;> simp_all [f]
    · intro i j hne
      fin_cases i <;> fin_cases j <;> simp_all [f]

private def complBool {n : ℕ} (adj : Fin n → Fin n → Bool) (x y : Fin n) : Bool :=
  if x = y then false else !adj x y

private theorem homogeneous_of_compl {n : ℕ} {adj : Fin n → Fin n → Bool}
    (hloop : ∀ x, adj x x = false) {S : Finset (Fin n)}
    (h : HasHomogeneousSet n (complBool adj) S) : HasHomogeneousSet n adj S := by
  rcases h with h | h
  · refine Or.inr (fun u hu v hv => ?_)
    by_cases hEq : u = v
    · simpa only [hEq] using hloop v
    · simpa [complBool, hEq] using h u hu v hv hEq
  · exact Or.inl fun u hu v hv hne => by simpa [complBool, hne] using h u hu v hv

private theorem bounded_by_triangle_case (n : ℕ) (adj : Fin n → Fin n → Bool)
    (hn : 1 ≤ n) (hloop : ∀ x, adj x x = false) (hsym : ∀ x y, adj x y = adj y x)
    (b : Bool)
    (hno : ¬ ∃ f : Fin 3 → Fin n, Function.Injective f ∧
      ∀ i j : Fin 3, i ≠ j → adj (f i) (f j) = b) :
    ∃ S : Finset (Fin n), (n : ℝ) ^ (1 / 3 : ℝ) ≤ S.card ∧ HasHomogeneousSet n adj S := by
  cases b
  · have hrloop (x : Fin n) : complBool adj x x = false := by simp [complBool]
    have hrsym (x y : Fin n) : complBool adj x y = complBool adj y x := by
      by_cases h : x = y
      · subst y
        rfl
      · have h' : y ≠ x := fun he => h he.symm
        simp only [complBool, ite_eq_right h, ite_eq_right h', hsym x y]
    have hrno : ¬ ∃ f : Fin 3 → Fin n, Function.Injective f ∧
        ∀ i j : Fin 3, i ≠ j → complBool adj (f i) (f j) = true := by
      rintro ⟨f, hf, h⟩
      refine hno ⟨f, hf, fun i j hne => ?_⟩
      have he : f i ≠ f j := fun h => hne (hf h)
      simpa [complBool, he] using h i j hne
    obtain ⟨S, hS, hhom⟩ := triangleFree_bound n (complBool adj) hn hrloop hrsym
      (triangleFree_of_no_triple _ hrsym hrno)
    exact ⟨S, hS, homogeneous_of_compl hloop hhom⟩
  · exact triangleFree_bound n adj hn hloop hsym (triangleFree_of_no_triple adj hsym hno)

private theorem tiny_shapes (m : ℕ) (adj : Fin m → Fin m → Bool)
    (hm : 1 ≤ m) (hm3 : m ≤ 3) (hloop : ∀ i, adj i i = false)
    (hsym : ∀ i j, adj i j = adj j i) :
    (∃ f : Fin m → Fin 4, Function.Injective f ∧ ∀ i j, pathFour (f i) (f j) = adj i j) ∨
    (m = 3 ∧ ∃ b : Bool, ∀ i j, i ≠ j → adj i j = b) := by
  rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl
  · left
    refine ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _, ?_⟩
    intro i j
    have h : j = i := Subsingleton.elim _ _
    subst j
    simp [pathFour, hloop]
  · have h10 := hsym 1 0
    cases h01 : adj 0 1
    · left
      refine ⟨![0,2], ?_, ?_⟩
      · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
      · intro i j; fin_cases i <;> fin_cases j <;> simp [pathFour, hloop, h01, h10]
    · left
      refine ⟨![0,1], ?_, ?_⟩
      · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
      · intro i j; fin_cases i <;> fin_cases j <;> simp [pathFour, hloop, h01, h10]
  · have h10 := hsym 1 0
    have h20 := hsym 2 0
    have h21 := hsym 2 1
    cases h01 : adj 0 1 <;> cases h02 : adj 0 2 <;> cases h12 : adj 1 2
    · refine Or.inr ⟨rfl, false, fun i j h => ?_⟩
      fin_cases i <;> fin_cases j <;>
        simp [h01, h02, h12, h10.trans h01, h20.trans h02, h21.trans h12] at h ⊢
    · left
      refine ⟨![3,0,1], ?_, ?_⟩
      · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
      · intro i j; fin_cases i <;> fin_cases j <;> simp [pathFour, hloop, h01, h02, h12, h10, h20, h21]
    · left
      refine ⟨![0,3,1], ?_, ?_⟩
      · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
      · intro i j; fin_cases i <;> fin_cases j <;> simp [pathFour, hloop, h01, h02, h12, h10, h20, h21]
    · left
      refine ⟨![0,2,1], ?_, ?_⟩
      · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
      · intro i j; fin_cases i <;> fin_cases j <;> simp [pathFour, hloop, h01, h02, h12, h10, h20, h21]
    · left
      refine ⟨![0,1,3], ?_, ?_⟩
      · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
      · intro i j; fin_cases i <;> fin_cases j <;> simp [pathFour, hloop, h01, h02, h12, h10, h20, h21]
    · left
      refine ⟨![0,1,2], ?_, ?_⟩
      · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
      · intro i j; fin_cases i <;> fin_cases j <;> simp [pathFour, hloop, h01, h02, h12, h10, h20, h21]
    · left
      refine ⟨![1,0,2], ?_, ?_⟩
      · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
      · intro i j; fin_cases i <;> fin_cases j <;> simp [pathFour, hloop, h01, h02, h12, h10, h20, h21]
    · refine Or.inr ⟨rfl, true, fun i j h => ?_⟩
      fin_cases i <;> fin_cases j <;>
        simp [h01, h02, h12, h10.trans h01, h20.trans h02, h21.trans h12] at h ⊢


theorem m_le3_erdos_hajnal_ok : ErdosHajnalInducedDag.Specs.UpToThreeVerticesCographErdosHajnalEliminatorSpec := by
  intro m adjH hm hm3 hHloop hHsym
  refine ⟨1 / 3, by norm_num, ?_⟩
  intro n adjG hn hGloop hGsym hAvoid
  rcases tiny_shapes m adjH hm hm3 hHloop hHsym with ⟨f, hf, hmap⟩ | ⟨hmEq, b, hUniform⟩
  · have hP : P4Free adjG := by
      rintro ⟨g, hg, h01, h12, h23, h02, h03, h13⟩
      apply hAvoid
      exact ⟨g ∘ f, hg.comp hf, fun i j =>
        (induced_path_values adjG hGloop hGsym g h01 h12 h23 h02 h03 h13 (f i) (f j)).trans (hmap i j)⟩
    obtain ⟨S, hS, hhom⟩ := half_power n adjG hn hGloop hGsym hP
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨S, (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)).trans hS, hhom⟩
  · subst m
    apply bounded_by_triangle_case n adjG hn hGloop hGsym b
    rintro ⟨f, hf, h⟩
    exact hAvoid ⟨f, hf, fun i j => by
      by_cases he : i = j
      · subst j; rw [hGloop, hHloop]
      · exact (h i j he).trans (hUniform i j he).symm⟩

end ErdosHajnalInducedDag.UpToThreeVerticesCographErdosHajnalEliminator
