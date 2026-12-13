import ErdosHajnalInducedDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open scoped Classical
namespace ErdosHajnalInducedDag.P4FreeCographHalfPowerEliminator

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


theorem p4_cograph_half_eh_ok : ErdosHajnalInducedDag.Specs.P4FreeCographHalfPowerEliminatorSpec := by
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

end ErdosHajnalInducedDag.P4FreeCographHalfPowerEliminator
