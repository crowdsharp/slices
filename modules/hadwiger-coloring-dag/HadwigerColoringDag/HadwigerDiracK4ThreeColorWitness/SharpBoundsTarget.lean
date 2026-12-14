import HadwigerColoringDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/- The marked multigraph induction follows the proof of Theorem 6.8 in the lecture notes 6 Graph Colouring. Reuses the checked CrowdSharp DiracK4Reduction and verifies the exact locked branch-set model. -/

namespace HadwigerColoringDag.MinorEdgeLift

def Step {n : ℕ} (A : Fin n → Fin n → Prop) (S : Finset (Fin n)) (u v : Fin n) : Prop :=
  u ∈ S ∧ v ∈ S ∧ A u v

def BranchMinor {n : ℕ} (A : Fin n → Fin n → Prop) (T : Finset (Fin n)) : Prop :=
  ∃ B : Fin 4 → Finset (Fin n),
    (∀ i, (B i).Nonempty) ∧ (∀ i, B i ⊆ T) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i u, u ∈ B i → ∀ v, v ∈ B i → Relation.ReflTransGen (Step A (B i)) u v) ∧
    (∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, A u v)

theorem BranchMinor.mono {n : ℕ} {A C : Fin n → Fin n → Prop} {T U : Finset (Fin n)}
    (h : BranchMinor A T) (hT : T ⊆ U) (hA : ∀ u v, A u v → C u v) : BranchMinor C U := by
  obtain ⟨B, hn, ht, hd, hc, he⟩ := h
  refine ⟨B, hn, fun i => (ht i).trans hT, hd, ?_, ?_⟩
  · intro i u hu v hv
    have H := hc i u hu v hv
    clear hv
    induction H with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail ⟨hs.1, hs.2.1, hA _ _ hs.2.2⟩
  · intro i j hij
    obtain ⟨u, hu, v, hv, ha⟩ := he i j hij
    exact ⟨u,hu,v,hv,hA _ _ ha⟩

theorem path_length {n : ℕ} {A : Fin n → Fin n → Prop} {T : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ T) (h : Relation.ReflTransGen (Step A T) u v) :
    ∃ (L : ℕ) (w : ℕ → Fin n), w 0 = u ∧ w L = v ∧
      (∀ s ≤ L, w s ∈ T) ∧ (∀ s < L, A (w s) (w (s+1))) := by
  induction h with
  | refl => exact ⟨0, fun _ => u, rfl, rfl, fun _ _ => hu, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | @tail x y _ hxy ih =>
    obtain ⟨L,w,hzero,hend,hm,hw⟩ := ih
    let z (i : ℕ) := if i ≤ L then w i else y
    refine ⟨L+1, z, by simpa [z] using hzero, by simp [z], ?_, ?_⟩
    · intro s _
      by_cases hs : s ≤ L
      · simpa [z, hs] using hm s hs
      · simpa [z, hs] using hxy.2.1
    · intro s hs
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hlt | rfl
      · simpa only [z, ite_eq_left hlt.le, ite_eq_left (Nat.succ_le_of_lt hlt)] using hw s hlt
      · simpa [z, hend, Nat.not_succ_le_self] using hxy.2.2

theorem to_locked {n : ℕ} {adj : Fin n → Fin n → Bool} {T : Finset (Fin n)}
    (h : BranchMinor (fun u v => adj u v = true) T) : Specs.HasKtMinor 4 n adj := by
  obtain ⟨B, hn, _, hd, hc, he⟩ := h
  exact ⟨B, hn, hd, fun i u hu v hv => path_length hu (hc i u hu v hv), he⟩

def AddEdge {n : ℕ} (A : Fin n → Fin n → Prop) (a b x y : Fin n) : Prop :=
  A x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)

theorem lift_replaced_edge {n : ℕ} {A : Fin n → Fin n → Prop} {T : Finset (Fin n)}
    {a b q : Fin n} (hq : q ∉ T) (hs : ∀ ⦃x y⦄, A x y → A y x) (ha : A a q) (hb : A q b)
    (h : BranchMinor (AddEdge A a b) T) : BranchMinor A (insert q T) := by
  classical
  obtain ⟨B, hn, ht, hd, hc, he⟩ := h
  let D (i : Fin 4) := if a ∈ B i then insert q (B i) else B i
  have sub (i : Fin 4) : B i ⊆ D i := by
    intro x hx
    by_cases H : a ∈ B i <;> simp [D, H, hx]
  have mq (i : Fin 4) : q ∈ D i ↔ a ∈ B i := by
    have H : q ∉ B i := fun h => hq (ht i h)
    by_cases h : a ∈ B i <;> simp [D, h, H]
  have mem (i : Fin 4) (x : Fin n) : x ∈ D i → x ∈ B i ∨ x = q := by
    intro hx
    by_cases H : a ∈ B i
    · simpa [D, H, or_comm] using hx
    · exact Or.inl (by simpa [D, H] using hx)
  have edgeWalk (i : Fin 4) {x y : Fin n} (h : Step (AddEdge A a b) (B i) x y) :
      Relation.ReflTransGen (Step A (D i)) x y := by
    obtain ⟨hx,hy,harc⟩ := h
    rcases harc with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Relation.ReflTransGen.single ⟨sub i hx, sub i hy, e⟩
    · have hqi := (mq i).mpr hx
      exact (Relation.ReflTransGen.single ⟨sub i hx, hqi, ha⟩).tail ⟨hqi,sub i hy,hb⟩
    · have hqi := (mq i).mpr hy
      exact (Relation.ReflTransGen.single ⟨sub i hx, hqi, hs hb⟩).tail ⟨hqi,sub i hy,hs ha⟩
  have core (i : Fin 4) (x y : Fin n) (hx : x ∈ B i) (hy : y ∈ B i) :
      Relation.ReflTransGen (Step A (D i)) x y := by
    have H := hc i x hx y hy
    clear hy
    induction H with
    | refl => exact .refl
    | tail _ h ih => exact ih.trans (edgeWalk i h)
  have anchor (i : Fin 4) (x : Fin n) (hx : x ∈ D i) :
      ∃ y ∈ B i, Relation.ReflTransGen (Step A (D i)) x y ∧
        Relation.ReflTransGen (Step A (D i)) y x := by
    rcases mem i x hx with h | rfl
    · exact ⟨x,h,.refl,.refl⟩
    · have h : a ∈ B i := (mq i).mp hx
      exact ⟨a,h,.single ⟨hx,sub i h,hs ha⟩,.single ⟨sub i h,hx,ha⟩⟩
  refine ⟨D, fun i => (hn i).mono (sub i), ?_, ?_, ?_, ?_⟩
  · intro i x hx
    rcases mem i x hx with H | rfl
    · exact Finset.mem_insert_of_mem (ht i H)
    · exact Finset.mem_insert_self _ _
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hy
    by_cases hxq : x = q
    · subst x
      exact Finset.disjoint_left.mp (hd i j hij) ((mq i).mp hx) ((mq j).mp hy)
    · exact Finset.disjoint_left.mp (hd i j hij)
        ((mem i x hx).resolve_right hxq) ((mem j x hy).resolve_right hxq)
  · intro i x hx y hy
    obtain ⟨x',hx',hxx',-⟩ := anchor i x hx
    obtain ⟨y',hy',-,hyy'⟩ := anchor i y hy
    exact hxx'.trans ((core i x' y' hx' hy').trans hyy')
  · intro i j hij
    obtain ⟨x,hx,y,hy,H⟩ := he i j hij
    rcases H with H | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨x,sub i hx,y,sub j hy,H⟩
    · exact ⟨q,(mq i).mpr hx,_,sub j hy,hb⟩
    · exact ⟨_,sub i hx,q,(mq j).mpr hy,hs hb⟩

theorem clique_four {n : ℕ} {A : Fin n → Fin n → Prop} {T : Finset (Fin n)}
    (f : Fin 4 → Fin n) (hf : Function.Injective f) (hT : ∀ i, f i ∈ T)
    (he : ∀ i j, i ≠ j → A (f i) (f j)) : BranchMinor A T := by
  let B (i : Fin 4) : Finset (Fin n) := {f i}
  refine ⟨B, fun i => ⟨f i, Finset.mem_singleton_self _⟩, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    have h : x = f i := Finset.mem_singleton.mp hx
    exact h ▸ hT i
  · intro i j hij
    exact Finset.disjoint_singleton.mpr (hf.ne hij)
  · intro i u hu v hv
    have h₁ : u = f i := Finset.mem_singleton.mp hu
    have h₂ : v = f i := Finset.mem_singleton.mp hv
    exact (h₁.trans h₂.symm) ▸ Relation.ReflTransGen.refl
  · intro i j hij
    exact ⟨f i, Finset.mem_singleton_self _, f j, Finset.mem_singleton_self _, he i j hij⟩

end HadwigerColoringDag.MinorEdgeLift



open scoped Classical
open Finset

namespace HadwigerColoringDag.MarkedReduction

open MinorEdgeLift

abbrev Weight (n : ℕ) := Fin n → Fin n → ℕ

def deg {n : ℕ} (T : Finset (Fin n)) (w : Weight n) (x : Fin n) : ℕ :=
  ∑ y ∈ T, w x y

def A {n : ℕ} (w : Weight n) (x y : Fin n) : Prop := 0 < w x y

structure Valid {n : ℕ} (T : Finset (Fin n)) (w : Weight n) (u : Fin n) : Prop where
  loop (x) : w x x = 0
  symm (x y) : w x y = w y x
  cap {x y} : x ∈ T → y ∈ T → w x y ≤ 2
  marked {x y} : x ∈ T → y ∈ T → 1 < w x y → x = u ∨ y = u
  unique {x y} : x ∈ T → y ∈ T → 1 < w u x → 1 < w u y → x = y

def PairIs {n : ℕ} (a b x y : Fin n) : Prop := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

private theorem pair_swap {n : ℕ} {a b x y : Fin n} : PairIs a b x y ↔ PairIs a b y x := by
  simp only [PairIs]
  tauto

private theorem pair_ne {n : ℕ} {a b x y : Fin n} (hab : a ≠ b) (hp : PairIs a b x y) : x ≠ y := by
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hab
  · exact hab.symm

private theorem deg_split {n : ℕ} {T : Finset (Fin n)} {u : Fin n} (hu : u ∈ T)
    (w : Weight n) (x : Fin n) :
    deg (T.erase u) w x + w x u = deg T w x :=
  Finset.sum_erase_add _ _ hu

private theorem erase_simple {n : ℕ} {T : Finset (Fin n)} {w : Weight n} {u x y : Fin n}
    (h : Valid T w u) (hx : x ∈ T.erase u) (hy : y ∈ T.erase u) : w x y ≤ 1 := by
  by_contra! H
  obtain ⟨hxu,hx'⟩ := Finset.mem_erase.mp hx
  obtain ⟨hyu,hy'⟩ := Finset.mem_erase.mp hy
  exact (h.marked hx' hy' H).elim hxu hyu

theorem erase_valid {n : ℕ} {T : Finset (Fin n)} {w : Weight n} {u v : Fin n}
    (h : Valid T w u) (hv : v ∈ T.erase u) : Valid (T.erase u) w v where
  loop := h.loop
  symm := h.symm
  cap hx hy := (erase_simple h hx hy).trans (by decide)
  marked hx hy hw := False.elim (Nat.not_lt_of_ge (erase_simple h hx hy) hw)
  unique hx _ hxw _ := False.elim (Nat.not_lt_of_ge (erase_simple h hv hx) hxw)

noncomputable def incEdge {n : ℕ} (w : Weight n) (a b : Fin n) : Weight n :=
  fun x y => w x y + if PairIs a b x y then 1 else 0

noncomputable def decEdge {n : ℕ} (w : Weight n) (a b : Fin n) : Weight n :=
  fun x y => w x y - if PairIs a b x y then 1 else 0

theorem add_valid {n : ℕ} {T : Finset (Fin n)} {w : Weight n} {u a b v : Fin n}
    (h : Valid T w u) (hab : a ≠ b) (hv : v ∈ T.erase u)
    (hm : w a b = 0 ∨ v = a ∨ v = b) :
    Valid (T.erase u) (incEdge w a b) v := by
  classical
  have hp (x y : Fin n) (hp : PairIs a b x y) : w x y = w a b := by
    rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact h.symm _ _
  have doubled (x y : Fin n) (hx : x ∈ T.erase u) (hy : y ∈ T.erase u)
      (H : 1 < incEdge w a b x y) : PairIs a b x y ∧ 0 < w a b := by
    by_cases He : PairIs a b x y
    · simpa [incEdge, He, hp _ _ He, Nat.succ_lt_succ_iff] using H
    · have hn := erase_simple h hx hy
      simp [incEdge, He] at H
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have H : ¬ PairIs a b x x := fun hh => pair_ne hab hh rfl
    simp [incEdge, H, h.loop]
  · intro x y
    dsimp [incEdge]
    rw [h.symm x y, pair_swap (x:=x) (y:=y)]
  · intro x y hx hy
    have H := erase_simple h hx hy
    unfold incEdge
    split <;> omega
  · intro x y hx hy H
    obtain ⟨H,Hw⟩ := doubled x y hx hy H
    rcases H with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hm with hh | hh | hh <;> omega
  · intro x y hx hy hxw hyw
    obtain ⟨hxv,_⟩ := doubled v x hv hx hxw
    obtain ⟨hyv,_⟩ := doubled v y hv hy hyw
    rcases hxv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hyv with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega

private theorem incident_sum {n : ℕ} (T : Finset (Fin n)) {a b : Fin n}
    (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T) (v : Fin n) :
    (∑ y ∈ T, if PairIs a b v y then 1 else 0) = if v = a ∨ v = b then 1 else 0 := by
  classical
  rcases eq_or_ne v a with rfl | hva
  · simp [PairIs, hab, hb, Finset.sum_ite_eq']
  · rcases eq_or_ne v b with rfl | hvb
    · simp [PairIs, hab.symm, ha, Finset.sum_ite_eq']
    · simp [PairIs, hva, hvb]

theorem add_degree {n : ℕ} {T : Finset (Fin n)} {w : Weight n} {a b : Fin n}
    (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T) (v : Fin n) :
    deg T (incEdge w a b) v = deg T w v + if v = a ∨ v = b then 1 else 0 := by
  classical
  simp only [deg, incEdge, Finset.sum_add_distrib, incident_sum T hab ha hb]

theorem remove_shift_valid {n : ℕ} {T : Finset (Fin n)} {w : Weight n} {u b : Fin n}
    (h : Valid T w u) (hu : u ∈ T) (hb : b ∈ T)
    (hchoose : ∀ y ∈ T, 1 < w u y → y = b) :
    Valid T (decEdge w u b) b := by
  classical
  have hs (x y : Fin n) (hx : x ∈ T) (hy : y ∈ T) : decEdge w u b x y ≤ 1 := by
    have H := h.cap hx hy
    by_cases hp : PairIs u b x y
    · simp [decEdge, hp]
      omega
    · have hn : w x y ≤ 1 := by
        by_contra! H
        rcases h.marked hx hy H with rfl | rfl
        · exact hp (Or.inl ⟨rfl, hchoose y hy H⟩)
        · exact hp (Or.inr ⟨hchoose x hx (by rwa [h.symm]), rfl⟩)
      simpa [decEdge, hp] using hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [decEdge, h.loop]
  · intro x y
    dsimp [decEdge]
    rw [h.symm x y, pair_swap (x:=x) (y:=y)]
  · intro x y hx hy
    exact (hs x y hx hy).trans (by decide)
  · intro x y hx hy H
    exact False.elim (Nat.not_lt_of_ge (hs x y hx hy) H)
  · intro x y hx hy H _
    exact False.elim (Nat.not_lt_of_ge (hs b x hb hx) H)

theorem remove_degree {n : ℕ} {T : Finset (Fin n)} {w : Weight n} {a b : Fin n}
    (h : Valid T w a) (hab : a ≠ b) (ha : a ∈ T) (hb : b ∈ T) (hw : 0 < w a b)
    (v : Fin n) :
    deg T (decEdge w a b) v + (if v = a ∨ v = b then 1 else 0) = deg T w v := by
  classical
  rw [← incident_sum T hab ha hb]
  unfold deg
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases H : PairIs a b v y
  · rw [decEdge, ite_eq_left H]
    have H' : 0 < w v y := by
      rcases H with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hw
      · rwa [h.symm]
    omega
  · simp [decEdge, H]

end HadwigerColoringDag.MarkedReduction


open scoped Classical
open Finset

namespace HadwigerColoringDag.MarkedReduction

open MinorEdgeLift

private theorem cut_deg {n : ℕ} {T : Finset (Fin n)} {u : Fin n} (hu : u ∈ T)
    (w : Weight n) (x : Fin n) :
    deg (T.erase u) w x + w x u = deg T w x := Finset.sum_erase_add _ _ hu

private theorem degree_support {n : ℕ} {T : Finset (Fin n)} {w : Weight n} {u : Fin n} :
    ∑ x ∈ T.filter (fun x => 0 < w u x), w u x = deg T w u := by
  unfold deg
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hx hn
  have hh : ¬ 0 < w u x := fun H => hn (Finset.mem_filter.mpr ⟨hx,H⟩)
  omega

private theorem total_strict_decrease {n : ℕ} {T : Finset (Fin n)} {w : Weight n} {u b : Fin n}
    (h : Valid T w u) (hu : u ∈ T) (hb : b ∈ T) (hub : u ≠ b) (hw : 0 < w u b) :
    (∑ x ∈ T, deg T (decEdge w u b) x) < ∑ x ∈ T, deg T w x := by
  apply Finset.sum_lt_sum
  · intro v _
    have H := remove_degree h hub hu hb hw v
    omega
  · exact ⟨u,hu,by
      have H := remove_degree h hub hu hb hw u
      simp at H
      omega⟩

private theorem complete_neighbors {n : ℕ} {T : Finset (Fin n)} {w : Weight n}
    {u a b c : Fin n} (hu : u ∈ T) (ha : a ∈ T.erase u) (hb : b ∈ T.erase u)
    (hc : c ∈ T.erase u) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hua : A w u a) (hub : A w u b) (huc : A w u c)
    (eab : A w a b) (eac : A w a c) (ebc : A w b c)
    (hs : ∀ ⦃x y⦄, A w x y → A w y x) : BranchMinor (A w) T := by
  let f : Fin 4 → Fin n := ![u,a,b,c]
  have hua' := (Finset.mem_erase.mp ha).1
  have hub' := (Finset.mem_erase.mp hb).1
  have huc' := (Finset.mem_erase.mp hc).1
  have hmam := (Finset.mem_erase.mp ha).2
  have hmbm := (Finset.mem_erase.mp hb).2
  have hmcm := (Finset.mem_erase.mp hc).2
  apply clique_four f
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [f, hua', hub', huc', hua'.symm, hub'.symm, huc'.symm,
        hab,hac,hbc,hab.symm,hac.symm,hbc.symm] at h ⊢
  · intro i
    fin_cases i
    · exact hu
    · exact hmam
    · exact hmbm
    · exact hmcm
  · have huaR := hs hua
    have hubR := hs hub
    have hucR := hs huc
    have eabR := hs eab
    have eacR := hs eac
    have ebcR := hs ebc
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [f, hua,hub,huc,eab,eac,ebc,huaR,hubR,hucR,eabR,eacR,ebcR] at hij ⊢

theorem marked_minor {n : ℕ} (T : Finset (Fin n)) (w : Weight n) (u : Fin n)
    (hu : u ∈ T) (hcard : 2 ≤ T.card) (hvalid : Valid T w u)
    (hdeg : ∀ v ∈ T, v ≠ u → 3 ≤ deg T w v) : BranchMinor (A w) T := by
  classical
  have run (k : ℕ) : ∀ d : ℕ, ∀ (T : Finset (Fin n)) (w : Weight n) (u : Fin n),
      T.card = k → (∑ x ∈ T, deg T w x) = d →
      u ∈ T → 2 ≤ T.card → Valid T w u →
      (∀ v ∈ T, v ≠ u → 3 ≤ deg T w v) → BranchMinor (A w) T := by
    induction k using Nat.strong_induction_on with
    | ind k ihK =>
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ihD =>
        intro T w u hk hd hu hcard hvalid hdeg
        let U := T.erase u
        let N := T.filter (fun x => 0 < w u x)
        have hUcard : 2 ≤ U.card := by
          have hcardU : U.card = T.card-1 := Finset.card_erase_of_mem hu
          obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
          obtain ⟨hvu,hvT⟩ := Finset.mem_erase.mp hv
          have hvd := hdeg v hvT hvu
          have hvsum := cut_deg hvT w v
          rw [hvalid.loop] at hvsum
          have hbound : deg (T.erase v) w v ≤ (T.erase v).card * 2 := by
            unfold deg
            simpa using Finset.sum_le_sum (s:=T.erase v)
              (g:=fun _ => 2) (fun x hx => hvalid.cap hvT (Finset.mem_erase.mp hx).2)
          rw [Finset.card_erase_of_mem hvT] at hbound
          omega
        have hUk : U.card < k := by
          rw [← hk]
          exact Finset.card_lt_card (Finset.erase_ssubset hu)
        have symmA : ∀ ⦃x y⦄, A w x y → A w y x := by
          intro x y h
          simpa [A, hvalid.symm y x] using h
        have hNU : N ⊆ U := by
          intro v hv
          obtain ⟨hvt,hvu⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_erase.mpr ⟨fun he => by simp [he, hvalid.loop] at hvu,hvt⟩
        have edgeN (x : Fin n) (hx : x ∈ N) : 0 < w u x := (Finset.mem_filter.mp hx).2
        have nonN (x : Fin n) (hx : x ∈ U) (hn : x ∉ N) : w x u = 0 := by
          have h := fun H => hn (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hx).2,H⟩)
          rw [hvalid.symm]
          by_contra! H
          exact h (by omega)
        have add_step (a b v : Fin n) (ha : a ∈ N) (hb : b ∈ N) (hab : a ≠ b) (hv : v ∈ U)
            (hm : w a b = 0 ∨ v = a ∨ v = b)
            (hlost : ∀ x ∈ U, x ≠ v → w x u ≤ if x = a ∨ x = b then 1 else 0) :
            BranchMinor (A w) T := by
          have hnew := add_valid hvalid hab hv hm
          have hnewDeg (x : Fin n) (hx : x ∈ U) (hxv : x ≠ v) :
              3 ≤ deg U (incEdge w a b) x := by
            have H := add_degree hab (hNU ha) (hNU hb) (w:=w) x
            have H' : deg U w x + w x u = deg T w x := cut_deg hu w x
            have hdx := hdeg x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
            have hl := hlost x hx hxv
            omega
          have H := ihK U.card hUk _ U (incEdge w a b) v rfl rfl hv hUcard hnew hnewDeg
          have hadd : BranchMinor (AddEdge (A w) a b) U :=
            H.mono (fun _ hx => hx) (by
              intro x y h
              by_cases p : PairIs a b x y
              · exact Or.inr p
              · exact Or.inl (by simpa [A, incEdge, p] using h))
          have H' := lift_replaced_edge (show u ∉ U from Finset.notMem_erase _ _)
            symmA (symmA (edgeN a ha)) (edgeN b hb) hadd
          exact H'.mono (by intro x hx; simpa [U, Finset.insert_erase hu] using hx) (fun _ _ h => h)
        by_cases hlarge : 4 ≤ deg T w u
        · have hex : N.Nonempty := by
            by_contra! he
            have H : N = ∅ := he
            have hd' := degree_support (T:=T) (w:=w) (u:=u)
            change ∑ x ∈ N, w u x = _ at hd'
            simp [H] at hd'
            omega
          obtain ⟨b,hb,hchoose⟩ : ∃ b ∈ N, ∀ y ∈ T, 1 < w u y → y = b := by
            by_cases h : ∃ b ∈ T, 1 < w u b
            · obtain ⟨b,hbt,hwb⟩ := h
              exact ⟨b,Finset.mem_filter.mpr ⟨hbt,by omega⟩,fun y hy hw => hvalid.unique hy hbt hw hwb⟩
            · obtain ⟨b,hb⟩ := hex
              exact ⟨b,hb,fun y hy hw => (h ⟨y,hy,hw⟩).elim⟩
          obtain ⟨hbu,hbt⟩ := Finset.mem_erase.mp (hNU hb)
          have hwb := edgeN b hb
          have hValid := remove_shift_valid hvalid hu hbt hchoose
          have hSmall := total_strict_decrease hvalid hu hbt hbu.symm hwb
          have hmin (x : Fin n) (hx : x ∈ T) (hxb : x ≠ b) :
              3 ≤ deg T (decEdge w u b) x := by
            have H := remove_degree hvalid hbu.symm hu hbt hwb x
            rcases eq_or_ne x u with rfl | hh
            · simp at H
              omega
            · simp [hh,hxb] at H
              have hx' := hdeg x hx hh
              omega
          have H := ihD _ (hSmall.trans_eq hd) T (decEdge w u b) b hk rfl hbt hcard hValid hmin
          exact H.mono (fun _ hx => hx) (fun x y h => lt_of_lt_of_le h (Nat.sub_le _ _))
        by_cases hsmall : N.card ≤ 1
        · obtain ⟨v,hv,hsole⟩ : ∃ v ∈ U, ∀ x ∈ N, x = v := by
            by_cases hne : N.Nonempty
            · obtain ⟨v,hv⟩ := hne
              exact ⟨v,hNU hv,fun x hx => Finset.card_le_one_iff.mp hsmall hx hv⟩
            · obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
              exact ⟨v,hv,fun x hx => (hne ⟨x,hx⟩).elim⟩
          have hm (x : Fin n) (hx : x ∈ U) (hxv : x ≠ v) : 3 ≤ deg U w x := by
            have H : deg U w x + w x u = deg T w x := cut_deg hu w x
            rw [nonN x hx (fun he => hxv (hsole x he)), Nat.add_zero] at H
            exact H ▸ hdeg x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
          have H := ihK _ hUk _ U w v rfl rfl hv hUcard (erase_valid hvalid hv) hm
          exact H.mono (Finset.erase_subset _ _) (fun _ _ h => h)
        by_cases htwo : N.card = 2
        · obtain ⟨a,b,hab,hN⟩ := Finset.card_eq_two.mp htwo
          have ha : a ∈ N := by simp [hN]
          have hb : b ∈ N := by simp [hN]
          have reduce (a b : Fin n) (ha : a ∈ N) (hb : b ∈ N) (hab : a ≠ b)
              (hn : N = {a,b}) (hbu : w u b ≤ 1) : BranchMinor (A w) T := by
            apply add_step a b a ha hb hab (hNU ha) (Or.inr (Or.inl rfl))
            intro x hx hxa
            by_cases hxb : x = b
            · subst x
              simpa [hvalid.symm b u] using hbu
            · have he : x ∉ N := by simp [hn,hxa,hxb]
              simp [nonN x hx he]
          by_cases hbu : w u b ≤ 1
          · exact reduce a b ha hb hab hN hbu
          · have hau : w u a ≤ 1 := by
              by_contra! hua
              exact hab (hvalid.unique (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hua
                (by omega))
            exact reduce b a hb ha hab.symm (by simpa [Finset.pair_comm] using hN) hau
        have hh : N.card ≤ deg T w u := by
          have H := Finset.sum_le_sum (s:=N) (f:=fun _ => 1) (g:=fun x => w u x)
            (fun x hx => edgeN x hx)
          have hn : ∑ x ∈ N, w u x = deg T w u := degree_support
          rw [hn] at H
          simpa using H
        have hcount : N.card = 3 := by omega
        have hunit (x : Fin n) (hx : x ∈ N) : w u x ≤ 1 := by
          by_contra! H
          have hSum : ∑ z ∈ N.erase x, w u z + w u x = deg T w u := by
            rw [Finset.sum_erase_add N _ hx]
            exact degree_support
          have hl : (N.erase x).card ≤ ∑ y ∈ N.erase x, w u y := by
            simpa using Finset.sum_le_sum (s:=N.erase x) (f:=fun _ => 1) (g:=fun y => w u y)
              (fun y hy => edgeN y (Finset.mem_erase.mp hy).2)
          rw [Finset.card_erase_of_mem hx, hcount] at hl
          omega
        obtain ⟨a,b,c,hab,hac,hbc,hN⟩ := Finset.card_eq_three.mp hcount
        have ha : a ∈ N := by simp [hN]
        have hb : b ∈ N := by simp [hN]
        have hc : c ∈ N := by simp [hN]
        have reduce (a b c : Fin n) (ha : a ∈ N) (hb : b ∈ N) (hc : c ∈ N) (hab : a ≠ b)
            (hn : N = {a,b,c}) (hzero : w a b = 0) : BranchMinor (A w) T := by
          apply add_step a b c ha hb hab (hNU hc) (Or.inl hzero)
          intro x hx hxc
          by_cases h : x ∈ N
          · have hx' : x = a ∨ x = b := by simpa [hn,hxc] using h
            simpa [hx', hvalid.symm x u] using hunit x h
          · simp [nonN x hx h]
        by_cases hab0 : w a b = 0
        · exact reduce a b c ha hb hc hab hN hab0
        by_cases hac0 : w a c = 0
        · exact reduce a c b ha hc hb hac (by simp [hN, Finset.pair_comm b c]) hac0
        by_cases hbc0 : w b c = 0
        · have H : N = {b,c,a} := by
            rw [hN]
            ext x
            simp [or_comm, or_left_comm]
          exact reduce b c a hb hc ha hbc H hbc0
        exact complete_neighbors hu (hNU ha) (hNU hb) (hNU hc) hab hac hbc
          (edgeN a ha) (edgeN b hb) (edgeN c hc)
          (Nat.pos_of_ne_zero hab0) (Nat.pos_of_ne_zero hac0) (Nat.pos_of_ne_zero hbc0) symmA
  exact run _ _ T w u rfl rfl hu hcard hvalid hdeg

end HadwigerColoringDag.MarkedReduction



open scoped Classical

namespace HadwigerColoringDag.DiracK4Reduction

private def neighbors {n : ℕ} (adj : Fin n → Fin n → Bool) (T : Finset (Fin n))
    (v : Fin n) : Finset (Fin n) :=
  (T.erase v).filter (fun u => adj v u = true)

private theorem color_of_small_neighborhoods {n : ℕ} {adj : Fin n → Fin n → Bool}
    (hloop : ∀ v, adj v v = false)
    (hsymm : ∀ u v, adj u v = adj v u)
    (hsmall : ∀ T : Finset (Fin n), T.Nonempty → ∃ v ∈ T, (neighbors adj T v).card ≤ 2)
    (T : Finset (Fin n)) :
    ∃ col : Fin n → Fin 3, ∀ u ∈ T, ∀ v ∈ T, adj u v = true → col u ≠ col v := by
  classical
  induction T using Finset.strongInductionOn
  rename_i T ih
  by_cases hT : T.Nonempty
  · obtain ⟨v, hv, hcard⟩ := hsmall T hT
    obtain ⟨col, hcol⟩ := ih (T.erase v) (Finset.erase_ssubset hv)
    let colors := (neighbors adj T v).image col
    have hcolors : colors.card ≤ 2 := Finset.card_image_le.trans hcard
    have hfree : ∃ c : Fin 3, c ∉ colors := by
      by_contra! h
      have huniv : colors = Finset.univ := Finset.eq_univ_of_forall h
      simp [huniv] at hcolors
    obtain ⟨c, hc⟩ := hfree
    have hedge (u : Fin n) (hu : u ∈ T) (hne : u ≠ v) (ha : adj v u = true) :
        c ≠ col u := by
      intro he
      apply hc
      rw [he]
      exact Finset.mem_image_of_mem col (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hu⟩, ha⟩)
    refine ⟨fun u => if u = v then c else col u, ?_⟩
    intro a ha b hb hab
    rcases eq_or_ne a v with rfl | hav
    · have hbv : b ≠ a := fun h => by simp [h, hloop] at hab
      simpa only [ite_true, eq_self, ite_eq_right hbv] using hedge b hb hbv hab
    · rcases eq_or_ne b v with rfl | hbv
      · simpa only [ite_eq_right hav, eq_self, ite_true] using
          Ne.symm (hedge a ha hav ((hsymm a b).symm.trans hab))
      · simpa only [ite_eq_right hav, ite_eq_right hbv] using
          hcol a (Finset.mem_erase.mpr ⟨hav, ha⟩) b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hab
  · exact ⟨fun _ => 0, fun u hu => (hT ⟨u, hu⟩).elim⟩

theorem from_min_degree_three
    (dirac : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
      (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
      ∀ T : Finset (Fin n), T.Nonempty →
        (∀ v ∈ T, 3 ≤ (neighbors adj T v).card) → Specs.HasKtMinor 4 n adj) :
    Specs.HadwigerDiracK4ThreeColorWitnessSpec := by
  intro n adj hloop hsymm
  by_cases hminor : Specs.HasKtMinor 4 n adj
  · exact Or.inr hminor
  · refine Or.inl ?_
    have hsmall (T : Finset (Fin n)) (hT : T.Nonempty) :
        ∃ v ∈ T, (neighbors adj T v).card ≤ 2 := by
      by_contra! h
      exact hminor (dirac n adj hloop hsymm T hT (fun v hv => h v hv))
    obtain ⟨col, hcol⟩ := color_of_small_neighborhoods hloop hsymm hsmall Finset.univ
    exact ⟨col, fun a b => hcol a (Finset.mem_univ a) b (Finset.mem_univ b)⟩


theorem lift_minor {t m n : ℕ} (f : Fin m ↪ Fin n) (adj : Fin n → Fin n → Bool)
    (hm : Specs.HasKtMinor t m (fun a b => adj (f a) (f b))) :
    Specs.HasKtMinor t n adj := by
  obtain ⟨B, hne, hdisj, hconn, hedges⟩ := hm
  refine ⟨fun i => (B i).map f, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hne i).map
  · intro i j hij
    rw [Finset.disjoint_left]
    intro a hai haj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hai
    obtain ⟨v, hv, huv⟩ := Finset.mem_map.mp haj
    have he : v = u := f.injective huv
    exact Finset.disjoint_left.mp (hdisj i j hij) hu (he ▸ hv)
  · intro i a ha b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨L, w, hzero, hlast, hmem, hw⟩ := hconn i u hu v hv
    exact ⟨L, fun s => f (w s), congrArg f hzero, congrArg f hlast,
      fun s hs => Finset.mem_map.mpr ⟨w s, hmem s hs, rfl⟩, hw⟩
  · intro i j hij
    obtain ⟨u, hu, v, hv, huv⟩ := hedges i j hij
    exact ⟨f u, Finset.mem_map.mpr ⟨u, hu, rfl⟩, f v, Finset.mem_map.mpr ⟨v, hv, rfl⟩, huv⟩


theorem from_full_min_degree_three
    (dirac : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
      0 < n → (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
      (∀ v, 3 ≤ ((Finset.univ.filter fun u => adj v u = true) : Finset (Fin n)).card) →
      Specs.HasKtMinor 4 n adj) :
    Specs.HadwigerDiracK4ThreeColorWitnessSpec := by
  classical
  apply from_min_degree_three
  intro n adj hloop hsymm T hT hdeg
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let f : Fin T.card ↪ Fin n :=
    e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hf (v : Fin T.card) : f v ∈ T := (e v).property
  have hsurj (u : Fin n) (hu : u ∈ T) : ∃ v : Fin T.card, f v = u :=
    ⟨e.symm ⟨u, hu⟩, congrArg Subtype.val (e.apply_symm_apply ⟨u, hu⟩)⟩
  apply lift_minor f adj
  refine dirac T.card (fun a b => adj (f a) (f b)) hT.card_pos
    (fun v => hloop (f v)) (fun u v => hsymm (f u) (f v)) ?_
  intro v
  let N : Finset (Fin T.card) := Finset.univ.filter fun u => adj (f v) (f u) = true
  have hN : N.map f = neighbors adj T (f v) := by
    ext u
    simp only [N, neighbors, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨fun he => by simp [he, hloop] at hi, hf i⟩, hi⟩
    · rintro ⟨⟨_, hu⟩, hau⟩
      obtain ⟨i, rfl⟩ := hsurj u hu
      exact ⟨i, hau, rfl⟩
  change 3 ≤ N.card
  rw [← Finset.card_map (f := f), hN]
  exact hdeg (f v) (hf v)

end HadwigerColoringDag.DiracK4Reduction



namespace HadwigerColoringDag.HadwigerDiracK4ThreeColorWitness

open MinorEdgeLift MarkedReduction

theorem hadwiger_dirac_k4_ok : Specs.HadwigerDiracK4ThreeColorWitnessSpec := by
  apply DiracK4Reduction.from_full_min_degree_three
  intro n adj hn hl hs hd
  classical
  let w : Weight n := fun x y => if adj x y = true then 1 else 0
  let T : Finset (Fin n) := Finset.univ
  let u : Fin n := ⟨0, hn⟩
  have cap (x y : Fin n) : w x y ≤ 1 := by
    unfold w
    split <;> decide
  have hT : 2 ≤ T.card := by
    have H := Finset.card_le_card (Finset.filter_subset (fun y => adj u y = true) T)
    have Hd := hd u
    change 3 ≤ (T.filter (fun y => adj u y = true)).card at Hd
    omega
  have valid : Valid T w u := by
    refine ⟨?_, ?_, fun hx hy => (cap _ _).trans (by decide), ?_, ?_⟩
    · intro x
      simp [w, hl]
    · intro x y
      simp [w, hs x y]
    · intro x y _ _ e
      exact (Nat.not_lt_of_ge (cap x y) e).elim
    · intro x y _ _ e _
      exact (Nat.not_lt_of_ge (cap u x) e).elim
  have hdeg (v : Fin n) : 3 ≤ deg T w v := by
    simpa [deg, T, w, Finset.sum_boole] using hd v
  apply to_locked
  exact (marked_minor T w u (Finset.mem_univ u) hT valid (fun v _ _ => hdeg v)).mono
    (T:=T) (U:=T) (fun _ hx => hx) (by
      intro a b h
      by_cases H : adj a b = true
      · exact H
      · simp [A, w, H] at h)

end HadwigerColoringDag.HadwigerDiracK4ThreeColorWitness
