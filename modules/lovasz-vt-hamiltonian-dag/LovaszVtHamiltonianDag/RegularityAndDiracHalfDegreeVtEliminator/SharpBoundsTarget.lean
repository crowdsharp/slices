import LovaszVtHamiltonianDag.Specs
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find

open scoped Classical

namespace LovaszVtHamiltonianDag.RegularityAndDiracHalfDegreeVtEliminator

private def Along {m n : ℕ} (adj : Fin n → Fin n → Bool) (p : Fin m ↪ Fin n) : Prop :=
  ∀ i j : Fin m, i.val + 1 = j.val → adj (p i) (p j) = true

private def HasPath {n : ℕ} (adj : Fin n → Fin n → Bool) (m : ℕ) : Prop :=
  ∃ p : Fin m ↪ Fin n, Along adj p

private def nbr {n : ℕ} (adj : Fin n → Fin n → Bool) (a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun b => adj a b = true)

private theorem prepend {k n : ℕ} {adj : Fin n → Fin n → Bool}
    (p : Fin (k + 1) ↪ Fin n) (hp : Along adj p)
    (x : Fin n) (hx : ∀ i, x ≠ p i) (ha : adj x (p 0) = true) :
    HasPath adj (k + 2) := by
  let g : Fin (k + 2) → Fin n := Fin.cases x p
  have hg : Function.Injective g := by
    intro i j h
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact (hx j h).elim
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (hx i h.symm).elim
      | succ j => exact congrArg Fin.succ (p.injective h)
  refine ⟨⟨g, hg⟩, ?_⟩
  intro i j h
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp at h
    | succ j =>
      change adj x (p j) = true
      have hj : j = 0 := by apply Fin.ext; simp at h; simpa using h
      simpa [hj] using ha
  | succ i =>
    induction j using Fin.cases with
    | zero => simp at h
    | succ j =>
      exact hp i j (by simp at h; omega)

private theorem reverse_along {m n : ℕ} {adj : Fin n → Fin n → Bool}
    (hsym : ∀ a b, adj a b = adj b a) (p : Fin m ↪ Fin n) (hp : Along adj p) :
    Along adj (Fin.revPerm.toEmbedding.trans p) := by
  intro i j hij
  change adj (p i.rev) (p j.rev) = true
  rw [hsym]
  apply hp
  simp only [Fin.val_rev]
  omega

private theorem close_path {k n : ℕ} {adj : Fin n → Fin n → Bool}
    (hsym : ∀ a b, adj a b = adj b a) (p : Fin (k + 1) ↪ Fin n)
    (hp : Along adj p) (a : Fin k) (h₀ : adj (p 0) (p a.succ) = true)
    (h₁ : adj (p (Fin.last k)) (p a.castSucc) = true) :
    ∃ q : Fin (k + 1) ↪ Fin n, Along adj q ∧ adj (q (Fin.last k)) (q 0) = true := by
  let turn (i : Fin (k + 1)) : Fin (k + 1) :=
    ⟨if i.val ≤ a.val then i.val else k + 1 + a.val - i.val, by
      split <;> omega⟩
  have hinj : Function.Injective turn := by
    intro i j h
    have hval := congrArg Fin.val h
    change (if i.val ≤ a.val then i.val else k + 1 + a.val - i.val) =
      (if j.val ≤ a.val then j.val else k + 1 + a.val - j.val) at hval
    apply Fin.ext
    split_ifs at hval <;> omega
  let q := (⟨turn, hinj⟩ : Fin (k + 1) ↪ Fin (k + 1)).trans p
  have hleft (i : Fin (k + 1)) (hi : i.val ≤ a.val) : turn i = i :=
    Fin.ext (ite_eq_left hi)
  have hright (i : Fin (k + 1)) (hi : a.val < i.val) :
      (turn i).val = k + 1 + a.val - i.val := ite_eq_right (not_le.mpr hi)
  refine ⟨q, ?_, ?_⟩
  · intro i j hij
    change adj (p (turn i)) (p (turn j)) = true
    by_cases hj : j.val ≤ a.val
    · rw [hleft i (by omega), hleft j hj]
      exact hp i j hij
    · by_cases hi : i.val ≤ a.val
      · rw [hleft i hi, show i = a.castSucc by apply Fin.ext; simp; omega,
          show turn j = Fin.last k by apply Fin.ext; rw [hright j (by omega)]; simp; omega,
          hsym]
        exact h₁
      · rw [hsym]
        apply hp
        rw [hright i (by omega), hright j (by omega)]
        omega
  · change adj (p (turn (Fin.last k))) (p (turn 0)) = true
    rw [hleft 0 (by simp), show turn (Fin.last k) = a.succ by
      apply Fin.ext
      rw [hright _ (by simp [a.isLt])]
      simp; omega, hsym]
    exact h₀

private theorem rotate_prepend {k n : ℕ} {adj : Fin n → Fin n → Bool}
    (q : Fin (k + 1) ↪ Fin n) (hq : Along adj q) (hc : adj (q (Fin.last k)) (q 0) = true)
    (a : Fin (k + 1)) (x : Fin n) (hx : ∀ i, x ≠ q i) (ha : adj x (q a) = true) :
    HasPath adj (k + 2) := by
  let rotation (i : Fin (k + 1)) : Fin (k + 1) :=
    ⟨if a.val + i.val ≤ k then a.val + i.val else a.val + i.val - (k + 1), by
      split <;> omega⟩
  have hinj : Function.Injective rotation := by
    intro i j h
    have hval := congrArg Fin.val h
    change (if a.val + i.val ≤ k then a.val + i.val else a.val + i.val - (k + 1)) =
      (if a.val + j.val ≤ k then a.val + j.val else a.val + j.val - (k + 1)) at hval
    apply Fin.ext
    split_ifs at hval <;> omega
  let p := (⟨rotation, hinj⟩ : Fin (k + 1) ↪ Fin (k + 1)).trans q
  have h0 : rotation 0 = a := by apply Fin.ext; simp [rotation, Nat.le_of_lt_succ a.isLt]
  apply prepend p _ x (fun i => hx (rotation i)) _
  · intro i j hij
    change adj (q (rotation i)) (q (rotation j)) = true
    have step : (rotation i).val + 1 = (rotation j).val ∨
        (rotation i = Fin.last k ∧ rotation j = 0) := by
      simp only [Fin.ext_iff, Fin.val_last, Fin.val_zero, rotation]
      split_ifs <;> omega
    rcases step with h | ⟨h₁, h₂⟩
    · exact hq _ _ h
    · rwa [h₁, h₂]
  · change adj x (q (rotation 0)) = true
    rwa [h0]

private theorem cross_edge {n m : ℕ} {adj : Fin n → Fin n → Bool}
    (hloop : ∀ a, adj a a = false) (hsym : ∀ a b, adj a b = adj b a)
    (hdeg : ∀ a, n - 1 ≤ 2 * (nbr adj a).card) (hm : 0 < m) (hmn : m < n)
    (p : Fin m ↪ Fin n) : ∃ (x : Fin n) (a : Fin m), (∀ i, x ≠ p i) ∧ adj x (p a) = true := by
  let T := Finset.univ.map p
  have hcard : T.card = m := by simp [T]
  have hmem (i : Fin m) : p i ∈ T := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hiff (x : Fin n) : x ∉ T ↔ ∀ i, x ≠ p i := by
    simp [T, Finset.mem_map, eq_comm]
  by_contra! h
  have hout : ∃ x : Fin n, x ∉ T := by
    by_contra! h'
    have hall : T = Finset.univ := Finset.eq_univ_of_forall h'
    simp [hall] at hcard
    omega
  obtain ⟨x, hx⟩ := hout
  let a : Fin m := ⟨0, hm⟩
  have hy : p a ∈ T := hmem a
  let U := Finset.univ \ T
  have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
  have hU : U.card = n - m := by
    simp [U, Finset.card_sdiff_of_subset (Finset.subset_univ T), hcard]
  have hdx : (nbr adj x).card ≤ (U.erase x).card := by
    apply Finset.card_le_card
    intro y hy'
    have hxy := (Finset.mem_filter.mp hy').2
    have hyx : y ≠ x := by
      rintro rfl
      simp [hloop] at hxy
    refine Finset.mem_erase.mpr ⟨hyx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro hyT
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hyT
    exact h x i ((hiff x).mp hx) hxy
  have hdy : (nbr adj (p a)).card ≤ (T.erase (p a)).card := by
    apply Finset.card_le_card
    intro y hy'
    have hay := (Finset.mem_filter.mp hy').2
    have hya : y ≠ p a := by
      rintro rfl
      simp [hloop] at hay
    refine Finset.mem_erase.mpr ⟨hya, ?_⟩
    by_contra hyT
    exact h y a ((hiff y).mp hyT) ((hsym _ _).trans hay)
  rw [Finset.card_erase_of_mem hxU, hU] at hdx
  rw [Finset.card_erase_of_mem hy, hcard] at hdy
  have h₁ := hdeg x
  have h₂ := hdeg (p a)
  omega

private theorem find_indices {k n : ℕ} {adj : Fin n → Fin n → Bool}
    (hloop : ∀ a, adj a a = false) (hdeg : ∀ a, n - 1 ≤ 2 * (nbr adj a).card)
    (hk : k + 1 < n) (p : Fin (k + 1) ↪ Fin n)
    (hfirst : ∀ x, adj (p 0) x = true → ∃ i, p i = x)
    (hlast : ∀ x, adj (p (Fin.last k)) x = true → ∃ i, p i = x) :
    ∃ a : Fin k, adj (p 0) (p a.succ) = true ∧ adj (p (Fin.last k)) (p a.castSucc) = true := by
  let A := Finset.univ.filter (fun i : Fin k => adj (p 0) (p i.succ) = true)
  let B := Finset.univ.filter (fun i : Fin k => adj (p (Fin.last k)) (p i.castSucc) = true)
  have hA : A.map ((Fin.succEmb k).trans p) = nbr adj (p 0) := by
    ext x
    simp only [A, nbr, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      obtain ⟨i, rfl⟩ := hfirst x hx
      induction i using Fin.cases with
      | zero => simp [hloop] at hx
      | succ i => exact ⟨i, hx, rfl⟩
  have hB : B.map (Fin.castSuccEmb.trans p) = nbr adj (p (Fin.last k)) := by
    ext x
    simp only [B, nbr, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      obtain ⟨i, rfl⟩ := hlast x hx
      induction i using Fin.lastCases with
      | last => simp [hloop] at hx
      | cast i => exact ⟨i, hx, rfl⟩
  have h₁ := hdeg (p 0)
  have h₂ := hdeg (p (Fin.last k))
  rw [← hA, Finset.card_map] at h₁
  rw [← hB, Finset.card_map] at h₂
  by_contra! hab
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact hab i (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hbnd := Finset.card_le_univ (A ∪ B)
  rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at hbnd
  omega

theorem dirac_half_deg_vt_ok : LovaszVtHamiltonianDag.Specs.RegularityAndDiracHalfDegreeVtEliminatorSpec := by
  intro n adj hn hloop hsym _ hdeg
  classical
  change ∀ a, n - 1 ≤ 2 * (nbr adj a).card at hdeg
  have hOne : HasPath adj 1 := by
    refine ⟨⟨fun _ => ⟨0, by omega⟩, fun a b _ => Subsingleton.elim a b⟩, ?_⟩
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hpos : 1 ≤ Nat.findGreatest (HasPath adj) n := Nat.le_findGreatest hn hOne
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.findGreatest (HasPath adj) n ≠ 0)
  change Nat.findGreatest (HasPath adj) n = k + 1 at hk
  have hkn : k + 1 ≤ n := by rw [← hk]; exact Nat.findGreatest_le n
  have hm : HasPath adj (k + 1) := hk ▸ Nat.findGreatest_spec hn hOne
  obtain ⟨p, hp⟩ := hm
  have hfull : k + 1 = n := by
    by_contra! h
    have hlt : k + 1 < n := lt_of_le_of_ne hkn h
    have hmax : ¬ HasPath adj (k + 2) := fun h' => by
      have hb := Nat.le_findGreatest (P := HasPath adj) (show k + 2 ≤ n by omega) h'
      omega
    have hfirst (x : Fin n) (hx : adj (p 0) x = true) : ∃ i, p i = x := by
      by_contra! h'
      exact hmax (prepend p hp x (fun i => Ne.symm (h' i)) ((hsym x (p 0)).trans hx))
    have hlast (x : Fin n) (hx : adj (p (Fin.last k)) x = true) : ∃ i, p i = x := by
      by_contra! h'
      exact hmax (prepend (Fin.revPerm.toEmbedding.trans p) (reverse_along hsym p hp) x
        (fun i => Ne.symm (h' i.rev)) ((hsym x (p (Fin.last k))).trans hx))
    obtain ⟨i, hi, hi'⟩ := find_indices hloop hdeg hlt p hfirst hlast
    obtain ⟨q, hq, hc⟩ := close_path hsym p hp i hi hi'
    obtain ⟨x, a, hx, ha⟩ := cross_edge hloop hsym hdeg (by omega) hlt q
    exact hmax (rotate_prepend q hq hc a x hx ha)
  subst n
  exact ⟨Equiv.ofBijective p ⟨p.injective, Finite.injective_iff_surjective.mp p.injective⟩, hp⟩

end LovaszVtHamiltonianDag.RegularityAndDiracHalfDegreeVtEliminator
