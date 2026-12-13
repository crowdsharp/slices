import GaleRyserRealizationDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

namespace GaleRyserRealizationDag.ConjugateMajorizationImpliesRealizationWitness

private def rowPrefix (m K : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i => i.val < K)

private theorem card_prefix (m K : ℕ) : (rowPrefix m K).card = min m K := by
  classical
  rw [← Finset.card_range (min m K)]
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    exact Finset.mem_range.mpr (lt_min i.isLt (Finset.mem_filter.mp hi).2)
  · intro i _ j _ h
    exact Fin.ext h
  · intro t ht
    have h := Finset.mem_range.mp ht
    exact ⟨⟨t, h.trans_le (min_le_left _ _)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans_le (min_le_right _ _)⟩, rfl⟩

private def transfer {m n : ℕ} (M : Fin m → Fin n → ℕ)
    (i j : Fin m) (k : Fin n) (x : Fin m) (y : Fin n) : ℕ :=
  if x = i ∧ y = k then 0 else if x = j ∧ y = k then 1 else M x y

private theorem transfer_eval {m n : ℕ} (M : Fin m → Fin n → ℕ)
    (i j : Fin m) (k : Fin n) (hij : i ≠ j) (hi : M i k = 1) (hj : M j k = 0)
    (x : Fin m) (y : Fin n) :
    (transfer M i j k x y : ℤ) = (M x y : ℤ) +
      (if x = j ∧ y = k then 1 else 0) - (if x = i ∧ y = k then 1 else 0) := by
  by_cases hy : y = k
  · subst y
    by_cases hxi : x = i
    · subst x
      simp [transfer, hi, hij]
    · by_cases hxj : x = j
      · subst x
        simp [transfer, hj, hij.symm]
      · simp [transfer, hxi, hxj]
  · simp [transfer, hy]

private theorem transfer_rows {m n : ℕ} (M : Fin m → Fin n → ℕ)
    (i j : Fin m) (k : Fin n) (hij : i ≠ j) (hi : M i k = 1) (hj : M j k = 0)
    (x : Fin m) :
    ((∑ y : Fin n, transfer M i j k x y : ℕ) : ℤ) = ((∑ y : Fin n, M x y : ℕ) : ℤ) +
      (if x = j then 1 else 0) - (if x = i then 1 else 0) := by
  have hit (a : Fin m) : (∑ y : Fin n, if x = a ∧ y = k then (1 : ℤ) else 0) =
      if x = a then 1 else 0 := by
    by_cases h : x = a <;> simp [h]
  simp only [Nat.cast_sum, transfer_eval M i j k hij hi hj, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hit]

private theorem transfer_cols {m n : ℕ} (M : Fin m → Fin n → ℕ)
    (i j : Fin m) (k : Fin n) (hij : i ≠ j) (hi : M i k = 1) (hj : M j k = 0)
    (y : Fin n) :
    (∑ x : Fin m, transfer M i j k x y) = ∑ x : Fin m, M x y := by
  have hit (a : Fin m) : (∑ x : Fin m, if x = a ∧ y = k then (1 : ℤ) else 0) =
      if y = k then 1 else 0 := by
    by_cases h : y = k <;> simp [h]
  have h : ((∑ x : Fin m, transfer M i j k x y : ℕ) : ℤ) = ((∑ x : Fin m, M x y : ℕ) : ℤ) := by
    simp only [Nat.cast_sum, transfer_eval M i j k hij hi hj, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hit, add_sub_cancel_right]
  exact_mod_cast h

private theorem transfer_prefix {m n : ℕ} (M : Fin m → Fin n → ℕ)
    (i j : Fin m) (k : Fin n) (hij : i ≠ j) (hi : M i k = 1) (hj : M j k = 0) (K : ℕ) :
    ((∑ x ∈ rowPrefix m K, ∑ y : Fin n, transfer M i j k x y : ℕ) : ℤ) =
      ((∑ x ∈ rowPrefix m K, ∑ y : Fin n, M x y : ℕ) : ℤ) +
        (if j.val < K then 1 else 0) - (if i.val < K then 1 else 0) := by
  have hit (a : Fin m) : (∑ x ∈ rowPrefix m K, if x = a then (1 : ℤ) else 0) =
      if a.val < K then 1 else 0 := by simp [rowPrefix]
  rw [Nat.cast_sum, Nat.cast_sum]
  simp only [transfer_rows M i j k hij hi hj,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, hit]


private theorem balance {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hmono : ∀ i j : Fin m, i ≤ j → r j ≤ r i)
    (hmass : (∑ i, r i) = ∑ j, c j)
    (M₀ : Fin m → Fin n → ℕ)
    (hbin₀ : ∀ i j, M₀ i j = 0 ∨ M₀ i j = 1)
    (hcol₀ : ∀ j, ∑ i, M₀ i j = c j)
    (hpref₀ : ∀ K : ℕ, K ≤ m →
      (∑ i ∈ rowPrefix m K, r i) ≤ ∑ i ∈ rowPrefix m K, ∑ j, M₀ i j) :
    ∃ M : Fin m → Fin n → ℕ, (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      (∀ i, ∑ j, M i j = r i) ∧ (∀ j, ∑ i, M i j = c j) := by
  classical
  let rows (M : Fin m → Fin n → ℕ) (i : Fin m) := ∑ j, M i j
  let defect (M : Fin m → Fin n → ℕ) := ∑ i : Fin m, (rows M i - r i)
  have main : ∀ D : ℕ, ∀ M : Fin m → Fin n → ℕ,
      (∀ i j, M i j = 0 ∨ M i j = 1) →
      (∀ j, ∑ i, M i j = c j) →
      (∀ K : ℕ, K ≤ m → (∑ i ∈ rowPrefix m K, r i) ≤ ∑ i ∈ rowPrefix m K, rows M i) →
      defect M = D →
      ∃ N : Fin m → Fin n → ℕ, (∀ i j, N i j = 0 ∨ N i j = 1) ∧
        (∀ i, ∑ j, N i j = r i) ∧ (∀ j, ∑ i, N i j = c j) := by
    intro D
    induction D using Nat.strong_induction_on with
    | ind D ih =>
      intro M hbin hcol hpref hD
      by_cases hgood : ∀ x, rows M x = r x
      · exact ⟨M, hbin, hgood, hcol⟩
      have htot : (∑ x, rows M x) = ∑ x, r x := by
        rw [hmass]
        dsimp [rows]
        rw [Finset.sum_comm]
        simp only [hcol]
      let E := Finset.univ.filter (fun x : Fin m => rows M x ≠ r x)
      have hE : E.Nonempty := by simpa [E, Finset.Nonempty] using hgood
      obtain ⟨i, hiE, himin⟩ := Finset.exists_min_image E Fin.val hE
      have hiE' : rows M i ≠ r i := (Finset.mem_filter.mp hiE).2
      have hearly (x : Fin m) (hx : x.val < i.val) : rows M x = r x := by
        by_contra hh
        exact (not_le_of_gt hx) (himin x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩))
      have hi : r i < rows M i := by
        by_contra! h
        have hi' : rows M i < r i := lt_of_le_of_ne h hiE'
        let S := rowPrefix m (i.val + 1)
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self _⟩
        have hx (x : Fin m) (hx : x ∈ S) : rows M x ≤ r x := by
          have hx' : x.val < i.val + 1 := (Finset.mem_filter.mp hx).2
          by_cases hxi : x.val < i.val
          · rw [hearly x hxi]
          · have he : x = i := Fin.ext (by omega)
            exact he ▸ h
        exact (not_lt_of_ge (hpref (i.val + 1) i.isLt))
          (Finset.sum_lt_sum hx ⟨i, hiS, hi'⟩)
      let E' := Finset.univ.filter (fun x : Fin m => rows M x < r x)
      have hE' : E'.Nonempty := by
        by_contra h
        have hge (x : Fin m) : r x ≤ rows M x := by
          by_contra! hx
          exact h ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
        exact (ne_of_lt (Finset.sum_lt_sum (fun x _ => hge x) ⟨i, Finset.mem_univ _, hi⟩)) htot.symm
      obtain ⟨j, hjE, hjmin⟩ := Finset.exists_min_image E' Fin.val hE'
      have hj : rows M j < r j := (Finset.mem_filter.mp hjE).2
      have hjBefore (x : Fin m) (hx : x.val < j.val) : r x ≤ rows M x := by
        by_contra! hh
        exact (not_le_of_gt hx) (hjmin x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩))
      have hij : i.val < j.val := by
        by_contra! h
        rcases lt_or_eq_of_le h with hlt | he
        · exact (ne_of_lt hj) (hearly j hlt)
        · have he' : j = i := Fin.ext he
          rw [he'] at hj
          omega
      have hni : i ≠ j := fun h => (ne_of_lt hij) (congrArg Fin.val h)
      have hk : ∃ k : Fin n, M i k = 1 ∧ M j k = 0 := by
        by_contra! h
        have hh (k : Fin n) : M i k ≤ M j k := by
          rcases hbin i k with hi' | hi' <;> rcases hbin j k with hj' | hj'
          · simp [hi', hj']
          · simp [hi', hj']
          · exact (h k hi' hj').elim
          · simp [hi', hj']
        have hm : rows M i ≤ rows M j := Finset.sum_le_sum (fun k _ => hh k)
        have hr := hmono i j (show i ≤ j from hij.le)
        omega
      obtain ⟨k, hik, hjk⟩ := hk
      let N := transfer M i j k
      have htrans (x : Fin m) : (rows N x : ℤ) = (rows M x : ℤ) +
          (if x = j then 1 else 0) - (if x = i then 1 else 0) :=
        transfer_rows M i j k hni hik hjk x
      have hbin' (x : Fin m) (y : Fin n) : N x y = 0 ∨ N x y = 1 := by
        dsimp [N, transfer]
        split_ifs <;> simp [hbin]
      have hcol' (y : Fin n) : (∑ x, N x y) = c y :=
        (transfer_cols M i j k hni hik hjk y).trans (hcol y)
      have hpref' (K : ℕ) (hK : K ≤ m) :
          (∑ x ∈ rowPrefix m K, r x) ≤ ∑ x ∈ rowPrefix m K, rows N x := by
        have hcast := transfer_prefix M i j k hni hik hjk K
        change ((∑ x ∈ rowPrefix m K, rows N x : ℕ) : ℤ) =
          ((∑ x ∈ rowPrefix m K, rows M x : ℕ) : ℤ) +
          (if j.val < K then 1 else 0) - (if i.val < K then 1 else 0) at hcast
        have hbase := hpref K hK
        by_cases hiK : i.val < K
        · by_cases hjK : j.val < K
          · simp only [if_pos hiK, if_pos hjK, add_sub_cancel_right] at hcast
            omega
          · have hless : (∑ x ∈ rowPrefix m K, r x) < ∑ x ∈ rowPrefix m K, rows M x :=
              Finset.sum_lt_sum
                (fun x hx => hjBefore x (((Finset.mem_filter.mp hx).2).trans_le (Nat.le_of_not_gt hjK)))
                ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiK⟩, hi⟩
            simp only [if_pos hiK, if_neg hjK, add_zero] at hcast
            omega
        · have hnJ : ¬ j.val < K := by omega
          simp only [if_neg hiK, if_neg hnJ, add_zero, sub_zero] at hcast
          omega
      have hdiff (x : Fin m) : rows N x - r x ≤ rows M x - r x := by
        have h := htrans x
        by_cases hxi : x = i
        · subst x
          simp [hni] at h
          omega
        · by_cases hxj : x = j
          · subst x
            simp [hni.symm] at h
            omega
          · simp [hxi, hxj] at h
            omega
      have hstrict : rows N i - r i < rows M i - r i := by
        have h := htrans i
        simp [hni] at h
        omega
      have hlt : defect N < defect M :=
        Finset.sum_lt_sum (fun x _ => hdiff x) ⟨i, Finset.mem_univ _, hstrict⟩
      exact ih (defect N) (hlt.trans_eq hD) N hbin' hcol' hpref' rfl
  exact main (defect M₀) M₀ hbin₀ hcol₀ hpref₀ rfl

theorem conj_maj_realize_ok : GaleRyserRealizationDag.Specs.ConjugateMajorizationImpliesRealizationWitnessSpec := by
  classical
  intro m n r c hmono hmass hpref
  have hc (j : Fin n) : c j ≤ m := by
    by_contra! hj
    have h := hpref m (le_refl m)
    have hfull : (Finset.univ.filter (fun i : Fin m => i.val < m)) = Finset.univ := by simp
    rw [hfull, hmass] at h
    exact (not_lt_of_ge h) (Finset.sum_lt_sum (fun x _ => min_le_left _ _)
      ⟨j, Finset.mem_univ _, by simp [min_eq_right hj.le, hj]⟩)
  let M (i : Fin m) (j : Fin n) : ℕ := if i.val < c j then 1 else 0
  have hcol (j : Fin n) : (∑ i : Fin m, M i j) = c j := by
    calc
      _ = (rowPrefix m (c j)).card := by simp [M, rowPrefix]
      _ = _ := by rw [card_prefix, min_eq_right (hc j)]
  refine balance r c hmono hmass M (fun i j => by dsimp [M]; split_ifs <;> simp) hcol ?_
  intro K hKm
  refine (hpref K hKm).trans_eq ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    min (c j) K = (rowPrefix m (min (c j) K)).card := by
      rw [card_prefix, min_eq_right ((min_le_right _ _).trans hKm)]
    _ = ∑ i ∈ rowPrefix m K, M i j := by
      simp only [M, ← Finset.sum_filter, rowPrefix, Finset.filter_filter]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega

end GaleRyserRealizationDag.ConjugateMajorizationImpliesRealizationWitness
