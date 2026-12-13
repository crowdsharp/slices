import MirskyErdosSzekeresDag.Specs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pigeonhole

open scoped Classical

namespace MirskyErdosSzekeresDag.ErdosSzekeresMonotoneSubsequenceWitness

-- The chain coloring is adapted from accepted CrowdSharp record #4983.
private theorem mirskyColor (n L : ℕ) (p : Fin n → Fin n → Bool)
    (hTrans : ∀ u v w, p u v = true → p v w = true → p u w = true)
    (hCap : ¬ ∃ f : Fin (L+1) → Fin n, ∀ i j, i < j → p (f i) (f j) = true) :
    ∃ col : Fin n → Fin L, ∀ u v, p u v=true → col u ≠ col v := by
  classical
  let Good (k : ℕ) (v : Fin n) : Prop :=
    ∃ f : Fin k → Fin n, (∀ i j, i<j → p (f i) (f j)=true) ∧ (∀ i, p (f i) v=true)
  have hAppend {k : ℕ} {u : Fin n} {f : Fin k → Fin n}
      (hChain : ∀ i j, i<j → p (f i) (f j)=true)
      (hPred : ∀ i, p (f i) u=true) :
      ∀ i j : Fin (k+1), i<j → p (Fin.snoc (α := fun _ => Fin n) f u i) (Fin.snoc (α := fun _ => Fin n) f u j)=true := by
    intro i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i',rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨j',rfl⟩ | rfl
      · simpa only [Fin.snoc_castSucc] using hChain i' j' (by simpa using hij)
      · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hPred i'
    · exact (not_lt_of_ge (Fin.le_last j) hij).elim
  have hNo (v : Fin n) : ¬ Good L v := by
    rintro ⟨f,hChain,hPred⟩
    exact hCap ⟨Fin.snoc (α := fun _ => Fin n) f v, hAppend hChain hPred⟩
  let pool (v : Fin n) := (Finset.range (L+1)).filter (fun k => Good k v)
  have hn (v : Fin n) : (pool v).Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  let rank (v : Fin n) := (pool v).max' (hn v)
  have hgood (v : Fin n) := (Finset.mem_filter.mp (Finset.max'_mem (pool v) (hn v))).2
  have hrank (v : Fin n) : rank v < L := by
    have hh := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem (pool v) (hn v))).1
    have hle : rank v ≤ L := by exact Nat.le_of_lt_succ hh
    by_contra! hn'
    have he : rank v = L := le_antisymm hle hn'
    exact hNo v (he ▸ hgood v)
  refine ⟨fun v => ⟨rank v, hrank v⟩, ?_⟩
  intro u v huv
  obtain ⟨f,hChain,hPred⟩ := hgood u
  have hNext : Good (rank u+1) v := by
    refine ⟨Fin.snoc (α := fun _ => Fin n) f u, hAppend hChain hPred, ?_⟩
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i',rfl⟩ | rfl
    · simpa only [Fin.snoc_castSucc] using hTrans (f i') u v (hPred i') huv
    · simpa only [Fin.snoc_last] using huv
  have hm : rank u+1 ∈ pool v :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_lt_succ (hrank u)),hNext⟩
  have hle : rank u+1 ≤ rank v := Finset.le_max' _ _ hm
  intro he
  have hh := congrArg Fin.val he
  change rank u = rank v at hh
  omega
theorem erdos_szekeres_mono_ok : MirskyErdosSzekeresDag.Specs.ErdosSzekeresMonotoneSubsequenceWitnessSpec := by
  intro r s a ha
  by_cases hI : ∃ f : Fin (r + 1) → Fin (r * s + 1), StrictMono f ∧ StrictMono (a ∘ f)
  · exact Or.inl hI
  by_cases hD : ∃ g : Fin (s + 1) → Fin (r * s + 1), StrictMono g ∧ StrictAnti (a ∘ g)
  · exact Or.inr hD
  let inc (i j : Fin (r * s + 1)) := decide (i < j ∧ a i < a j)
  let dec (i j : Fin (r * s + 1)) := decide (i < j ∧ a j < a i)
  have hiTrans (i j k) (hij : inc i j = true) (hjk : inc j k = true) : inc i k = true :=
    decide_eq_true ⟨(of_decide_eq_true hij).1.trans (of_decide_eq_true hjk).1,
      (of_decide_eq_true hij).2.trans (of_decide_eq_true hjk).2⟩
  have hdTrans (i j k) (hij : dec i j = true) (hjk : dec j k = true) : dec i k = true :=
    decide_eq_true ⟨(of_decide_eq_true hij).1.trans (of_decide_eq_true hjk).1,
      (of_decide_eq_true hjk).2.trans (of_decide_eq_true hij).2⟩
  have hni : ¬ ∃ c : Fin (r + 1) → Fin (r * s + 1),
      ∀ i j, i < j → inc (c i) (c j) = true := by
    rintro ⟨c, hc⟩
    exact hI ⟨c, fun _ _ h => (of_decide_eq_true (hc _ _ h)).1,
      fun _ _ h => (of_decide_eq_true (hc _ _ h)).2⟩
  have hnd : ¬ ∃ c : Fin (s + 1) → Fin (r * s + 1),
      ∀ i j, i < j → dec (c i) (c j) = true := by
    rintro ⟨c, hc⟩
    exact hD ⟨c, fun _ _ h => (of_decide_eq_true (hc _ _ h)).1,
      fun _ _ h => (of_decide_eq_true (hc _ _ h)).2⟩
  obtain ⟨ci, hci⟩ := mirskyColor (r * s + 1) r inc hiTrans hni
  obtain ⟨cd, hcd⟩ := mirskyColor (r * s + 1) s dec hdTrans hnd
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k => (ci k, cd k)) (by simp)
  have orderedCollision (u v : Fin (r * s + 1)) (huv : u < v)
      (h : (ci u, cd u) = (ci v, cd v)) : False := by
    rcases lt_or_gt_of_ne (ha.ne huv.ne) with hlt | hgt
    · exact hci u v (decide_eq_true ⟨huv, hlt⟩) (congrArg Prod.fst h)
    · exact hcd u v (decide_eq_true ⟨huv, hgt⟩) (congrArg Prod.snd h)
  rcases lt_or_gt_of_ne hij with h | h
  · exact (orderedCollision i j h he).elim
  · exact (orderedCollision j i h he.symm).elim

end MirskyErdosSzekeresDag.ErdosSzekeresMonotoneSubsequenceWitness
