/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.PosetMirskyDualityRatioBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : PosetMirskyDualityRatioBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/po/poset-mirsky-duality-ratio/ (exclude .lake/) -/

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Mirsky Chain-to-Antichain-Cover Exact Duality Ratio (`poset-mirsky-duality-ratio`):
    Exact min-max duality constant C = 1 in Mirsky's poset theorem. -/
def PosetMirskyDualityRatioBound (C : ℝ) : Prop :=
  ∀ (n L : ℕ) (ltP : Fin n → Fin n → Bool),
    1 ≤ L →
    (∀ u : Fin n, ltP u u = false) →
    (∀ u v w : Fin n, ltP u v = true → ltP v w = true → ltP u w = true) →
    (¬ ∃ c : Fin (L + 1) → Fin n, ∀ i j : Fin (L + 1), i < j → ltP (c i) (c j) = true) →
    ∃ (K : ℕ) (col : Fin n → Fin K), (K : ℝ) ≤ C * (L : ℝ) ∧ ∀ u v : Fin n, ltP u v = true → col u ≠ col v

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

theorem target_bound : PosetMirskyDualityRatioBound 1 := by
  intro n L p _ _ hTrans hCap
  obtain ⟨col,hcol⟩ := mirskyColor n L p hTrans hCap
  exact ⟨L,col,by simp,hcol⟩

theorem coefficient_floor (C : ℝ) (h : PosetMirskyDualityRatioBound C) : 1 ≤ C := by
  let p : Fin 1 → Fin 1 → Bool := fun _ _ => false
  have hc : ¬ ∃ f : Fin (1+1) → Fin 1, ∀ i j, i<j → p (f i) (f j)=true := by
    rintro ⟨f,hf⟩
    simpa [p] using hf 0 1 (by decide)
  obtain ⟨K,col,hK,_⟩ := h 1 1 p (by decide) (by simp [p]) (by simp [p]) hc
  have hk : 0 < K := (Nat.zero_le _).trans_lt (col 0).isLt
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  exact hk'.trans (by simpa only [Nat.cast_one,mul_one] using hK)

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
