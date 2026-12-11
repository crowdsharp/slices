/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ErdosSzekeresMonotoneLen10Bound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ErdosSzekeresMonotoneLen10Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/erdos-szekeres-monotone-len10/ (exclude .lake/) -/

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Erdős–Szekeres Guaranteed Monotone Subsequence Length in 10 Distinct Integers (`erdos-szekeres-monotone-len10`):
    Exact monotone subsequence length C = 4 forced in every 10-term sequence of distinct integers. -/
def ErdosSzekeresMonotoneLen10Bound (C : ℝ) : Prop :=
  ∀ a : Fin 10 → ℤ, Function.Injective a →
    ∃ (k : ℕ) (f : Fin k → Fin 10),
      C ≤ (k : ℝ) ∧ StrictMono f ∧ (StrictMono (a ∘ f) ∨ StrictAnti (a ∘ f))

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

private theorem largeFiber (r s : ℕ) (col : Fin (r*s+1) → Fin r) :
    ∃ (c : Fin r) (S : Finset (Fin (r*s+1))), S.card=s+1 ∧ ∀ i∈S, col i=c := by
  classical
  let fiber (c : Fin r) := Finset.univ.filter (fun i => col i=c)
  by_contra! h
  have hbound (c : Fin r) : (fiber c).card ≤ s := by
    by_contra! hn
    obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq (show s+1 ≤ (fiber c).card by omega)
    obtain ⟨i,hi,hne⟩ := h c S hs
    exact hne (Finset.mem_filter.mp (hS hi)).2
  have hsum : r*s+1 = ∑ c : Fin r, (fiber c).card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := col)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simpa [fiber] using h
  have hle : (∑ c : Fin r, (fiber c).card) ≤ ∑ _c : Fin r, s :=
    Finset.sum_le_sum (fun c _ => hbound c)
  have hh : r*s+1 ≤ r*s := by rw [hsum]; simpa using hle
  omega

theorem target_bound : ErdosSzekeresMonotoneLen10Bound 4 := by
  intro a hInj
  let p (i j : Fin 10) : Bool := decide (i<j ∧ a i<a j)
  have hTrans (u v w : Fin 10) (huv : p u v=true) (hvw : p v w=true) : p u w=true := by
    have h₁ : u<v ∧ a u<a v := of_decide_eq_true huv
    have h₂ : v<w ∧ a v<a w := of_decide_eq_true hvw
    exact decide_eq_true ⟨h₁.1.trans h₂.1,h₁.2.trans h₂.2⟩
  by_cases h : ∃ f : Fin 4 → Fin 10, ∀ i j, i<j → p (f i) (f j)=true
  · obtain ⟨f,hf⟩ := h
    exact ⟨4,f,le_rfl,(fun _ _ hij => (of_decide_eq_true (hf _ _ hij) : _ ∧ _).1),
      Or.inl (fun _ _ hij => (of_decide_eq_true (hf _ _ hij) : _ ∧ _).2)⟩
  · obtain ⟨col,hcol⟩ := mirskyColor 10 3 p hTrans h
    obtain ⟨c,S,hS,hcolS⟩ := largeFiber 3 3 col
    let f := S.orderEmbOfFin hS
    refine ⟨4,f,le_rfl,f.strictMono,Or.inr ?_⟩
    intro i j hij
    have heq : col (f i)=col (f j) :=
      (hcolS (f i) (Finset.orderEmbOfFin_mem _ _ _)).trans
        (hcolS (f j) (Finset.orderEmbOfFin_mem _ _ _)).symm
    have hlt : f i < f j := f.strictMono hij
    have h' : ¬ a (f i) < a (f j) := fun hn => hcol _ _ (decide_eq_true ⟨hlt,hn⟩) heq
    exact lt_of_le_of_ne (le_of_not_gt h') (fun he => (ne_of_lt hlt) (hInj he).symm)

private def sharpSequence (i : Fin 10) : ℤ :=
  3 * ((i.val / 3 : ℕ) : ℤ) + 3 - ((i.val % 3 : ℕ) : ℤ)

theorem coefficient_ceiling (C : ℝ) (h : ErdosSzekeresMonotoneLen10Bound C) : C ≤ 4 := by
  have hinj : Function.Injective sharpSequence := by
    intro i j he
    apply Fin.ext
    dsimp [sharpSequence] at he
    omega
  obtain ⟨k, f, hk, hf, hmono | hanti⟩ := h sharpSequence hinj
  · let block (i : Fin k) : Fin 4 := ⟨(f i).val / 3, by have := (f i).isLt; omega⟩
    have hblock : StrictMono block := by
      intro i j hij
      have hpos := hf hij
      have ha := hmono hij
      change (f i).val < (f j).val at hpos
      change sharpSequence (f i) < sharpSequence (f j) at ha
      dsimp [sharpSequence] at ha
      change (f i).val / 3 < (f j).val / 3
      omega
    have hc := Fintype.card_le_of_injective block hblock.injective
    have hk4 : k ≤ 4 := by simpa using hc
    exact hk.trans (by exact_mod_cast hk4)
  · let offset (i : Fin k) : Fin 3 := ⟨(f i).val % 3, Nat.mod_lt _ (by decide)⟩
    have hoffset : StrictMono offset := by
      intro i j hij
      have hpos := hf hij
      have ha := hanti hij
      change (f i).val < (f j).val at hpos
      change sharpSequence (f j) < sharpSequence (f i) at ha
      dsimp [sharpSequence] at ha
      change (f i).val % 3 < (f j).val % 3
      omega
    have hc := Fintype.card_le_of_injective offset hoffset.injective
    have hk3 : k ≤ 3 := by simpa using hc
    exact hk.trans (by exact_mod_cast (show k ≤ 4 by omega))

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
