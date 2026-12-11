/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-mirsky-poset-antichain-duality`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-mirsky-poset-antichain-duality/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Push
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Grand Problem Specification — Mirsky's Poset Chain-Antichain Duality & Erdős–Szekeres Monotone Subsequence Theorem (`summit-mirsky-poset-antichain-duality`):
    Decomposed into longest-ending-chain height antichain coloring + pigeonhole product: min antichain cover = max chain size, forcing (r+1)-inc or (s+1)-dec in rs+1.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-mirsky-poset-antichain-duality/`. -/
def target_conjecture : Prop :=
  (∀ (n L : ℕ) (ltP : Fin n → Fin n → Bool),
    (∀ u : Fin n, ltP u u = false) →
    (∀ u v w : Fin n, ltP u v = true → ltP v w = true → ltP u w = true) →
    (¬ ∃ c : Fin (L + 1) → Fin n, ∀ i j : Fin (L + 1), i < j → ltP (c i) (c j) = true) →
    ∃ col : Fin n → Fin L, ∀ u v : Fin n, ltP u v = true → col u ≠ col v) ∧
  (∀ (r s : ℕ) (a : Fin (r * s + 1) → ℤ),
    Function.Injective a →
    (∃ f : Fin (r + 1) → Fin (r * s + 1), StrictMono f ∧ StrictMono (a ∘ f)) ∨
    (∃ g : Fin (s + 1) → Fin (r * s + 1), StrictMono g ∧ StrictAnti (a ∘ g)))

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

private def erdosSzekeresRealSpec : Prop :=
  ∀ (a b : ℕ) (x : Fin (a * b + 1) → ℝ),
    (∃ (f : Fin (a + 1) → Fin (a * b + 1)),
      StrictMono f ∧ ∀ i j : Fin (a + 1), i ≤ j → x (f i) ≤ x (f j)) ∨
    (∃ (g : Fin (b + 1) → Fin (a * b + 1)),
      StrictMono g ∧ ∀ i j : Fin (b + 1), i < j → x (g j) < x (g i))

private theorem snoc_relation {α : Type} {m : ℕ} (R : α → α → Prop)
    (f : Fin m → α) (y : α) (h : ∀ a b, a < b → R (f a) (f b))
    (hy : ∀ a, R (f a) y) :
    ∀ a b : Fin (m+1), a < b → R (Fin.snoc (α := fun _ => α) f y a) (Fin.snoc (α := fun _ => α) f y b) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last => exact (not_lt_of_ge (Fin.le_last b) hab).elim
  | cast a =>
    induction b using Fin.lastCases with
    | last => simpa using hy a
    | cast b => simpa using h a b (by simpa using hab)

private def endingChain {N : ℕ} (R : Fin N → Fin N → Prop) (i : Fin N) (d : ℕ) : Prop :=
  ∃ f : Fin (d+1) → Fin N, StrictMono f ∧
    (∀ a b, a < b → R (f a) (f b)) ∧ f (Fin.last d)=i

private theorem ending_zero {N : ℕ} (R : Fin N → Fin N → Prop) (i : Fin N) :
    endingChain R i 0 :=
    by
    have H (a b : Fin (0+1)) (hab : a < b) : False := by
      have hb := b.isLt
      change a.val < b.val at hab
      omega
    exact ⟨fun _ => i, fun a b hab => (H a b hab).elim,
      fun a b hab => (H a b hab).elim,rfl⟩

private theorem ending_extend {N d : ℕ} (R : Fin N → Fin N → Prop) (hR : ∀ {a b c}, R a b → R b c → R a c)
    {i j : Fin N} (hij : i<j) (hr : R i j) (h : endingChain R i d) :
    endingChain R j (d+1) := by
  obtain ⟨f,hf,hrel,hi⟩ := h
  have hindex (a : Fin (d+1)) : f a < j := by
    have hh := hf.monotone (Fin.le_last a)
    rw [hi] at hh
    exact hh.trans_lt hij
  have hRv (a : Fin (d+1)) : R (f a) j := by
    rcases lt_or_eq_of_le (Fin.le_last a) with ha | rfl
    · exact hR (by simpa only [hi] using hrel a (Fin.last d) ha) hr
    · rw [hi]
      exact hr
  exact ⟨Fin.snoc f j,(fun a b hab => snoc_relation (· < ·) f j (fun _ _ h => hf h) hindex a b hab),
    snoc_relation R f j hrel hRv, by simp⟩

private theorem erdosSzekeresReal : erdosSzekeresRealSpec := by
  intro a b x
  classical
  by_contra! h
  let P := fun i j : Fin (a*b+1) => x i ≤ x j
  let Q := fun i j : Fin (a*b+1) => x j < x i
  have ha (i : Fin (a*b+1)) : ¬ endingChain P i a := by
    rintro ⟨f,hf,hr,_⟩
    obtain ⟨u,v,huv,hbad⟩ := h.1 f hf
    rcases lt_or_eq_of_le huv with hn | rfl
    · exact hbad.not_ge (hr u v hn)
    · exact (lt_irrefl _ hbad)
  have hb (i : Fin (a*b+1)) : ¬ endingChain Q i b := by
    rintro ⟨f,hf,hr,_⟩
    obtain ⟨u,v,huv,hbad⟩ := h.2 f hf
    exact (hr u v huv).not_ge hbad
  let U := fun i => Nat.findGreatest (endingChain P i) a
  let V := fun i => Nat.findGreatest (endingChain Q i) b
  have hU (i : Fin (a*b+1)) : endingChain P i (U i) :=
    Nat.findGreatest_spec (Nat.zero_le a) (ending_zero P i)
  have hV (i : Fin (a*b+1)) : endingChain Q i (V i) :=
    Nat.findGreatest_spec (Nat.zero_le b) (ending_zero Q i)
  have hUa (i : Fin (a*b+1)) : U i < a :=
    lt_of_le_of_ne (Nat.findGreatest_le _) (fun he => ha i (by simpa only [he] using hU i))
  have hVb (i : Fin (a*b+1)) : V i < b :=
    lt_of_le_of_ne (Nat.findGreatest_le _) (fun he => hb i (by simpa only [he] using hV i))
  let F : Fin (a*b+1) → Fin a × Fin b := fun i => (⟨U i,hUa i⟩, ⟨V i,hVb i⟩)
  have hinj : Function.Injective F := by
    have hne (i j : Fin (a*b+1)) (hij : i<j) : F i ≠ F j := by
      intro he
      by_cases hval : x i ≤ x j
      · have hp := ending_extend P (fun hab hbc => le_trans hab hbc) hij hval (hU i)
        have ht : U i+1 ≤ U j := Nat.le_findGreatest (by have := hUa i; omega) hp
        have he' : U i = U j := congrArg (fun p : Fin a × Fin b => p.1.val) he
        omega
      · have hp := ending_extend Q (fun h₁ h₂ => lt_trans h₂ h₁)
          hij (lt_of_not_ge hval) (hV i)
        have ht : V i+1 ≤ V j := Nat.le_findGreatest (by have := hVb i; omega) hp
        have he' : V i = V j := congrArg (fun p : Fin a × Fin b => p.2.val) he
        omega
    intro i j he
    rcases lt_trichotomy i j with hij | h | hij
    · exact (hne i j hij he).elim
    · exact h
    · exact (hne j i hij he.symm).elim
  have hd := Fintype.card_le_of_injective F hinj
  simp only [Fintype.card_prod, Fintype.card_fin] at hd
  omega

theorem target_theorem : target_conjecture := by
  constructor
  · intro n L p hIrr htrans hcap
    exact mirskyColor n L p htrans hcap
  · intro r s a ha
    rcases erdosSzekeresReal r s (fun i => (a i : ℝ)) with h | h
    · obtain ⟨f, hf, hmon⟩ := h
      exact Or.inl ⟨f, hf, fun i j hij => by
        have hp : a (f i) ≤ a (f j) := by exact_mod_cast hmon i j hij.le
        exact lt_of_le_of_ne hp (fun he => hij.ne (hf.injective (ha he)))⟩
    · obtain ⟨g, hg, hanti⟩ := h
      exact Or.inr ⟨g, hg, fun i j hij => by exact_mod_cast hanti i j hij⟩

#print axioms target_theorem

end SharpBounds
