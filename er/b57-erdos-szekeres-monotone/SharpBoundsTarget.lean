import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Nat.Find
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/b57-erdos-szekeres-monotone/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Erdős–Szekeres Monotone Subsequence Theorem:
    every sequence `f : Fin (a * b + 1) → ℝ` has a strictly increasing `(a+1)`-subsequence or
    a weakly decreasing `(b+1)`-subsequence (`C ≤ 1`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
    ∀ (f : Fin (a * b + 1) → ℝ),
      C * ((a * b : ℕ) : ℝ) + 1 ≤ ((a * b + 1 : ℕ) : ℝ) ∧
      ((∃ g : Fin (a + 1) → Fin (a * b + 1), StrictMono g ∧ StrictMono (f ∘ g)) ∨
       (∃ g : Fin (b + 1) → Fin (a * b + 1), StrictMono g ∧ Antitone (f ∘ g)))

private def EndsAt {N : ℕ} (R : Fin N → Fin N → Prop) (i : Fin N) (k : ℕ) : Prop :=
  ∃ l : List (Fin N), l.length = k ∧ l.Pairwise R ∧ l.getLast? = some i

private theorem singletonChain {N : ℕ} (R : Fin N → Fin N → Prop) (i : Fin N) :
    EndsAt R i 1 := ⟨[i], rfl, by simp, rfl⟩

private theorem appendChain {N : ℕ} {R : Fin N → Fin N → Prop} (transR : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    {i j : Fin N} {k : ℕ} (h : EndsAt R i k) (hij : R i j) :
    EndsAt R j (k + 1) := by
  obtain ⟨l,hlen,hpair,hlast⟩ := h
  refine ⟨l ++ [j], by simpa only [List.length_append, List.length_singleton, hlen],
    List.pairwise_append.mpr ⟨hpair, by simp, ?_⟩, by simp⟩
  intro x hx y hy
  simp only [List.mem_singleton] at hy
  subst y
  induction l using List.reverseRecOn with
  | nil => simp at hx
  | append_singleton l a ih =>
    have hai : a = i := by simpa using hlast
    subst a
    rcases List.mem_append.mp hx with hx | hx
    · exact transR ((List.pairwise_append.mp hpair).2.2 x hx i (by simp)) hij
    · simp only [List.mem_singleton] at hx
      rwa [hx]

private theorem getChain {N n k : ℕ} {i : Fin N} {R : Fin N → Fin N → Prop}
    (h : EndsAt R i k) (hn : n ≤ k) :
    ∃ g : Fin n → Fin N, ∀ ⦃x y : Fin n⦄, x < y → R (g x) (g y) := by
  obtain ⟨l,hlen,hs,_⟩ := h
  have hl : n ≤ l.length := hlen ▸ hn
  refine ⟨fun x => l.get ⟨x.val,x.isLt.trans_le hl⟩, ?_⟩
  intro x y hxy
  exact (List.pairwise_iff_get.mp hs) _ _ hxy

private theorem chainDichotomy {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (f : Fin (a * b + 1) → ℝ) :
    (∃ g : Fin (a + 1) → Fin (a * b + 1), StrictMono g ∧ StrictMono (f ∘ g)) ∨
    (∃ g : Fin (b + 1) → Fin (a * b + 1), StrictMono g ∧ Antitone (f ∘ g)) := by
  classical
  by_contra bad
  let U (i j : Fin (a * b + 1)) : Prop := i < j ∧ f i < f j
  let D (i j : Fin (a * b + 1)) : Prop := i < j ∧ f j ≤ f i
  have tU : ∀ ⦃i j k⦄, U i j → U j k → U i k := by
    intro i j k h g
    change i < k ∧ f i < f k
    exact ⟨h.1.trans g.1, h.2.trans g.2⟩
  have tD : ∀ ⦃i j k⦄, D i j → D j k → D i k := by
    intro i j k h g
    change i < k ∧ f k ≤ f i
    exact ⟨h.1.trans g.1, g.2.trans h.2⟩
  let u i := Nat.findGreatest (EndsAt U i) (a * b + 1)
  let d i := Nat.findGreatest (EndsAt D i) (a * b + 1)
  have uPos i : 1 ≤ u i := Nat.le_findGreatest (by omega : 1 ≤ a * b + 1) (singletonChain U i)
  have dPos i : 1 ≤ d i := Nat.le_findGreatest (by omega : 1 ≤ a * b + 1) (singletonChain D i)
  have uReal i : EndsAt U i (u i) :=
    Nat.findGreatest_spec (by omega : 1 ≤ a * b + 1) (singletonChain U i)
  have dReal i : EndsAt D i (d i) :=
    Nat.findGreatest_spec (by omega : 1 ≤ a * b + 1) (singletonChain D i)
  have uBound i : u i ≤ a := by
    by_contra! h
    obtain ⟨g,hg⟩ := getChain (uReal i) (show a + 1 ≤ u i by omega)
    exact bad (Or.inl ⟨g, fun _ _ h => (hg h).1, fun _ _ h => (hg h).2⟩)
  have dBound i : d i ≤ b := by
    by_contra! h
    obtain ⟨g,hg⟩ := getChain (dReal i) (show b + 1 ≤ d i by omega)
    refine bad (Or.inr ⟨g, fun _ _ h => (hg h).1, ?_⟩)
    intro x y hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · rfl
    · exact (hg hlt).2
  have ha' : a ≤ a * b := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left a hb
  have hb' : b ≤ a * b := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right b ha
  let lab (i : Fin (a * b + 1)) : Fin a × Fin b :=
    (⟨u i - 1, by have := uBound i; omega⟩, ⟨d i - 1, by have := dBound i; omega⟩)
  have hlt {i j : Fin (a * b + 1)} (hij : i < j) : lab i ≠ lab j := by
    intro he
    by_cases hup : f i < f j
    · have heq := congrArg (fun p : Fin a × Fin b => p.1.val) he
      change u i - 1 = u j - 1 at heq
      have hh : u i + 1 ≤ u j :=
        Nat.le_findGreatest (by have := uBound i; omega) (appendChain tU (uReal i) ⟨hij,hup⟩)
      have := uPos i
      omega
    · have heq := congrArg (fun p : Fin a × Fin b => p.2.val) he
      change d i - 1 = d j - 1 at heq
      have hh : d i + 1 ≤ d j :=
        Nat.le_findGreatest (by have := dBound i; omega) (appendChain tD (dReal i) ⟨hij,le_of_not_gt hup⟩)
      have := dPos i
      omega
  have hInj : Function.Injective lab := by
    intro i j h
    rcases lt_trichotomy i j with hh | rfl | hh
    · exact (hlt hh h).elim
    · rfl
    · exact (hlt hh h.symm).elim
  have hc := Fintype.card_le_of_injective lab hInj
  simp only [Fintype.card_fin, Fintype.card_prod] at hc
  omega

theorem target_bound : target_pred (1) := by
  intro a b ha hb f
  refine ⟨?_, chainDichotomy ha hb f⟩
  push_cast
  rw [one_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
