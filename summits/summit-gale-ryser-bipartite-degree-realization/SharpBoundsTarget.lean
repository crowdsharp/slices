import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Sort

/- @donor: gale-ryser-binary-matrix-transfer | Realizes arbitrary finite bipartite degree sequences by converting prefix majorization into deficit-decreasing transfers. -/
section CrowdSharpDonor
namespace CrowdSharpGaleRyser
open Finset
open scoped BigOperators

private def initial {m : ℕ} (K : ℕ) : Finset (Fin m) :=
  univ.filter (fun i => i.val < K)

def prefixSum {m : ℕ} (f : Fin m → ℕ) (K : ℕ) : ℕ :=
  ∑ i ∈ initial K, f i

def rowSum {m n : ℕ} (M : Fin m → Fin n → ℕ) (i : Fin m) : ℕ :=
  ∑ j, M i j

def colSum {m n : ℕ} (M : Fin m → Fin n → ℕ) (j : Fin n) : ℕ :=
  ∑ i, M i j

def Binary {m n : ℕ} (M : Fin m → Fin n → ℕ) : Prop :=
  ∀ i j, M i j = 0 ∨ M i j = 1

private theorem mem_initial {m K : ℕ} {i : Fin m} :
    i ∈ initial K ↔ i.val < K := by simp only [initial, mem_filter, mem_univ, true_and]

private theorem initial_card {m K : ℕ} (hK : K ≤ m) : (initial (m := m) K).card = K := by
  have hcard : (univ : Finset (Fin K)).card = (initial (m := m) K).card := by
    apply card_bij (fun i _ => Fin.castLE hK i)
    · intro i _
      exact mem_initial.mpr i.isLt
    · intro i _ j _ h
      exact Fin.ext (congrArg (fun x : Fin m => x.val) h)
    · intro j hj
      exact ⟨⟨j.val, mem_initial.mp hj⟩, mem_univ _, Fin.ext rfl⟩
  rw [card_univ, Fintype.card_fin] at hcard
  exact hcard.symm

private theorem initial_full (m : ℕ) : initial (m := m) m = univ := by
  ext i
  simp only [mem_initial, mem_univ, i.isLt]

private theorem row_col_total {m n : ℕ} (M : Fin m → Fin n → ℕ) :
    (∑ i, rowSum M i) = ∑ j, colSum M j := sum_comm

private theorem easy_cut {m n : ℕ} {M : Fin m → Fin n → ℕ} (hM : Binary M)
    (S : Finset (Fin m)) :
    (∑ i ∈ S, rowSum M i) ≤ ∑ j, min (colSum M j) S.card := by
  unfold rowSum colSum
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  apply le_min
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.zero_le _)
  · calc
      _ ≤ ∑ _i ∈ S, (1:ℕ) := sum_le_sum (fun i _ => by rcases hM i j with h|h <;> simp only [h, zero_le, le_refl])
      _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.mul_one] <;> rfl

private theorem sum_edit {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℕ) (a : α)
    (ha : a ∈ s) (u v : ℕ) (hit : g a + u = f a + v)
    (hsame : ∀ b, b ≠ a → g b = f b) :
    (∑ b ∈ s, g b) + u = (∑ b ∈ s, f b) + v := by
  have he : (∑ b ∈ s.erase a, g b) = ∑ b ∈ s.erase a, f b :=
    sum_congr rfl (fun b hb => hsame b (mem_erase.mp hb).1)
  rw [← sum_erase_add _ g ha, ← sum_erase_add _ f ha, he, Nat.add_assoc, Nat.add_assoc, hit]

private theorem sum_transfer {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℕ)
    (i j : α) (h : ∀ a, g a + (if a = i then 1 else 0) = f a + (if a = j then 1 else 0)) :
    (∑ a ∈ s, g a) + (if i ∈ s then 1 else 0) =
      (∑ a ∈ s, f a) + (if j ∈ s then 1 else 0) := by
  have hs : (∑ a ∈ s, (g a + (if a = i then 1 else 0))) =
      ∑ a ∈ s, (f a + (if a = j then 1 else 0)) := sum_congr rfl (fun a _ => h a)
  simpa only [sum_add_distrib, sum_ite_eq', sum_ite_eq, ite_true, ite_false] using hs

private theorem transfer {m n : ℕ} {M : Fin m → Fin n → ℕ} (hM : Binary M)
    {i j : Fin m} (hij : i ≠ j) (hd : rowSum M j < rowSum M i) :
    ∃ M' : Fin m → Fin n → ℕ, Binary M' ∧
      (∀ b, colSum M' b = colSum M b) ∧
      (∀ a, rowSum M' a + (if a = i then 1 else 0) = rowSum M a + (if a = j then 1 else 0)) := by
  classical
  have hex : ∃ b, M i b = 1 ∧ M j b = 0 := by
    by_contra! h
    have hle (b : Fin n) : M i b ≤ M j b := by
      rcases hM i b with h₀ | h₁
      · rw [h₀]; exact Nat.zero_le _
      · rcases hM j b with h₀ | h'₁
        · exact (h b h₁ h₀).elim
        · omega
    exact hd.not_ge (sum_le_sum fun b _ => hle b)
  obtain ⟨b, hi, hj⟩ := hex
  let M' (a : Fin m) (t : Fin n) : ℕ :=
    if t = b ∧ a = i then 0 else if t = b ∧ a = j then 1 else M a t
  have hfind (a : Fin m) : M' a b + (if a = i then 1 else 0) =
      M a b + (if a = j then 1 else 0) := by
    by_cases ai : a = i
    · subst a
      simp only [M', true_and, ite_true, ite_eq_right hij, hi, Nat.zero_add, Nat.add_zero]
    · by_cases aj : a = j
      · subst a
        simp only [M', true_and, ai, ite_false, ite_true, hj, Nat.add_zero, Nat.zero_add]
      · simp only [M', true_and, ai, aj, ite_false, Nat.add_zero]
  refine ⟨M', ?_, ?_, ?_⟩
  · intro a t
    unfold M'
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr rfl
      · exact hM _ _
  · intro t
    by_cases ht : t = b
    · subst t
      have he := sum_transfer univ (fun a => M a b) (fun a => M' a b) i j hfind
      simp only [mem_univ, ite_true] at he
      exact Nat.add_right_cancel he
    · unfold colSum
      exact sum_congr rfl fun a _ => by simp only [M', ht, false_and, ite_false]
  · intro a
    exact sum_edit univ (M a) (M' a) b (mem_univ _) _ _ (hfind a)
      (fun t ht => by simp only [M', ht, false_and, ite_false])

private def ferrers {m n : ℕ} (c : Fin n → ℕ) (i : Fin m) (j : Fin n) : ℕ :=
  if i.val < c j then 1 else 0

private theorem ferrers_prefix {m n : ℕ} (c : Fin n → ℕ) {K : ℕ} (hK : K ≤ m) :
    prefixSum (rowSum (ferrers c : Fin m → Fin n → ℕ)) K = ∑ j, min (c j) K := by
  unfold prefixSum rowSum
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  unfold ferrers
  rw [← sum_filter]
  have h : (initial (m := m) K).filter (fun i => i.val < c j) = initial (min (c j) K) := by
    ext i
    simp only [mem_filter, mem_initial, lt_min_iff]
    exact and_comm
  rw [h, sum_const, initial_card ((min_le_right _ _).trans hK), nsmul_eq_mul, Nat.mul_one]
  rfl

private theorem ferrers_cols {m n : ℕ} (c : Fin n → ℕ) (hc : ∀ j, c j ≤ m) :
    ∀ j, colSum (ferrers c : Fin m → Fin n → ℕ) j = c j := by
  intro j
  unfold colSum ferrers
  rw [← sum_filter, sum_const]
  exact (by rw [nsmul_eq_mul, Nat.mul_one]; exact initial_card (hc j))

private theorem locate_deficit {m : ℕ} (r d : Fin m → ℕ)
    (hP : ∀ K ≤ m, prefixSum r K ≤ prefixSum d K)
    (hbad : ∃ j, d j < r j) :
    ∃ i j, i < j ∧ r i < d i ∧ d j < r j ∧ (∀ a < j, r a ≤ d a) := by
  classical
  let J : Finset (Fin m) := univ.filter (fun j => d j < r j)
  obtain ⟨j₀, hj₀⟩ := hbad
  have hJ : J.Nonempty := ⟨j₀, mem_filter.mpr ⟨mem_univ _, hj₀⟩⟩
  let j := J.min' hJ
  have hj := (mem_filter.mp (min'_mem J hJ)).2
  have hbefore (a : Fin m) (ha : a < j) : r a ≤ d a := by
    by_contra! hd
    exact ha.not_ge (min'_le J a (mem_filter.mpr ⟨mem_univ _, hd⟩))
  have hi : ∃ i < j, r i < d i := by
    by_contra! h
    let S := initial (m := m) (j.val + 1)
    have hjS : j ∈ S := mem_initial.mpr (by omega)
    have hle (a : Fin m) (ha : a ∈ S) : d a ≤ r a := by
      have hm : a.val < j.val + 1 := mem_initial.mp ha
      by_cases hEq : a = j
      · subst a; exact hj.le
      · have hlt : a < j := by
          have hv : a.val ≠ j.val := fun hh => hEq (Fin.ext hh)
          exact show a.val < j.val by omega
        exact h a hlt
    have hlt : prefixSum d (j.val+1) < prefixSum r (j.val+1) :=
      sum_lt_sum hle ⟨j, hjS, hj⟩
    exact hlt.not_ge (hP _ j.isLt)
  obtain ⟨i, hij, hi⟩ := hi
  exact ⟨i, j, hij, hi, hj, hbefore⟩

private theorem prefix_after_transfer {m : ℕ} {r d e : Fin m → ℕ} {i j : Fin m}
    (hP : ∀ K ≤ m, prefixSum r K ≤ prefixSum d K)
    (hi : r i < d i) (hbefore : ∀ a < j, r a ≤ d a)
    (he : ∀ a, e a + (if a = i then 1 else 0) = d a + (if a = j then 1 else 0)) :
    ∀ K ≤ m, prefixSum r K ≤ prefixSum e K := by
  intro K hK
  have H := sum_transfer (initial K) d e i j he
  change prefixSum e K + (if i ∈ initial K then 1 else 0) =
    prefixSum d K + (if j ∈ initial K then 1 else 0) at H
  have hp := hP K hK
  by_cases hiK : i ∈ initial K
  · by_cases hjK : j ∈ initial K
    · simp only [hiK, hjK, ite_true] at H
      omega
    · have hs : prefixSum r K < prefixSum d K := by
        apply sum_lt_sum _ ⟨i, hiK, hi⟩
        intro a ha
        apply hbefore
        change a.val < j.val
        have h1 := mem_initial.mp ha
        have h2 : ¬j.val < K := fun hh => hjK (mem_initial.mpr hh)
        omega
      simp only [hiK, hjK, ite_true, ite_false, Nat.add_zero] at H
      omega
  · simp only [hiK, ite_false, Nat.add_zero] at H
    omega

theorem realizes_of_prefix {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) (hr : Antitone r)
    (hTotal : (∑ i, r i) = ∑ j, c j)
    (hP : ∀ K ≤ m, prefixSum r K ≤ ∑ j, min (c j) K) :
    ∃ M : Fin m → Fin n → ℕ, Binary M ∧
      (∀ i, rowSum M i = r i) ∧ (∀ j, colSum M j = c j) := by
  classical
  have hc (j : Fin n) : c j ≤ m := by
    by_contra! h
    have hlt : (∑ t : Fin n, min (c t) m) < ∑ t, c t :=
      sum_lt_sum (fun t _ => min_le_left _ _) ⟨j, mem_univ _, (min_le_right _ _).trans_lt h⟩
    have hp := hP m le_rfl
    rw [prefixSum, initial_full, hTotal] at hp
    exact hlt.not_ge hp
  let feasible (q : ℕ) : Prop :=
    ∃ M : Fin m → Fin n → ℕ, Binary M ∧
      (∀ j, colSum M j = c j) ∧
      (∀ K ≤ m, prefixSum r K ≤ prefixSum (rowSum M) K) ∧
      q = ∑ i, (r i - rowSum M i)
  have hf : ∃ q, feasible q := by
    refine ⟨_, ferrers c, fun i j => ?_, ferrers_cols c hc, ?_, rfl⟩
    · unfold ferrers
      split <;> simp only [true_or, or_true]
    · intro K hK
      rw [ferrers_prefix c hK]
      exact hP K hK
  obtain ⟨M, hM, hcol, hpref, hq⟩ := Nat.find_spec hf
  have hRowTotal : (∑ i, rowSum M i) = ∑ i, r i := by
    rw [row_col_total, hTotal]
    exact sum_congr rfl fun j _ => hcol j
  by_cases hbad : ∃ j, rowSum M j < r j
  · obtain ⟨i, j, hij, hi, hj, hbefore⟩ := locate_deficit r (rowSum M) hpref hbad
    have hlarge : rowSum M j < rowSum M i := (hj.trans_le (hr hij.le)).trans hi
    obtain ⟨M', hM', hcol', he⟩ := transfer hM hij.ne hlarge
    have hFeas : feasible (∑ a, (r a - rowSum M' a)) :=
      ⟨M', hM', fun b => (hcol' b).trans (hcol b),
        prefix_after_transfer hpref hi hbefore he, rfl⟩
    have hdiff (a : Fin m) :
        (r a - rowSum M' a) + (if a = j then 1 else 0) = r a - rowSum M a := by
      have ha := he a
      by_cases hAj : a = j
      · subst a
        simp only [hij.ne', ite_false, ite_true, Nat.add_zero] at ha ⊢
        omega
      · by_cases hAi : a = i
        · subst a
          simp only [hij.ne, ite_false, ite_true, Nat.add_zero] at ha ⊢
          omega
        · simp only [hAi, hAj, ite_false, Nat.add_zero] at ha ⊢
          rw [ha]
    have hsum := sum_edit univ (fun a => r a - rowSum M a)
      (fun a => r a - rowSum M' a) j (mem_univ _) 1 0
      (by simpa only [ite_true, Nat.add_zero] using hdiff j)
      (fun a ha => by simpa only [ha, ite_false, Nat.add_zero] using hdiff a)
    have hmin := Nat.find_min' hf hFeas
    omega
  · refine ⟨M, hM, fun i => ?_, hcol⟩
    have hle (a : Fin m) : r a ≤ rowSum M a :=
      Nat.le_of_not_gt (fun h => hbad ⟨a, h⟩)
    exact (hle i).antisymm' (by
      by_contra! hh
      have hs := sum_lt_sum (fun a (_ : a ∈ univ) => hle a) ⟨i, mem_univ _, hh⟩
      omega)

theorem realizes_iff {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) (hr : Antitone r) :
    (∃ M : Fin m → Fin n → ℕ, Binary M ∧ (∀ i, rowSum M i = r i) ∧
      (∀ j, colSum M j = c j)) ↔
    ((∑ i, r i) = ∑ j, c j) ∧ (∀ K ≤ m, prefixSum r K ≤ ∑ j, min (c j) K) := by
  constructor
  · rintro ⟨M, hM, hrow, hcol⟩
    refine ⟨?_, fun K hK => ?_⟩
    · simpa only [hrow, hcol] using row_col_total M
    · simpa only [prefixSum, hrow, hcol, initial_card hK] using easy_cut hM (initial K)
  · rintro ⟨hT, hP⟩
    exact realizes_of_prefix r c hr hT hP

example : ∃ M : Fin 2 → Fin 2 → ℕ, Binary M ∧ (∀ i, rowSum M i = 1) ∧
    (∀ j, colSum M j = 1) :=
  realizes_of_prefix (fun _ => 1) (fun _ => 1) (fun _ _ _ => le_rfl)
    (by decide) (fun K hK => by
      have h : K = 0 ∨ K = 1 ∨ K = 2 := by omega
      rcases h with rfl | rfl | rfl <;> decide +kernel)

end CrowdSharpGaleRyser
end CrowdSharpDonor
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-gale-ryser-bipartite-degree-realization/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Gale–Ryser Bipartite Degree-Sequence Conjugate Majorization Theorem (`summit-gale-ryser-bipartite-degree-realization`):
    Nonnegative integer vectors r = (r₁ ≥ ⋯ ≥ r_m) and c = (c₁, …, c_n) with ∑ r_i = ∑ c_j are the row and column sums of a binary matrix M ∈ {0, 1}^{m × n} iff r is majorized by the Ferrers conjugate c* (c*_k = #{j : c_j ≥ k})!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). -/
def target_conjecture : Prop :=
  ∀ (m n : ℕ) (r : Fin m → ℕ) (c : Fin n → ℕ),
    (∀ i₁ i₂ : Fin m, i₁ ≤ i₂ → r i₂ ≤ r i₁) →
    ((∃ M : Fin m → Fin n → ℕ,
      (∀ i : Fin m, ∀ j : Fin n, M i j = 0 ∨ M i j = 1) ∧
      (∀ i : Fin m, ∑ j : Fin n, M i j = r i) ∧
      (∀ j : Fin n, ∑ i : Fin m, M i j = c j)) ↔
     ((∑ i : Fin m, r i = ∑ j : Fin n, c j) ∧
      (∀ K : ℕ, K ≤ m →
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < K), r i) ≤
        (∑ j : Fin n, min (c j) K))))

theorem target_theorem : target_conjecture := by
  intro m n r c hr
  exact CrowdSharpGaleRyser.realizes_iff r c (fun i j h => hr i j h)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
