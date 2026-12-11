/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.PazMatrixWordLengthExponentBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : PazMatrixWordLengthExponentBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pa/paz-matrix-word-length-exponent/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Matrix-Algebra Generating Word-Length Growth Exponent (L(n) ≤ 2 · n^C) (`paz-matrix-word-length-exponent`):
    Growth exponent C in L(n) ≤ 2 · n^C bounding the word length of M_n(ℝ) over all generating sets. -/
def PazMatrixWordLengthExponentBound (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (n m L : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℝ),
    2 ≤ n → 2 * ((n : ℝ) ^ C) ≤ (L : ℝ) →
    (Submodule.span ℝ {M : Matrix (Fin n) (Fin n) ℝ |
      ∃ (k : ℕ) (w : Fin k → Fin m), M = (List.ofFn (fun t : Fin k => A (w t))).prod} = ⊤) →
    (Submodule.span ℝ {M : Matrix (Fin n) (Fin n) ℝ |
      ∃ (k : ℕ) (w : Fin k → Fin m), k ≤ L ∧
        M = (List.ofFn (fun t : Fin k => A (w t))).prod} = ⊤)

private def wordSpan {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  Submodule.span ℝ {M | ∃ w : List (Fin m), w.length ≤ k ∧ M = (w.map A).prod}

private theorem wordSpan_mono {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    Monotone (wordSpan A) := by
  intro k l hkl
  apply Submodule.span_mono
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,hw.trans hkl,rfl⟩

private theorem wordSpan_fin {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (L : ℕ) :
    wordSpan A L = Submodule.span ℝ {M | ∃ (k : ℕ) (w : Fin k → Fin m), k ≤ L ∧
      M = (List.ofFn (fun t : Fin k => A (w t))).prod} := by
  unfold wordSpan
  apply congrArg (Submodule.span ℝ)
  apply Set.ext
  intro M
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨w.length,w.get,hw,?_⟩
    change (w.map A).prod = (List.ofFn (A ∘ w.get)).prod
    rw [← List.map_ofFn,List.ofFn_get]
  · rintro ⟨k,w,hk,rfl⟩
    exact ⟨List.ofFn w, by simpa, by simp only [List.map_ofFn,Function.comp_def]⟩

private theorem stable_spans {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (hstop : wordSpan A k = wordSpan A (k+1))
    (hgen : Submodule.span ℝ {M : Matrix (Fin n) (Fin n) ℝ |
      ∃ (k : ℕ) (w : Fin k → Fin m), M = (List.ofFn (fun t : Fin k => A (w t))).prod} = ⊤) :
    wordSpan A k = ⊤ := by
  have mul_mem (i : Fin m) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M ∈ wordSpan A k) :
      M * A i ∈ wordSpan A k := by
    exact Submodule.span_induction (p := fun X _ => X * A i ∈ wordSpan A k)
      (fun X h => by
        obtain ⟨w,hw,rfl⟩ := h
        rw [hstop]
        apply Submodule.subset_span
        exact ⟨w ++ [i],by simpa using Nat.succ_le_succ hw,by simp⟩)
      (by simp)
      (fun X Y _ _ hX hY => by simpa [Matrix.add_mul] using (wordSpan A k).add_mem hX hY)
      (fun a X _ hX => by simpa [Matrix.smul_mul] using (wordSpan A k).smul_mem a hX)
      hM
  have allWords (w : List (Fin m)) : (w.map A).prod ∈ wordSpan A k := by
    induction w using List.reverseRecOn with
    | nil => exact Submodule.subset_span ⟨[],by simp,by simp⟩
    | append_singleton w i ih => simpa using mul_mem i _ ih
  apply top_unique
  rw [← hgen,Submodule.span_le]
  rintro _ ⟨l,w,rfl⟩
  change (List.ofFn (fun t : Fin l => A (w t))).prod ∈ wordSpan A k
  simpa only [List.map_ofFn,Function.comp_def] using allWords (List.ofFn w)

private theorem dimension_ceiling (n m : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (hn : 1 ≤ n)
    (hgen : Submodule.span ℝ {M : Matrix (Fin n) (Fin n) ℝ |
      ∃ (k : ℕ) (w : Fin k → Fin m), M = (List.ofFn (fun t : Fin k => A (w t))).prod} = ⊤) :
    wordSpan A (n^2-1) = ⊤ := by
  let d := n^2-1
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ wordSpan A 0 :=
    Submodule.subset_span ⟨[],by simp,by simp⟩
  have hn1 : (1 : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := by
    intro he
    let i : Fin n := ⟨0,by omega⟩
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) he
    simp at h
  have h0 : 1 ≤ Module.finrank ℝ (wordSpan A 0) := by
    by_contra! h
    have he := Submodule.finrank_eq_zero.mp (show Module.finrank ℝ (wordSpan A 0) = 0 by omega)
    rw [he,Submodule.mem_bot] at h1
    exact hn1 h1
  change wordSpan A d = ⊤
  by_contra htop
  have strict (k : ℕ) (hk : k ≤ d) : wordSpan A k < wordSpan A (k+1) := by
    apply lt_of_le_of_ne (wordSpan_mono A (Nat.le_succ _))
    intro he
    have hW := stable_spans A k he hgen
    have hL := wordSpan_mono A hk
    rw [hW] at hL
    exact htop (top_unique hL)
  have count (k : ℕ) (hk : k ≤ d) : k+1 ≤ Module.finrank ℝ (wordSpan A k) := by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have h := Submodule.finrank_lt_finrank_of_lt (strict k (by omega))
      have hh := ih (by omega)
      omega
  have h := count d le_rfl
  have hh := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
    (show wordSpan A d ≤ ⊤ from le_top) htop)
  have hdim : Module.finrank ℝ (Matrix (Fin n) (Fin n) ℝ) = n^2 := by
    simp [Module.finrank_matrix,pow_two]
  have hh' : Module.finrank ℝ (wordSpan A d) < n^2 := by
    simpa only [finrank_top,hdim] using hh
  have hp : 0 < n^2 := Nat.pow_pos (by omega)
  have hsize : d+1 = n^2 := by dsimp [d]; omega
  exact (not_lt_of_ge (hsize ▸ h)) hh'

theorem target_bound : PazMatrixWordLengthExponentBound 2 := by
  refine ⟨by norm_num,?_⟩
  intro n m L A hn hL hgen
  rw [Real.rpow_two] at hL
  have hN : 2 * n^2 ≤ L := by exact_mod_cast hL
  have hW := dimension_ceiling n m A (by omega) hgen
  rw [← wordSpan_fin]
  apply top_unique
  rw [← hW]
  exact wordSpan_mono A (by omega)

#print axioms target_bound

end SharpBounds
