import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_freiman_3k_minus_3_sharpness_witness/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Freiman 3k − 4 Sharpness Witness: A = {0, 1, …, k − 2} ∪ {M} Has |A + A| = 3k − 3 and Arbitrarily Large AP Span M + 1 (`lemma-freiman-3k-minus-3-sharpness-witness`): Demonstrates why 3k − 4 is the exact sharp ceiling in Freiman's theorem: at |A + A| = 3k − 3, {0, 1, …, k − 2, M} has gcd 1 yet requires an AP of unbounded length M + 1! -/
def lemma_freiman_3k_minus_3_sharpness_witness_spec : Prop :=
  ∀ (k M : ℕ), 3 ≤ k → 2 * k ≤ M →
    let A : Finset ℤ := insert (M : ℤ) ((Finset.range (k - 1)).image (fun i : ℕ => (i : ℤ)))
    A.card = k ∧ ((A.product A).image (fun p => p.1 + p.2)).card = 3 * k - 3

theorem target_lemma : lemma_freiman_3k_minus_3_sharpness_witness_spec := by
  intro k M hk hM A
  let u : ℤ := (k : ℤ) - 2
  let m : ℤ := M
  let S := Finset.Icc (0 : ℤ) u
  have hu : 0 ≤ u := by dsimp only [u]; omega
  have hm : 2 * u < m := by dsimp only [u, m]; omega
  have hm₁ : m + u < 2 * m := by omega
  have hbase : ((Finset.range (k - 1)).image (fun i : ℕ => (i : ℤ))) = S := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      have hi' := Finset.mem_range.mp hi
      apply Finset.mem_Icc.mpr
      dsimp only [u]
      omega
    · intro hv
      obtain ⟨hnon, hle⟩ := Finset.mem_Icc.mp hv
      have he : (v.toNat : ℤ) = v := Int.toNat_of_nonneg hnon
      exact Finset.mem_image.mpr ⟨v.toNat, Finset.mem_range.mpr (by dsimp only [u] at hle; omega), he⟩
  have hA : A = insert m S := by
    change insert m _ = _
    rw [hbase]
  have hmnot : m ∉ S := fun hm' => by have := (Finset.mem_Icc.mp hm').2; omega
  have hs : S.card = k - 1 := by
    dsimp only [S, u]
    rw [Int.card_Icc]
    omega
  constructor
  · rw [hA, Finset.card_insert_of_notMem hmnot, hs]
    omega
  · let F := Finset.Icc (0 : ℤ) (2 * u)
    let G := Finset.Icc m (m + u)
    have hsum : (A.product A).image (fun p => p.1 + p.2) = (F ∪ G) ∪ {2*m} := by
      ext v
      constructor
      · intro hv
        obtain ⟨⟨x,y⟩, hp, he⟩ := Finset.mem_image.mp hv
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
        rw [hA] at hx hy
        change x+y=v at he
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr (by omega)))
          · have hb := Finset.mem_Icc.mp hy
            exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_Icc.mpr (by omega)))))
        · have ha := Finset.mem_Icc.mp hx
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_Icc.mpr (by omega)))))
          · have hb := Finset.mem_Icc.mp hy
            exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr (by omega)))))
      · have hmem (x y : ℤ) (hx : x ∈ insert m S) (hy : y ∈ insert m S) (he : x + y = v) :
            v ∈ (A.product A).image (fun p => p.1 + p.2) := by
          rw [hA]
          exact Finset.mem_image.mpr ⟨(x,y), Finset.mk_mem_product hx hy, he⟩
        intro hv
        rcases Finset.mem_union.mp hv with hfg | he
        · rcases Finset.mem_union.mp hfg with hf | hg
          · obtain ⟨hv₀, hv₂⟩ := Finset.mem_Icc.mp hf
            let x := min v u
            have hx : x ∈ S := Finset.mem_Icc.mpr ⟨le_min hv₀ hu, min_le_right _ _⟩
            have hy : v-x ∈ S := by
              apply Finset.mem_Icc.mpr
              dsimp only [x]
              omega
            exact hmem x (v-x) (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) (by omega)
          · obtain ⟨hv₀, hv₁⟩ := Finset.mem_Icc.mp hg
            have hy : v-m ∈ S := Finset.mem_Icc.mpr (by omega)
            exact hmem m (v-m) (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hy) (by omega)
        · have he' := Finset.mem_singleton.mp he
          exact hmem m m (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _) (by omega)
    have hd₁ : Disjoint F G := by
      refine Finset.disjoint_left.mpr ?_
      intro v hf hg
      have := (Finset.mem_Icc.mp hf).2
      have := (Finset.mem_Icc.mp hg).1
      omega
    have hd₂ : Disjoint (F ∪ G) ({2*m} : Finset ℤ) := by
      refine Finset.disjoint_left.mpr ?_
      intro v hfg he
      have he' := Finset.mem_singleton.mp he
      rcases Finset.mem_union.mp hfg with hf | hg
      · have := (Finset.mem_Icc.mp hf).2
        omega
      · have := (Finset.mem_Icc.mp hg).2
        omega
    rw [hsum, Finset.card_union_of_disjoint hd₂, Finset.card_union_of_disjoint hd₁, Finset.card_singleton]
    dsimp only [F, G, u]
    rw [Int.card_Icc, Int.card_Icc]
    omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
