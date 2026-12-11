import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-gilbert-varshamov-linear-codes/ (exclude .lake/) -/


namespace SharpBounds

/-- Grand Problem Specification — Gilbert–Varshamov Code Existence Bound (`summit-gilbert-varshamov-linear-codes`):
    For every alphabet size `q ≥ 2`, block length `n ≥ 1`, and distance `1 ≤ d ≤ n`, there exists a `q`-ary code
    `C ⊆ (Fin n → Fin q)` with minimum Hamming distance `≥ d` satisfying `q^n ≤ |C| * ∑_{r=0}^{d-1} C(n, r) (q - 1)^r`.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). -/
def target_conjecture : Prop :=
  ∀ (q n d : ℕ),
    2 ≤ q → 1 ≤ n → 1 ≤ d → d ≤ n →
    ∃ C : Finset (Fin n → Fin q),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card) ∧
      q ^ n ≤ C.card * ∑ r ∈ Finset.range d, (Nat.choose n r) * ((q - 1) ^ r)

private abbrev Word (q n : ℕ) := Fin n → Fin q

private def gvWords {q n : ℕ} (x : Word q n) (S : Finset (Fin n)) : Finset (Word q n) :=
  Fintype.piFinset (fun i => if i ∈ S then Finset.univ.erase (x i) else {x i})

private theorem gvWords_card {q n : ℕ} (x : Word q n) (S : Finset (Fin n)) :
    (gvWords x S).card = (q-1)^S.card := by
  rw [gvWords, Fintype.card_piFinset]
  have h (i : Fin n) : (if i ∈ S then Finset.univ.erase (x i) else {x i}).card =
      if i ∈ S then q-1 else 1 := by
    by_cases hi : i ∈ S <;> simp [hi, Finset.card_erase_of_mem (Finset.mem_univ (x i))]
  simp only [h, Finset.prod_ite_mem, Finset.prod_const, Finset.univ_inter]

private def gvBall {q n : ℕ} (x : Word q n) (d : ℕ) : Finset (Word q n) :=
  Finset.univ.filter (fun y => hammingDist x y < d)

private theorem gvBall_card {q n : ℕ} (x : Word q n) (d : ℕ) :
    (gvBall x d).card ≤ ∑ r ∈ Finset.range d, n.choose r * (q-1)^r := by
  classical
  let S (r : ℕ) := (Finset.univ : Finset (Fin n)).powersetCard r
  let B (r : ℕ) := (S r).biUnion (gvWords x)
  have hs : gvBall x d ⊆ (Finset.range d).biUnion B := by
    intro y hy
    have hd : hammingDist x y < d := (Finset.mem_filter.mp hy).2
    let D := (Finset.univ : Finset (Fin n)).filter (fun i => x i ≠ y i)
    have hD : D.card = hammingDist x y := rfl
    refine Finset.mem_biUnion.mpr ⟨_,Finset.mem_range.mpr hd,?_⟩
    refine Finset.mem_biUnion.mpr ⟨D,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hD⟩,?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : x i = y i <;> simp [D, hi, eq_comm]
  calc
    _ ≤ ((Finset.range d).biUnion B).card := Finset.card_le_card hs
    _ ≤ ∑ r ∈ Finset.range d, (B r).card := Finset.card_biUnion_le
    _ ≤ _ := by
      refine Finset.sum_le_sum (fun r _ => ?_)
      calc
        _ ≤ ∑ t ∈ S r, (gvWords x t).card := Finset.card_biUnion_le
        _ = ∑ _t ∈ S r, (q-1)^r := Finset.sum_congr rfl fun t ht => by
          rw [gvWords_card, (Finset.mem_powersetCard.mp ht).2]
        _ = _ := by simp [S, Finset.card_powersetCard, Nat.nsmul_eq_mul]

/-- A maximum-cardinality separated set has balls of radius d-1 covering all words. -/
private theorem gilbert_varshamov (q n d : ℕ) (hd : 0 < d) :
    ∃ C : Finset (Word q n),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
      q^n ≤ C.card * ∑ r ∈ Finset.range d, n.choose r * (q-1)^r := by
  classical
  let good (C : Finset (Word q n)) := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y
  let P : Finset (Finset (Word q n)) := Finset.univ.filter good
  obtain ⟨C, hC, hM⟩ := Finset.exists_max_image P Finset.card ⟨∅, by simp [P, good]⟩
  have hgood : good C := (Finset.mem_filter.mp hC).2
  refine ⟨C,hgood,?_⟩
  have hcover : (Finset.univ : Finset (Word q n)) ⊆ C.biUnion (fun x => gvBall x d) := by
    intro y _
    by_contra h
    have hsep (x : Word q n) (hx : x ∈ C) : d ≤ hammingDist x y := by
      by_contra hc
      exact h (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩⟩)
    have hnot : y ∉ C := fun hy =>
      (not_le_of_gt hd) (by simpa only [hammingDist_self] using hsep y hy)
    have hI : good (insert y C) := by
      intro a ha b hb hab
      by_cases hay : a = y
      · subst a
        have hb' := (Finset.mem_insert.mp hb).resolve_left (Ne.symm hab)
        rw [hammingDist_comm]
        exact hsep b hb'
      · have ha' := (Finset.mem_insert.mp ha).resolve_left hay
        by_cases hby : b = y
        · subst b
          exact hsep a ha'
        · exact hgood a ha' b ((Finset.mem_insert.mp hb).resolve_left hby) hab
    have hi := hM (insert y C) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hI⟩)
    rw [Finset.card_insert_of_notMem hnot] at hi
    omega
  have hc : (Finset.univ : Finset (Word q n)).card = q^n := by
    simp [Word, Fintype.card_fun]
  rw [← hc]
  calc
    _ ≤ (C.biUnion (fun x => gvBall x d)).card := Finset.card_le_card hcover
    _ ≤ ∑ x ∈ C, (gvBall x d).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ C, ∑ r ∈ Finset.range d, n.choose r * (q-1)^r :=
      Finset.sum_le_sum (fun x _ => gvBall_card x d)
    _ = _ := Finset.sum_const_nat (fun _ _ => rfl)

theorem target_theorem : target_conjecture := by
  intro q n d _ _ hd _
  exact gilbert_varshamov q n d (by omega)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
