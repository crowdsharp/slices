module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ol/b39-olson-davenport-z3-cube-zero-free-6/ (exclude .lake/) -/


namespace SharpBounds

/-- Maximum Length L ≥ C of a Nonempty Zero-Sum-Free Sequence in ℤ₃³ (Olson D(ℤ₃³) − 1 = 6) (`exists seq : Fin L -> Z_3^3 with no nonempty subset summing to (0,0,0) mod 3, L >= C  (sharp max = 6)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (L : ℕ) (f : ℕ → ℕ × ℕ × ℕ), (∀ i < L, (f i).1 < 3 ∧ (f i).2.1 < 3 ∧ (f i).2.2 < 3) ∧ (∀ S : Finset ℕ, S ⊆ Finset.range L ∧ S.Nonempty → ¬ ((S.sum (fun i => (f i).1)) % 3 = 0 ∧ (S.sum (fun i => (f i).2.1)) % 3 = 0 ∧ (S.sum (fun i => (f i).2.2)) % 3 = 0)) ∧ C ≤ (L : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (4) := by
  unfold target_pred
  let f (i : ℕ) : ℕ × ℕ × ℕ :=
    (if i / 2 = 0 then 1 else 0, if i / 2 = 1 then 1 else 0, if i / 2 = 2 then 1 else 0)
  have check : ∀ S : Finset (Fin 6), S.Nonempty →
      ¬ ((∑ i ∈ S, (f i.val).1) % 3 = 0 ∧ (∑ i ∈ S, (f i.val).2.1) % 3 = 0 ∧
          (∑ i ∈ S, (f i.val).2.2) % 3 = 0) := by decide
  refine ⟨6,f,?_,?_,by norm_num⟩
  · intro i hi
    simp only [f]
    split <;> split <;> split <;> decide
  · intro S ⟨hS,hs⟩
    let e : S ↪ Fin 6 :=
      ⟨fun i => ⟨i.val,Finset.mem_range.mp (hS i.property)⟩,
        fun i j h => Subtype.ext (congrArg Fin.val h)⟩
    have hn : (S.attach.map e).Nonempty := (hs.attach).map
    have h := check (S.attach.map e) hn
    have he (i : S) : (e i).val = i.val := rfl
    have h1 := Finset.sum_attach S (fun i => (f i).1)
    have h2 := Finset.sum_attach S (fun i => (f i).2.1)
    have h3 := Finset.sum_attach S (fun i => (f i).2.2)
    simpa only [Finset.sum_map, he, h1, h2, h3] using h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
