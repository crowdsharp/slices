module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Real.Archimedean
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.ChevalleyWarning
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23EgzDavenportConstCyclicBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23EgzDavenportConstCyclicBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/eg/b23-egz-davenport-const-cyclic/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Olson's Davenport constant theorem for finite `p`-groups `ℤ_p^d`.
    For every prime `p`, dimension `d ≥ 1`, and sequence of `m = ⌈C * d * (p - 1)⌉ + 1` elements
    in `Fin d → ZMod p`, there exists a nonempty zero-sum subsequence (exact `C = 1`). -/
def B23EgzDavenportConstCyclicBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (p d : ℕ), Nat.Prime p → 1 ≤ d →
    let m : ℕ := Nat.ceil (C * (d : ℝ) * ((p - 1 : ℕ) : ℝ)) + 1
    ∀ s : Fin m → (Fin d → ZMod p),
      ∃ I : Finset (Fin m), I.Nonempty ∧ (∑ i ∈ I, s i) = 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : B23EgzDavenportConstCyclicBound (1) := by
  unfold B23EgzDavenportConstCyclicBound
  refine ⟨by norm_num,?_⟩
  intro p d hp hd
  dsimp only
  rw [one_mul, ← Nat.cast_mul, Nat.ceil_natCast]
  intro s
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let m := d * (p - 1) + 1
  let f (j : Fin d) : MvPolynomial (Fin m) (ZMod p) :=
    ∑ i : Fin m, s i j • MvPolynomial.X i ^ (p-1)
  have hDegree (j : Fin d) : (f j).totalDegree ≤ p-1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    exact (MvPolynomial.totalDegree_smul_le ..).trans (MvPolynomial.totalDegree_X_pow ..).le
  have hDeg : (∑ j, (f j).totalDegree) < Fintype.card (Fin m) := by
    calc
      _ ≤ ∑ _j : Fin d, (p-1) := Finset.sum_le_sum (fun j _ => hDegree j)
      _ < Fintype.card (Fin m) := by simp [m]
  let Sol := {x : Fin m → ZMod p // ∀ j, MvPolynomial.eval x (f j) = 0}
  have hdvd : p ∣ Fintype.card Sol := by
    convert! char_dvd_card_solutions_of_fintype_sum_lt p hDeg using 1
    exact congrArg (fun inst : Fintype Sol => @Fintype.card Sol inst) (Subsingleton.elim _ _)
  let z : Sol := ⟨0, by
    intro j
    have hpos : p-1 ≠ 0 := by have := hp.two_le; omega
    simp [f, hpos]⟩
  have hz : 0 < Fintype.card Sol := @Fintype.card_pos _ _ ⟨z⟩
  obtain ⟨x,hx⟩ := Fintype.exists_ne_of_one_lt_card (hp.one_lt.trans_le (Nat.le_of_dvd hz hdvd)) z
  refine ⟨Finset.univ.filter (fun i => x.val i ≠ 0), ?_, ?_⟩
  · rw [← Subtype.coe_ne_coe, Function.ne_iff] at hx
    obtain ⟨i,hi⟩ := hx
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  · ext j
    simpa [f, ZMod.pow_card_sub_one, Finset.sum_filter] using x.property j

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
