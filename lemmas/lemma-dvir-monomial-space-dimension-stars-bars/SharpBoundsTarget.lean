import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_dvir_monomial_space_dimension_stars_bars/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stars-and-Bars Monomial Count of Degree ≤ d in n Variables (#{α ∈ ℕⁿ : ∑ α_i ≤ d} = C(d + n, n)) (`lemma-dvir-monomial-space-dimension-stars-bars`): Proves the stars-and-bars dimension formula counting exponent tuples e : Fin n → Fin (d + 1) of total degree ∑ e_i ≤ d as exactly C(d + n, n), providing the linear-system dimension threshold in Dvir's interpolation step. -/
def lemma_dvir_monomial_space_dimension_stars_bars_spec : Prop :=
  ∀ (n d : ℕ),
    (Finset.univ.filter (fun e : Fin n → Fin (d + 1) =>
      (∑ i : Fin n, (e i).val) ≤ d)).card = Nat.choose (d + n) n

theorem target_lemma : lemma_dvir_monomial_space_dimension_stars_bars_spec := by
  classical
  intro n d
  let S := Finset.univ.filter (fun e : Fin n → Fin (d + 1) => (∑ i : Fin n, (e i).val) ≤ d)
  let E : S ≃ {e : Fin (n + 1) → ℕ // (∑ i, e i) = d} :=
    { toFun := fun e =>
        ⟨Fin.cons (d - ∑ i : Fin n, (e.val i).val) (fun i => (e.val i).val), by
          rw [Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]
          exact Nat.sub_add_cancel (Finset.mem_filter.mp e.property).2⟩
      invFun := fun e => by
        have hsum : e.val 0 + (∑ i : Fin n, e.val i.succ) = d :=
          (Fin.sum_univ_succ e.val).symm.trans e.property
        have hle : (∑ i : Fin n, e.val i.succ) ≤ d := by omega
        let f (i : Fin n) : Fin (d + 1) :=
          ⟨e.val i.succ, Nat.lt_succ_of_le ((Finset.single_le_sum (f := fun j : Fin n => e.val j.succ)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hle)⟩
        exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩
      left_inv := by
        intro e
        apply Subtype.ext
        funext i
        apply Fin.ext
        simp only [Fin.cons_succ]
      right_inv := by
        intro e
        apply Subtype.ext
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · have hsum : e.val 0 + (∑ i : Fin n, e.val i.succ) = d :=
            (Fin.sum_univ_succ e.val).symm.trans e.property
          change (Fin.cons (d - ∑ j : Fin n, e.val j.succ) (fun j : Fin n => e.val j.succ) :
            Fin (n + 1) → ℕ) 0 = e.val 0
          rw [Fin.cons_zero]
          omega
        · simp only [Fin.cons_succ] }
  calc
    S.card = Fintype.card (Sym (Fin (n + 1)) d) :=
      (Fintype.card_coe S).symm.trans (Fintype.card_congr (E.trans (Sym.equivNatSumOfFintype _ _).symm))
    _ = Nat.choose (d + n) n := by
      rw [Sym.card_sym_eq_choose, Fintype.card_fin, show n + 1 + d - 1 = d + n by omega,
        Nat.choose_symm_add]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
