import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Vandermonde

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Shamir (t − 1)-Share Perfect Uniformity Equicardinality over ZMod p (`lemma-shamir-perfect-secrecy-bijection`): Standalone information-theoretic secrecy lemma proving every (t − 1)-share transcript has identical fiber count under every candidate secret. -/
def lemma_shamir_perfect_secrecy_bijection_spec : Prop :=
  ∀ (p t : ℕ) [Fact (Nat.Prime p)],
    1 ≤ t →
    ∀ (x y : Fin (t - 1) → ZMod p) (s₀ s₁ : ZMod p),
      (∀ i : Fin (t - 1), x i ≠ 0) →
      Function.Injective x →
      ((Finset.univ.filter (fun a : (Fin (t - 1) → ZMod p) =>
        ∀ i : Fin (t - 1), s₀ + (∑ k : Fin (t - 1), a k * (x i) ^ (k.val + 1)) = y i)).card) =
      ((Finset.univ.filter (fun a : (Fin (t - 1) → ZMod p) =>
        ∀ i : Fin (t - 1), s₁ + (∑ k : Fin (t - 1), a k * (x i) ^ (k.val + 1)) = y i)).card)

private theorem evaluation_injective {p n : ℕ} [Fact (Nat.Prime p)] (x : Fin n → ZMod p)
    (hx : Function.Injective x) :
    Function.Injective (fun (a : Fin n → ZMod p) (i : Fin n) => ∑ k,a k * x i ^ k.val) := by
  intro a b hab
  have h : (fun k => a k-b k) = (0 : Fin n → ZMod p) :=
    Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hx (fun j => by
      simp only [sub_mul,Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun hab j))
  exact funext (fun k => sub_eq_zero.mp (congrFun h k))
private theorem unique_shares {p n : ℕ} [Fact (Nat.Prime p)] (x y : Fin n → ZMod p)
    (s : ZMod p) (hn : ∀ i,x i≠0) (hx : Function.Injective x) :
    (Finset.univ.filter (fun a : Fin n → ZMod p => ∀ i,s+(∑ k,a k*x i^(k.val+1))=y i)).card = 1 := by
  classical
  let E (a : Fin n → ZMod p) (i : Fin n) := ∑ k,a k*x i^k.val
  have inj : Function.Injective E := evaluation_injective x hx
  obtain ⟨v,hv⟩ := (Finite.surjective_of_injective inj) (fun i => (y i-s)/x i)
  have iff_at (a : Fin n → ZMod p) : (∀ i,s+(∑ k,a k*x i^(k.val+1))=y i) ↔ E a=E v := by
    rw [hv,funext_iff]
    apply forall_congr'; intro i
    simp only [pow_succ,← mul_assoc,← Finset.sum_mul,E]
    rw [eq_div_iff (hn i)]
    exact eq_sub_iff_add_eq'.symm 
  have hf : Finset.univ.filter (fun a : Fin n → ZMod p => ∀ i,s+(∑ k,a k*x i^(k.val+1))=y i) = {v} := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,iff_at,inj.eq_iff]
  simp [hf]

theorem target_lemma : lemma_shamir_perfect_secrecy_bijection_spec := by
  intro p t inst ht x y s₀ s₁ hn hx
  exact (unique_shares x y s₀ hn hx).trans (unique_shares x y s₁ hn hx).symm

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
