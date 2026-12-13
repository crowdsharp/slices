import PNeqNpCircuitDag.Specs

open scoped Classical

namespace PNeqNpCircuitDag.NonMonotoneSuperpolynomialCircuitGate

open PNeqNpCircuitDag.Specs

private theorem appendUnusedNot (n S : ℕ) (hn : 4 ≤ n) (op : Fin S → Fin 3)
    (gin1 gin2 : Fin S → Fin (n * n + S)) (out : Fin (n * n + S))
    (hacyc : ∀ g : Fin S, (gin1 g).val < n * n + g.val ∧ (gin2 g).val < n * n + g.val)
    (hcompute : CircuitComputesHalfClique n S op gin1 gin2 out) :
    ∃ (op' : Fin (S + 1) → Fin 3)
      (gin1' gin2' : Fin (S + 1) → Fin (n * n + (S + 1))) (out' : Fin (n * n + (S + 1))),
      (∃ g : Fin (S + 1), (op' g).val = 2) ∧
      (∀ g : Fin (S + 1), (gin1' g).val < n * n + g.val ∧ (gin2' g).val < n * n + g.val) ∧
      CircuitComputesHalfClique n (S + 1) op' gin1' gin2' out' := by
  have hn2 : 0 < n * n := Nat.mul_pos (by omega) (by omega)
  let emb (i : Fin (n * n + S)) : Fin (n * n + (S + 1)) := ⟨i.val, by omega⟩
  let zero : Fin (n * n + S) := ⟨0, by omega⟩
  let op' (g : Fin (S + 1)) : Fin 3 := if h : g.val < S then op ⟨g.val, h⟩ else 2
  let pad (input : Fin S → Fin (n * n + S)) (g : Fin (S + 1)) : Fin (n * n + (S + 1)) :=
    if h : g.val < S then emb (input ⟨g.val, h⟩) else emb zero
  refine ⟨op', pad gin1, pad gin2, emb out, ?_, ?_, ?_⟩
  · exact ⟨Fin.last S, by simp [op']⟩
  · intro g
    by_cases hg : g.val < S
    · simpa only [pad, dite_eq_left hg] using hacyc ⟨g.val, hg⟩
    · have hb : 0 < n * n + g.val := by omega
      simpa only [pad, dite_eq_right hg] using And.intro hb hb
  · intro adj hd hs
    obtain ⟨wire, hinput, hgate, hout⟩ := hcompute adj hd hs
    let wire' (i : Fin (n * n + (S + 1))) : Bool :=
      if h : i.val < n * n + S then wire ⟨i.val, h⟩ else !(wire zero)
    have hemb (i : Fin (n * n + S)) : wire' (emb i) = wire i := by
      simp [wire', emb, i.isLt]
    refine ⟨wire', ?_, ?_, ?_⟩
    · intro u v w hw
      have hlt : w.val < n * n := by
        rw [hw]
        calc
          u.val * n + v.val < u.val * n + n := Nat.add_lt_add_left v.isLt _
          _ = (u.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ n * n := Nat.mul_le_mul_right _ (by omega)
      let w₀ : Fin (n * n + S) := ⟨w.val, by omega⟩
      have hw₀ : emb w₀ = w := Fin.ext rfl
      rw [← hw₀, hemb]
      exact hinput u v w₀ hw
    · intro g w hw
      by_cases hg : g.val < S
      · let w₀ : Fin (n * n + S) := ⟨w.val, by omega⟩
        have hw₀ : emb w₀ = w := Fin.ext rfl
        rw [← hw₀, hemb]
        simp only [op', pad, dite_eq_left hg, hemb]
        exact hgate ⟨g.val, hg⟩ w₀ hw
      · have hw' : ¬ w.val < n * n + S := by omega
        simp only [op', pad, dite_eq_right hg, hemb]
        simp [wire', hw']
    · simpa only [hemb] using hout

theorem nonmonotone_p_neq_np_gate_ok : PNeqNpCircuitDag.Specs.NonMonotoneSuperpolynomialCircuitGateSpec := by
  intro hsupport hzero _ hnot k C hC
  by_cases hk : k = 0
  · subst k
    exact hzero hsupport C hC
  · have hC' : 0 < C + 1 := hC.trans (lt_add_of_pos_right C zero_lt_one)
    obtain ⟨n, hn, hbound⟩ := hnot k (C + 1) (by omega) hC'
    refine ⟨n, hn, ?_⟩
    intro S op gin1 gin2 out hsize hacyc hcomputes
    obtain ⟨op', gin1', gin2', out', hNOT, hacyc', hcomputes'⟩ :=
      appendUnusedNot n S hn op gin1 gin2 out hacyc hcomputes
    have hnprod : 1 ≤ n * n := Nat.mul_pos (by omega) (by omega)
    have hb : (1 : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hnprod
    have hpow : (1 : ℝ) ≤ ((n * n : ℕ) : ℝ) ^ k := one_le_pow₀ hb
    have hsize' : ((S + 1 : ℕ) : ℝ) ≤ (C + 1) * (((n * n : ℕ) : ℝ) ^ k) := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add hsize hpow
    exact hbound (S + 1) op' gin1' gin2' out' hNOT hsize' hacyc' hcomputes'

end PNeqNpCircuitDag.NonMonotoneSuperpolynomialCircuitGate
