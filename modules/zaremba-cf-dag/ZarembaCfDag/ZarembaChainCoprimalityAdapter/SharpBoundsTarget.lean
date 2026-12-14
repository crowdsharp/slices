import ZarembaCfDag.Specs

open scoped Classical

namespace ZarembaCfDag.ZarembaChainCoprimalityAdapter


theorem zaremba_chain_coprime_ok : ZarembaCfDag.Specs.ZarembaChainCoprimalityAdapterSpec := by

  intro q a L r hq ha hL chain
  have preserved : ∀ i ≤ L, Nat.gcd (r (i+1)) (r i) = Nat.gcd a q := by
    intro i hi
    induction i with
    | zero => simp only [Nat.zero_add,ha,hq]
    | succ i ih =>
      have h := ih (by omega)
      have hstep := (chain i (by omega)).2
      rw [Nat.gcd_rec (r (i+1)) (r i), ← hstep] at h
      exact h
  have h := preserved L (by omega)
  rw [hL, Nat.gcd_one_right] at h
  exact h.symm


end ZarembaCfDag.ZarembaChainCoprimalityAdapter
