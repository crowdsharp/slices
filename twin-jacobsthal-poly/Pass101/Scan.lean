import Pass100.Wheel

namespace Subcubic.Pass101
open Wheel210

def bounded (Q : ℕ) (m lo hi : ℤ) (a : ℕ) (c : ℤ) : Prop :=
  lo ≤ (Q:ℤ)*c-m*a ∧ (Q:ℤ)*c-m*a ≤ hi

instance (Q : ℕ) (m lo hi : ℤ) (a : ℕ) (c : ℤ) : Decidable (bounded Q m lo hi a c) := by
  unfold bounded; infer_instance

/-- Check one block, including its initial and final prefix counts. -/
def scan (Q : ℕ) (m lo hi target : ℤ) : ℕ → ℕ → ℤ → Bool
  | 0, a, c => decide (bounded Q m lo hi a c ∧ c = target)
  | n+1, a, c => decide (bounded Q m lo hi a c) &&
      scan Q m lo hi target n (a+1) (c+unitIndicator Q (a+1))

theorem scan_sound {Q : ℕ} {m lo hi target : ℤ} {n a : ℕ} {c : ℤ}
    (hc : prefixCount Q a = c) (h : scan Q m lo hi target n a c = true) :
    prefixCount Q (a+n) = target ∧
      ∀ r ≤ n, bounded Q m lo hi (a+r) (prefixCount Q (a+r)) := by
  induction n generalizing a c with
  | zero =>
    simp only [scan,decide_eq_true_eq] at h
    refine ⟨by simpa using hc.trans h.2,?_⟩
    intro r hr
    have : r=0 := by omega
    simpa [this,hc] using h.1
  | succ n ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨he,hs⟩ := ih ((prefix_succ Q a).trans (by rw [hc])) h.2
    refine ⟨by simpa only [Nat.add_assoc,Nat.add_comm 1 n] using he,?_⟩
    intro r hr
    cases r with
    | zero => simpa [hc] using h.1
    | succ r =>
      simpa only [Nat.add_assoc,Nat.add_comm 1 r] using hs r (by omega)

theorem blocks_sound {Q K N : ℕ} {m lo hi : ℤ} (counts : ℕ → ℤ)
    (hQ : Q=N*K) (hk : 0<K) (hz : counts 0=0) (he : counts N=m)
    (checks : ∀ k : Fin N, scan Q m lo hi (counts (k.val+1)) K (k.val*K) (counts k.val) = true) :
    mass Q = m ∧ ∀ r : Fin Q, lo ≤ scaledError Q r ∧ scaledError Q r ≤ hi := by
  have step (k : ℕ) (h : k<N) (hc : prefixCount Q (k*K)=counts k) :=
    scan_sound hc (checks ⟨k,h⟩)
  have boundary (k : ℕ) (h : k≤N) : prefixCount Q (k*K)=counts k := by
    induction k with
    | zero => simpa using hz.symm
    | succ k ih => simpa only [Nat.succ_mul] using (step k (by omega) (ih (by omega))).1
  have hm : mass Q = m := by
    unfold mass
    conv_lhs => arg 2; rw [hQ]
    exact (boundary N le_rfl).trans he
  refine ⟨hm,?_⟩
  intro r
  have ht : r.val < N*K := hQ ▸ r.isLt
  have hd := (Nat.div_lt_iff_lt_mul hk).mpr ht
  have hr := (step _ hd (boundary _ hd.le)).2 (r.val%K) (Nat.mod_lt _ hk).le
  rw [Nat.div_add_mod'] at hr
  simpa only [scaledError,hm,bounded] using hr

end Subcubic.Pass101
