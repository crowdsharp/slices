import Pass111.TightScan

namespace Subcubic.Pass111
open Pass110 Oppermann

private theorem density_antitone_nat : Antitone fun n : ℕ => sieveDensity (n:ℝ) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [density_step]
  split
  · exact mul_le_of_le_one_left (sieveDensity_pos _).le (by simp)
  · exact le_rfl

/-- Enclose an entire band with endpoint densities and endpoint logarithms. -/
theorem rectangle {a b : ℕ} {s t : Ledger} (ha : 100000 ≤ a) (hab : a ≤ b)
    (h : FineValid a s) (hok : s.ok = true)
    (hlo : val t.dlo ≤ sieveDensity b) (hhi : sieveDensity b ≤ val t.dhi)
    (hll : val t.llo ≤ Real.log b) (hlh : Real.log b ≤ val t.lhi)
    (hprevious : s.peak ≤ t.peak) (hnew : s.dhi*t.lhi ≤ t.peak)
    (hmargin : productVal t.peak ≤ (1+7/25000)*(val t.dlo*val s.llo)) :
    FineValid b t := by
  have hist (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (hb : p < b) :
      sieveDensity p * Real.log p ≤ productVal t.peak := by
    by_cases hx : p < a
    · exact (h.coarse.prefixBound p hp h3 hx).trans (productVal_mono hprevious)
    apply le_trans _ (productVal_mono hnew)
    rw [val_mul]
    exact mul_le_mul ((density_antitone_nat (le_of_not_gt hx)).trans h.coarse.dhi)
      ((Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hb.le)).trans hlh)
      (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)) (by unfold val; positivity)
  have jumps (q : ℕ) (hq : q.Prime) (haq : a ≤ q) (hqb : q < b) : fineJump q := by
    intro p hp h3 hpq
    apply (hist p hp h3 (hpq.trans_lt hqb)).trans
    apply hmargin.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul (hlo.trans (density_antitone_nat (Nat.succ_le_of_lt hqb)))
      (h.coarse.llo.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast haq)))
      (by unfold val; positivity) (sieveDensity_pos _).le
  refine ⟨⟨hlo,hhi,hll,hlh,hist,?_⟩,?_⟩
  · intro _ q hq hstart hqb
    by_cases hx : q < a
    · exact h.coarse.jumps hok q hq hstart hx
    intro p hp h3 hpq
    exact (jumps q hq (le_of_not_gt hx) hqb p hp h3 hpq).trans (mul_le_mul_of_nonneg_right
      (by norm_num) (mul_nonneg (sieveDensity_pos _).le (Real.log_nonneg (by exact_mod_cast hq.one_lt.le))))
  · intro _ q hq hstart hqb
    by_cases hx : q < a
    · exact h.jumps hok q hq hstart hx
    exact jumps q hq (le_of_not_gt hx) hqb

end Subcubic.Pass111
