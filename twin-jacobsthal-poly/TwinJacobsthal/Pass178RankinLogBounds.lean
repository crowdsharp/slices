import TwinJacobsthal.Pass178RankinInterval

namespace TwinJacobsthal.Pass178
open Pass170
noncomputable section

def expLo16 (r : ℚ) : ℚ := (expTaylor (r/16))^16

def expHi16 (r : ℚ) : ℚ := (expTaylorHi (r/16))^16

theorem exp_enclosure16 {r : ℚ} (h₀ : 0 ≤ r) (h₁ : r ≤ 16) :
    (expLo16 r : ℝ) ≤ Real.exp r ∧ Real.exp r ≤ (expHi16 r : ℝ) := by
  have hr₀ : 0 ≤ r/16 := by positivity
  have hr₁ : r/16 ≤ 1 := (div_le_one (by norm_num)).mpr (by simpa using h₁)
  have h := exp_taylor_range_reduction (r/16) 16 hr₀ hr₁
  have he : (↑(16:ℕ):ℝ)*((r/16:ℚ):ℝ) = r := by push_cast; ring
  rw [he] at h
  simpa only [expLo16,expHi16,Rat.cast_pow] using h

def checkRankinLogs (box : RankinBox) : Bool :=
  let lo := q6 (RankinBox.ln2a box)
  let hi := q6 (RankinBox.ln2b box)
  let hi₂ := q6 (RankinBox.ln3b box)
  decide (0 < lo ∧ lo ≤ 16 ∧ hi ≤ 16 ∧ hi₂ ≤ 16 ∧
    expHi16 lo ≤ q7 (RankinBox.lna1e7 box) ∧ q7 (RankinBox.lnb1e7 box) ≤ expLo16 hi ∧ hi ≤ expLo16 hi₂)

/-- Turn the three rational Taylor tests into bounds at every real point
of the box. -/
theorem rankin_logs_of_check {box : RankinBox} (hbox : checkRankinLogs box = true)
    {L : ℝ} (ha : logEndpoint (RankinBox.lna1e7 box) ≤ L) (hb : L ≤ logEndpoint (RankinBox.lnb1e7 box)) :
    (q6 (RankinBox.ln2a box):ℝ) ≤ Real.log L ∧ Real.log L ≤ (q6 (RankinBox.ln2b box):ℝ) ∧
      Real.log (Real.log L) ≤ (q6 (RankinBox.ln3b box):ℝ) := by
  have hn (n : ℕ) : 0 ≤ q6 n := by unfold q6; positivity
  obtain ⟨hlo,hloc,hic,hic₂,hA,hB,hC⟩ :
      0 < q6 (RankinBox.ln2a box) ∧ q6 (RankinBox.ln2a box) ≤ 16 ∧ q6 (RankinBox.ln2b box) ≤ 16 ∧ q6 (RankinBox.ln3b box) ≤ 16 ∧
        expHi16 (q6 (RankinBox.ln2a box)) ≤ q7 (RankinBox.lna1e7 box) ∧ q7 (RankinBox.lnb1e7 box) ≤ expLo16 (q6 (RankinBox.ln2b box)) ∧
        q6 (RankinBox.ln2b box) ≤ expLo16 (q6 (RankinBox.ln3b box)) := of_decide_eq_true hbox
  have hc (n : ℕ) : (q7 n:ℝ) = logEndpoint n := by norm_num [q7,logEndpoint]
  have hea : Real.exp (q6 (RankinBox.ln2a box)) ≤ L :=
    (exp_enclosure16 hlo.le hloc).2.trans ((by exact_mod_cast hA :
      (expHi16 (q6 (RankinBox.ln2a box)):ℝ) ≤ (q7 (RankinBox.lna1e7 box):ℝ)).trans ((hc _).le.trans ha))
  have hL := (Real.exp_pos _).trans_le hea
  have ha' := (Real.le_log_iff_exp_le hL).mpr hea
  have hB' : (q7 (RankinBox.lnb1e7 box):ℝ) ≤ (expLo16 (q6 (RankinBox.ln2b box)):ℝ) := by exact_mod_cast hB
  have hb' := (Real.log_le_iff_le_exp hL).mpr
    (hb.trans ((hc _).ge.trans (hB'.trans (exp_enclosure16 (hn _) hic).1)))
  have hlog : 0 < Real.log L := (by exact_mod_cast hlo : (0:ℝ) < (q6 (RankinBox.ln2a box):ℝ)).trans_le ha'
  have hC' : (q6 (RankinBox.ln2b box):ℝ) ≤ (expLo16 (q6 (RankinBox.ln3b box)):ℝ) := by exact_mod_cast hC
  exact ⟨ha',hb',(Real.log_le_iff_le_exp hlog).mpr (hb'.trans (hC'.trans (exp_enclosure16 (hn _) hic₂).1))⟩

def RankinRowsChecked (check : RankinBox → Bool) (blocks : List (Array RankinBox)) : Prop :=
  ∀ block ∈ blocks, ∀ k : ℕ, ∀ box : RankinBox, block[k]? = some box → check box = true

theorem RankinRowsChecked.append {check : RankinBox → Bool} {xs ys : List (Array RankinBox)}
    (hx : RankinRowsChecked check xs) (hy : RankinRowsChecked check ys) : RankinRowsChecked check (xs++ys) := by
  intro block hblock k box hb
  rcases List.mem_append.mp hblock with h | h
  · exact hx block h k box hb
  · exact hy block h k box hb

theorem rankin_rows_checked (check : RankinBox → Bool) (block : Array RankinBox)
    (hcheck : (List.range block.size).all (fun k => match block[k]? with
      | some box => check box | none => false) = true) : RankinRowsChecked check [block] := by
  intro b hb k box hk
  have he : b = block := by simpa only [List.mem_singleton] using hb
  subst b
  have hk' : k < block.size := (Array.getElem?_eq_some_iff.mp hk).1
  have h := List.all_eq_true.mp hcheck k (List.mem_range.mpr hk')
  simpa only [hk] using h

end
end TwinJacobsthal.Pass178
