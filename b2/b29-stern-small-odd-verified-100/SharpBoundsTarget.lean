module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

set_option maxHeartbeats 400000 in
private theorem statementRange1To25 (k : ℕ) (hl : 1 ≤ k) (hr : k < 25) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3, 0, by norm_num, by norm_num⟩
  · exact ⟨5, 0, by norm_num, by norm_num⟩
  · exact ⟨7, 0, by norm_num, by norm_num⟩
  · exact ⟨7, 1, by norm_num, by norm_num⟩
  · exact ⟨11, 0, by norm_num, by norm_num⟩
  · exact ⟨13, 0, by norm_num, by norm_num⟩
  · exact ⟨13, 1, by norm_num, by norm_num⟩
  · exact ⟨17, 0, by norm_num, by norm_num⟩
  · exact ⟨19, 0, by norm_num, by norm_num⟩
  · exact ⟨19, 1, by norm_num, by norm_num⟩
  · exact ⟨23, 0, by norm_num, by norm_num⟩
  · exact ⟨23, 1, by norm_num, by norm_num⟩
  · exact ⟨19, 2, by norm_num, by norm_num⟩
  · exact ⟨29, 0, by norm_num, by norm_num⟩
  · exact ⟨31, 0, by norm_num, by norm_num⟩
  · exact ⟨31, 1, by norm_num, by norm_num⟩
  · exact ⟨17, 3, by norm_num, by norm_num⟩
  · exact ⟨37, 0, by norm_num, by norm_num⟩
  · exact ⟨37, 1, by norm_num, by norm_num⟩
  · exact ⟨41, 0, by norm_num, by norm_num⟩
  · exact ⟨43, 0, by norm_num, by norm_num⟩
  · exact ⟨43, 1, by norm_num, by norm_num⟩
  · exact ⟨47, 0, by norm_num, by norm_num⟩
  · exact ⟨47, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange25To49 (k : ℕ) (hl : 25 ≤ k) (hr : k < 49) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨43, 2, by norm_num, by norm_num⟩
  · exact ⟨53, 0, by norm_num, by norm_num⟩
  · exact ⟨53, 1, by norm_num, by norm_num⟩
  · exact ⟨7, 5, by norm_num, by norm_num⟩
  · exact ⟨59, 0, by norm_num, by norm_num⟩
  · exact ⟨61, 0, by norm_num, by norm_num⟩
  · exact ⟨61, 1, by norm_num, by norm_num⟩
  · exact ⟨47, 3, by norm_num, by norm_num⟩
  · exact ⟨67, 0, by norm_num, by norm_num⟩
  · exact ⟨67, 1, by norm_num, by norm_num⟩
  · exact ⟨71, 0, by norm_num, by norm_num⟩
  · exact ⟨73, 0, by norm_num, by norm_num⟩
  · exact ⟨73, 1, by norm_num, by norm_num⟩
  · exact ⟨59, 3, by norm_num, by norm_num⟩
  · exact ⟨79, 0, by norm_num, by norm_num⟩
  · exact ⟨79, 1, by norm_num, by norm_num⟩
  · exact ⟨83, 0, by norm_num, by norm_num⟩
  · exact ⟨83, 1, by norm_num, by norm_num⟩
  · exact ⟨79, 2, by norm_num, by norm_num⟩
  · exact ⟨89, 0, by norm_num, by norm_num⟩
  · exact ⟨89, 1, by norm_num, by norm_num⟩
  · exact ⟨61, 4, by norm_num, by norm_num⟩
  · exact ⟨23, 6, by norm_num, by norm_num⟩
  · exact ⟨97, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange49To73 (k : ℕ) (hl : 49 ≤ k) (hr : k < 73) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨97, 1, by norm_num, by norm_num⟩
  · exact ⟨101, 0, by norm_num, by norm_num⟩
  · exact ⟨103, 0, by norm_num, by norm_num⟩
  · exact ⟨103, 1, by norm_num, by norm_num⟩
  · exact ⟨107, 0, by norm_num, by norm_num⟩
  · exact ⟨109, 0, by norm_num, by norm_num⟩
  · exact ⟨109, 1, by norm_num, by norm_num⟩
  · exact ⟨113, 0, by norm_num, by norm_num⟩
  · exact ⟨113, 1, by norm_num, by norm_num⟩
  · exact ⟨109, 2, by norm_num, by norm_num⟩
  · exact ⟨101, 3, by norm_num, by norm_num⟩
  · exact ⟨113, 2, by norm_num, by norm_num⟩
  · exact ⟨73, 5, by norm_num, by norm_num⟩
  · exact ⟨107, 3, by norm_num, by norm_num⟩
  · exact ⟨127, 0, by norm_num, by norm_num⟩
  · exact ⟨127, 1, by norm_num, by norm_num⟩
  · exact ⟨131, 0, by norm_num, by norm_num⟩
  · exact ⟨131, 1, by norm_num, by norm_num⟩
  · exact ⟨127, 2, by norm_num, by norm_num⟩
  · exact ⟨137, 0, by norm_num, by norm_num⟩
  · exact ⟨139, 0, by norm_num, by norm_num⟩
  · exact ⟨139, 1, by norm_num, by norm_num⟩
  · exact ⟨71, 6, by norm_num, by norm_num⟩
  · exact ⟨137, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange25To73 (k : ℕ) (hl : 25 ≤ k) (hr : k < 73) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 49
  · exact statementRange25To49 k hl h
  · exact statementRange49To73 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1To73 (k : ℕ) (hl : 1 ≤ k) (hr : k < 73) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 25
  · exact statementRange1To25 k hl h
  · exact statementRange25To73 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange73To97 (k : ℕ) (hl : 73 ≤ k) (hr : k < 97) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨139, 2, by norm_num, by norm_num⟩
  · exact ⟨149, 0, by norm_num, by norm_num⟩
  · exact ⟨151, 0, by norm_num, by norm_num⟩
  · exact ⟨151, 1, by norm_num, by norm_num⟩
  · exact ⟨137, 3, by norm_num, by norm_num⟩
  · exact ⟨157, 0, by norm_num, by norm_num⟩
  · exact ⟨157, 1, by norm_num, by norm_num⟩
  · exact ⟨89, 6, by norm_num, by norm_num⟩
  · exact ⟨163, 0, by norm_num, by norm_num⟩
  · exact ⟨163, 1, by norm_num, by norm_num⟩
  · exact ⟨167, 0, by norm_num, by norm_num⟩
  · exact ⟨167, 1, by norm_num, by norm_num⟩
  · exact ⟨163, 2, by norm_num, by norm_num⟩
  · exact ⟨173, 0, by norm_num, by norm_num⟩
  · exact ⟨173, 1, by norm_num, by norm_num⟩
  · exact ⟨127, 5, by norm_num, by norm_num⟩
  · exact ⟨179, 0, by norm_num, by norm_num⟩
  · exact ⟨181, 0, by norm_num, by norm_num⟩
  · exact ⟨181, 1, by norm_num, by norm_num⟩
  · exact ⟨167, 3, by norm_num, by norm_num⟩
  · exact ⟨179, 2, by norm_num, by norm_num⟩
  · exact ⟨181, 2, by norm_num, by norm_num⟩
  · exact ⟨191, 0, by norm_num, by norm_num⟩
  · exact ⟨193, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange97To121 (k : ℕ) (hl : 97 ≤ k) (hr : k < 121) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨193, 1, by norm_num, by norm_num⟩
  · exact ⟨197, 0, by norm_num, by norm_num⟩
  · exact ⟨199, 0, by norm_num, by norm_num⟩
  · exact ⟨199, 1, by norm_num, by norm_num⟩
  · exact ⟨131, 6, by norm_num, by norm_num⟩
  · exact ⟨197, 2, by norm_num, by norm_num⟩
  · exact ⟨199, 2, by norm_num, by norm_num⟩
  · exact ⟨191, 3, by norm_num, by norm_num⟩
  · exact ⟨211, 0, by norm_num, by norm_num⟩
  · exact ⟨211, 1, by norm_num, by norm_num⟩
  · exact ⟨197, 3, by norm_num, by norm_num⟩
  · exact ⟨199, 3, by norm_num, by norm_num⟩
  · exact ⟨211, 2, by norm_num, by norm_num⟩
  · exact ⟨149, 6, by norm_num, by norm_num⟩
  · exact ⟨223, 0, by norm_num, by norm_num⟩
  · exact ⟨223, 1, by norm_num, by norm_num⟩
  · exact ⟨227, 0, by norm_num, by norm_num⟩
  · exact ⟨229, 0, by norm_num, by norm_num⟩
  · exact ⟨229, 1, by norm_num, by norm_num⟩
  · exact ⟨233, 0, by norm_num, by norm_num⟩
  · exact ⟨233, 1, by norm_num, by norm_num⟩
  · exact ⟨229, 2, by norm_num, by norm_num⟩
  · exact ⟨239, 0, by norm_num, by norm_num⟩
  · exact ⟨241, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange73To121 (k : ℕ) (hl : 73 ≤ k) (hr : k < 121) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 97
  · exact statementRange73To97 k hl h
  · exact statementRange97To121 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange121To145 (k : ℕ) (hl : 121 ≤ k) (hr : k < 145) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨241, 1, by norm_num, by norm_num⟩
  · exact ⟨227, 3, by norm_num, by norm_num⟩
  · exact ⟨239, 2, by norm_num, by norm_num⟩
  · exact ⟨241, 2, by norm_num, by norm_num⟩
  · exact ⟨251, 0, by norm_num, by norm_num⟩
  · exact ⟨251, 1, by norm_num, by norm_num⟩
  · exact ⟨223, 4, by norm_num, by norm_num⟩
  · exact ⟨257, 0, by norm_num, by norm_num⟩
  · exact ⟨257, 1, by norm_num, by norm_num⟩
  · exact ⟨229, 4, by norm_num, by norm_num⟩
  · exact ⟨263, 0, by norm_num, by norm_num⟩
  · exact ⟨263, 1, by norm_num, by norm_num⟩
  · exact ⟨139, 8, by norm_num, by norm_num⟩
  · exact ⟨269, 0, by norm_num, by norm_num⟩
  · exact ⟨271, 0, by norm_num, by norm_num⟩
  · exact ⟨271, 1, by norm_num, by norm_num⟩
  · exact ⟨257, 3, by norm_num, by norm_num⟩
  · exact ⟨277, 0, by norm_num, by norm_num⟩
  · exact ⟨277, 1, by norm_num, by norm_num⟩
  · exact ⟨281, 0, by norm_num, by norm_num⟩
  · exact ⟨283, 0, by norm_num, by norm_num⟩
  · exact ⟨283, 1, by norm_num, by norm_num⟩
  · exact ⟨269, 3, by norm_num, by norm_num⟩
  · exact ⟨281, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange145To169 (k : ℕ) (hl : 145 ≤ k) (hr : k < 169) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨283, 2, by norm_num, by norm_num⟩
  · exact ⟨293, 0, by norm_num, by norm_num⟩
  · exact ⟨293, 1, by norm_num, by norm_num⟩
  · exact ⟨199, 7, by norm_num, by norm_num⟩
  · exact ⟨281, 3, by norm_num, by norm_num⟩
  · exact ⟨293, 2, by norm_num, by norm_num⟩
  · exact ⟨271, 4, by norm_num, by norm_num⟩
  · exact ⟨233, 6, by norm_num, by norm_num⟩
  · exact ⟨307, 0, by norm_num, by norm_num⟩
  · exact ⟨307, 1, by norm_num, by norm_num⟩
  · exact ⟨311, 0, by norm_num, by norm_num⟩
  · exact ⟨313, 0, by norm_num, by norm_num⟩
  · exact ⟨313, 1, by norm_num, by norm_num⟩
  · exact ⟨317, 0, by norm_num, by norm_num⟩
  · exact ⟨317, 1, by norm_num, by norm_num⟩
  · exact ⟨313, 2, by norm_num, by norm_num⟩
  · exact ⟨251, 6, by norm_num, by norm_num⟩
  · exact ⟨317, 2, by norm_num, by norm_num⟩
  · exact ⟨277, 5, by norm_num, by norm_num⟩
  · exact ⟨311, 3, by norm_num, by norm_num⟩
  · exact ⟨331, 0, by norm_num, by norm_num⟩
  · exact ⟨331, 1, by norm_num, by norm_num⟩
  · exact ⟨317, 3, by norm_num, by norm_num⟩
  · exact ⟨337, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange121To169 (k : ℕ) (hl : 121 ≤ k) (hr : k < 169) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 145
  · exact statementRange121To145 k hl h
  · exact statementRange145To169 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange73To169 (k : ℕ) (hl : 73 ≤ k) (hr : k < 169) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 121
  · exact statementRange73To121 k hl h
  · exact statementRange121To169 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1To169 (k : ℕ) (hl : 1 ≤ k) (hr : k < 169) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 73
  · exact statementRange1To73 k hl h
  · exact statementRange73To169 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange169To193 (k : ℕ) (hl : 169 ≤ k) (hr : k < 193) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨337, 1, by norm_num, by norm_num⟩
  · exact ⟨269, 6, by norm_num, by norm_num⟩
  · exact ⟨311, 4, by norm_num, by norm_num⟩
  · exact ⟨337, 2, by norm_num, by norm_num⟩
  · exact ⟨347, 0, by norm_num, by norm_num⟩
  · exact ⟨349, 0, by norm_num, by norm_num⟩
  · exact ⟨349, 1, by norm_num, by norm_num⟩
  · exact ⟨353, 0, by norm_num, by norm_num⟩
  · exact ⟨353, 1, by norm_num, by norm_num⟩
  · exact ⟨349, 2, by norm_num, by norm_num⟩
  · exact ⟨359, 0, by norm_num, by norm_num⟩
  · exact ⟨359, 1, by norm_num, by norm_num⟩
  · exact ⟨331, 4, by norm_num, by norm_num⟩
  · exact ⟨347, 3, by norm_num, by norm_num⟩
  · exact ⟨367, 0, by norm_num, by norm_num⟩
  · exact ⟨367, 1, by norm_num, by norm_num⟩
  · exact ⟨353, 3, by norm_num, by norm_num⟩
  · exact ⟨373, 0, by norm_num, by norm_num⟩
  · exact ⟨373, 1, by norm_num, by norm_num⟩
  · exact ⟨359, 3, by norm_num, by norm_num⟩
  · exact ⟨379, 0, by norm_num, by norm_num⟩
  · exact ⟨379, 1, by norm_num, by norm_num⟩
  · exact ⟨383, 0, by norm_num, by norm_num⟩
  · exact ⟨383, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange193To217 (k : ℕ) (hl : 193 ≤ k) (hr : k < 217) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨379, 2, by norm_num, by norm_num⟩
  · exact ⟨389, 0, by norm_num, by norm_num⟩
  · exact ⟨389, 1, by norm_num, by norm_num⟩
  · exact ⟨193, 10, by norm_num, by norm_num⟩
  · exact ⟨233, 9, by norm_num, by norm_num⟩
  · exact ⟨397, 0, by norm_num, by norm_num⟩
  · exact ⟨397, 1, by norm_num, by norm_num⟩
  · exact ⟨401, 0, by norm_num, by norm_num⟩
  · exact ⟨401, 1, by norm_num, by norm_num⟩
  · exact ⟨397, 2, by norm_num, by norm_num⟩
  · exact ⟨389, 3, by norm_num, by norm_num⟩
  · exact ⟨409, 0, by norm_num, by norm_num⟩
  · exact ⟨409, 1, by norm_num, by norm_num⟩
  · exact ⟨251, 9, by norm_num, by norm_num⟩
  · exact ⟨397, 3, by norm_num, by norm_num⟩
  · exact ⟨409, 2, by norm_num, by norm_num⟩
  · exact ⟨419, 0, by norm_num, by norm_num⟩
  · exact ⟨421, 0, by norm_num, by norm_num⟩
  · exact ⟨421, 1, by norm_num, by norm_num⟩
  · exact ⟨353, 6, by norm_num, by norm_num⟩
  · exact ⟨419, 2, by norm_num, by norm_num⟩
  · exact ⟨421, 2, by norm_num, by norm_num⟩
  · exact ⟨431, 0, by norm_num, by norm_num⟩
  · exact ⟨433, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange169To217 (k : ℕ) (hl : 169 ≤ k) (hr : k < 217) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 193
  · exact statementRange169To193 k hl h
  · exact statementRange193To217 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange217To241 (k : ℕ) (hl : 217 ≤ k) (hr : k < 241) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨433, 1, by norm_num, by norm_num⟩
  · exact ⟨419, 3, by norm_num, by norm_num⟩
  · exact ⟨439, 0, by norm_num, by norm_num⟩
  · exact ⟨439, 1, by norm_num, by norm_num⟩
  · exact ⟨443, 0, by norm_num, by norm_num⟩
  · exact ⟨443, 1, by norm_num, by norm_num⟩
  · exact ⟨439, 2, by norm_num, by norm_num⟩
  · exact ⟨449, 0, by norm_num, by norm_num⟩
  · exact ⟨449, 1, by norm_num, by norm_num⟩
  · exact ⟨421, 4, by norm_num, by norm_num⟩
  · exact ⟨383, 6, by norm_num, by norm_num⟩
  · exact ⟨457, 0, by norm_num, by norm_num⟩
  · exact ⟨457, 1, by norm_num, by norm_num⟩
  · exact ⟨461, 0, by norm_num, by norm_num⟩
  · exact ⟨463, 0, by norm_num, by norm_num⟩
  · exact ⟨463, 1, by norm_num, by norm_num⟩
  · exact ⟨467, 0, by norm_num, by norm_num⟩
  · exact ⟨467, 1, by norm_num, by norm_num⟩
  · exact ⟨463, 2, by norm_num, by norm_num⟩
  · exact ⟨401, 6, by norm_num, by norm_num⟩
  · exact ⟨467, 2, by norm_num, by norm_num⟩
  · exact ⟨379, 7, by norm_num, by norm_num⟩
  · exact ⟨479, 0, by norm_num, by norm_num⟩
  · exact ⟨479, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange241To265 (k : ℕ) (hl : 241 ≤ k) (hr : k < 265) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨433, 5, by norm_num, by norm_num⟩
  · exact ⟨467, 3, by norm_num, by norm_num⟩
  · exact ⟨487, 0, by norm_num, by norm_num⟩
  · exact ⟨487, 1, by norm_num, by norm_num⟩
  · exact ⟨491, 0, by norm_num, by norm_num⟩
  · exact ⟨491, 1, by norm_num, by norm_num⟩
  · exact ⟨487, 2, by norm_num, by norm_num⟩
  · exact ⟨479, 3, by norm_num, by norm_num⟩
  · exact ⟨499, 0, by norm_num, by norm_num⟩
  · exact ⟨499, 1, by norm_num, by norm_num⟩
  · exact ⟨503, 0, by norm_num, by norm_num⟩
  · exact ⟨503, 1, by norm_num, by norm_num⟩
  · exact ⟨499, 2, by norm_num, by norm_num⟩
  · exact ⟨509, 0, by norm_num, by norm_num⟩
  · exact ⟨509, 1, by norm_num, by norm_num⟩
  · exact ⟨463, 5, by norm_num, by norm_num⟩
  · exact ⟨443, 6, by norm_num, by norm_num⟩
  · exact ⟨509, 2, by norm_num, by norm_num⟩
  · exact ⟨487, 4, by norm_num, by norm_num⟩
  · exact ⟨521, 0, by norm_num, by norm_num⟩
  · exact ⟨523, 0, by norm_num, by norm_num⟩
  · exact ⟨523, 1, by norm_num, by norm_num⟩
  · exact ⟨509, 3, by norm_num, by norm_num⟩
  · exact ⟨521, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange217To265 (k : ℕ) (hl : 217 ≤ k) (hr : k < 265) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 241
  · exact statementRange217To241 k hl h
  · exact statementRange241To265 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange169To265 (k : ℕ) (hl : 169 ≤ k) (hr : k < 265) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 217
  · exact statementRange169To217 k hl h
  · exact statementRange217To265 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange265To289 (k : ℕ) (hl : 265 ≤ k) (hr : k < 289) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨523, 2, by norm_num, by norm_num⟩
  · exact ⟨461, 6, by norm_num, by norm_num⟩
  · exact ⟨503, 4, by norm_num, by norm_num⟩
  · exact ⟨487, 5, by norm_num, by norm_num⟩
  · exact ⟨521, 3, by norm_num, by norm_num⟩
  · exact ⟨541, 0, by norm_num, by norm_num⟩
  · exact ⟨541, 1, by norm_num, by norm_num⟩
  · exact ⟨383, 9, by norm_num, by norm_num⟩
  · exact ⟨547, 0, by norm_num, by norm_num⟩
  · exact ⟨547, 1, by norm_num, by norm_num⟩
  · exact ⟨479, 6, by norm_num, by norm_num⟩
  · exact ⟨521, 4, by norm_num, by norm_num⟩
  · exact ⟨547, 2, by norm_num, by norm_num⟩
  · exact ⟨557, 0, by norm_num, by norm_num⟩
  · exact ⟨557, 1, by norm_num, by norm_num⟩
  · exact ⟨463, 7, by norm_num, by norm_num⟩
  · exact ⟨563, 0, by norm_num, by norm_num⟩
  · exact ⟨563, 1, by norm_num, by norm_num⟩
  · exact ⟨439, 8, by norm_num, by norm_num⟩
  · exact ⟨569, 0, by norm_num, by norm_num⟩
  · exact ⟨571, 0, by norm_num, by norm_num⟩
  · exact ⟨571, 1, by norm_num, by norm_num⟩
  · exact ⟨557, 3, by norm_num, by norm_num⟩
  · exact ⟨577, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange289To313 (k : ℕ) (hl : 289 ≤ k) (hr : k < 313) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨577, 1, by norm_num, by norm_num⟩
  · exact ⟨563, 3, by norm_num, by norm_num⟩
  · exact ⟨421, 9, by norm_num, by norm_num⟩
  · exact ⟨577, 2, by norm_num, by norm_num⟩
  · exact ⟨587, 0, by norm_num, by norm_num⟩
  · exact ⟨587, 1, by norm_num, by norm_num⟩
  · exact ⟨541, 5, by norm_num, by norm_num⟩
  · exact ⟨593, 0, by norm_num, by norm_num⟩
  · exact ⟨593, 1, by norm_num, by norm_num⟩
  · exact ⟨547, 5, by norm_num, by norm_num⟩
  · exact ⟨599, 0, by norm_num, by norm_num⟩
  · exact ⟨601, 0, by norm_num, by norm_num⟩
  · exact ⟨601, 1, by norm_num, by norm_num⟩
  · exact ⟨587, 3, by norm_num, by norm_num⟩
  · exact ⟨607, 0, by norm_num, by norm_num⟩
  · exact ⟨607, 1, by norm_num, by norm_num⟩
  · exact ⟨593, 3, by norm_num, by norm_num⟩
  · exact ⟨613, 0, by norm_num, by norm_num⟩
  · exact ⟨613, 1, by norm_num, by norm_num⟩
  · exact ⟨617, 0, by norm_num, by norm_num⟩
  · exact ⟨619, 0, by norm_num, by norm_num⟩
  · exact ⟨619, 1, by norm_num, by norm_num⟩
  · exact ⟨461, 9, by norm_num, by norm_num⟩
  · exact ⟨617, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange265To313 (k : ℕ) (hl : 265 ≤ k) (hr : k < 313) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 289
  · exact statementRange265To289 k hl h
  · exact statementRange289To313 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange313To337 (k : ℕ) (hl : 313 ≤ k) (hr : k < 337) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨619, 2, by norm_num, by norm_num⟩
  · exact ⟨557, 6, by norm_num, by norm_num⟩
  · exact ⟨631, 0, by norm_num, by norm_num⟩
  · exact ⟨631, 1, by norm_num, by norm_num⟩
  · exact ⟨617, 3, by norm_num, by norm_num⟩
  · exact ⟨619, 3, by norm_num, by norm_num⟩
  · exact ⟨631, 2, by norm_num, by norm_num⟩
  · exact ⟨641, 0, by norm_num, by norm_num⟩
  · exact ⟨643, 0, by norm_num, by norm_num⟩
  · exact ⟨643, 1, by norm_num, by norm_num⟩
  · exact ⟨647, 0, by norm_num, by norm_num⟩
  · exact ⟨647, 1, by norm_num, by norm_num⟩
  · exact ⟨643, 2, by norm_num, by norm_num⟩
  · exact ⟨653, 0, by norm_num, by norm_num⟩
  · exact ⟨653, 1, by norm_num, by norm_num⟩
  · exact ⟨607, 5, by norm_num, by norm_num⟩
  · exact ⟨659, 0, by norm_num, by norm_num⟩
  · exact ⟨661, 0, by norm_num, by norm_num⟩
  · exact ⟨661, 1, by norm_num, by norm_num⟩
  · exact ⟨647, 3, by norm_num, by norm_num⟩
  · exact ⟨659, 2, by norm_num, by norm_num⟩
  · exact ⟨661, 2, by norm_num, by norm_num⟩
  · exact ⟨653, 3, by norm_num, by norm_num⟩
  · exact ⟨673, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange337To361 (k : ℕ) (hl : 337 ≤ k) (hr : k < 361) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨673, 1, by norm_num, by norm_num⟩
  · exact ⟨677, 0, by norm_num, by norm_num⟩
  · exact ⟨677, 1, by norm_num, by norm_num⟩
  · exact ⟨673, 2, by norm_num, by norm_num⟩
  · exact ⟨683, 0, by norm_num, by norm_num⟩
  · exact ⟨683, 1, by norm_num, by norm_num⟩
  · exact ⟨487, 10, by norm_num, by norm_num⟩
  · exact ⟨617, 6, by norm_num, by norm_num⟩
  · exact ⟨691, 0, by norm_num, by norm_num⟩
  · exact ⟨691, 1, by norm_num, by norm_num⟩
  · exact ⟨677, 3, by norm_num, by norm_num⟩
  · exact ⟨647, 5, by norm_num, by norm_num⟩
  · exact ⟨691, 2, by norm_num, by norm_num⟩
  · exact ⟨701, 0, by norm_num, by norm_num⟩
  · exact ⟨701, 1, by norm_num, by norm_num⟩
  · exact ⟨673, 4, by norm_num, by norm_num⟩
  · exact ⟨419, 12, by norm_num, by norm_num⟩
  · exact ⟨709, 0, by norm_num, by norm_num⟩
  · exact ⟨709, 1, by norm_num, by norm_num⟩
  · exact ⟨641, 6, by norm_num, by norm_num⟩
  · exact ⟨683, 4, by norm_num, by norm_num⟩
  · exact ⟨709, 2, by norm_num, by norm_num⟩
  · exact ⟨719, 0, by norm_num, by norm_num⟩
  · exact ⟨719, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange313To361 (k : ℕ) (hl : 313 ≤ k) (hr : k < 361) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 337
  · exact statementRange313To337 k hl h
  · exact statementRange337To361 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange265To361 (k : ℕ) (hl : 265 ≤ k) (hr : k < 361) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 313
  · exact statementRange265To313 k hl h
  · exact statementRange313To361 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange169To361 (k : ℕ) (hl : 169 ≤ k) (hr : k < 361) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 265
  · exact statementRange169To265 k hl h
  · exact statementRange265To361 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1To361 (k : ℕ) (hl : 1 ≤ k) (hr : k < 361) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 169
  · exact statementRange1To169 k hl h
  · exact statementRange169To361 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange361To385 (k : ℕ) (hl : 361 ≤ k) (hr : k < 385) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨691, 4, by norm_num, by norm_num⟩
  · exact ⟨653, 6, by norm_num, by norm_num⟩
  · exact ⟨727, 0, by norm_num, by norm_num⟩
  · exact ⟨727, 1, by norm_num, by norm_num⟩
  · exact ⟨659, 6, by norm_num, by norm_num⟩
  · exact ⟨733, 0, by norm_num, by norm_num⟩
  · exact ⟨733, 1, by norm_num, by norm_num⟩
  · exact ⟨719, 3, by norm_num, by norm_num⟩
  · exact ⟨739, 0, by norm_num, by norm_num⟩
  · exact ⟨739, 1, by norm_num, by norm_num⟩
  · exact ⟨743, 0, by norm_num, by norm_num⟩
  · exact ⟨743, 1, by norm_num, by norm_num⟩
  · exact ⟨739, 2, by norm_num, by norm_num⟩
  · exact ⟨677, 6, by norm_num, by norm_num⟩
  · exact ⟨751, 0, by norm_num, by norm_num⟩
  · exact ⟨751, 1, by norm_num, by norm_num⟩
  · exact ⟨683, 6, by norm_num, by norm_num⟩
  · exact ⟨757, 0, by norm_num, by norm_num⟩
  · exact ⟨757, 1, by norm_num, by norm_num⟩
  · exact ⟨761, 0, by norm_num, by norm_num⟩
  · exact ⟨761, 1, by norm_num, by norm_num⟩
  · exact ⟨757, 2, by norm_num, by norm_num⟩
  · exact ⟨479, 12, by norm_num, by norm_num⟩
  · exact ⟨769, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange385To409 (k : ℕ) (hl : 385 ≤ k) (hr : k < 409) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨769, 1, by norm_num, by norm_num⟩
  · exact ⟨773, 0, by norm_num, by norm_num⟩
  · exact ⟨773, 1, by norm_num, by norm_num⟩
  · exact ⟨769, 2, by norm_num, by norm_num⟩
  · exact ⟨761, 3, by norm_num, by norm_num⟩
  · exact ⟨773, 2, by norm_num, by norm_num⟩
  · exact ⟨751, 4, by norm_num, by norm_num⟩
  · exact ⟨137, 18, by norm_num, by norm_num⟩
  · exact ⟨787, 0, by norm_num, by norm_num⟩
  · exact ⟨787, 1, by norm_num, by norm_num⟩
  · exact ⟨773, 3, by norm_num, by norm_num⟩
  · exact ⟨761, 4, by norm_num, by norm_num⟩
  · exact ⟨787, 2, by norm_num, by norm_num⟩
  · exact ⟨797, 0, by norm_num, by norm_num⟩
  · exact ⟨797, 1, by norm_num, by norm_num⟩
  · exact ⟨769, 4, by norm_num, by norm_num⟩
  · exact ⟨641, 9, by norm_num, by norm_num⟩
  · exact ⟨797, 2, by norm_num, by norm_num⟩
  · exact ⟨757, 5, by norm_num, by norm_num⟩
  · exact ⟨809, 0, by norm_num, by norm_num⟩
  · exact ⟨811, 0, by norm_num, by norm_num⟩
  · exact ⟨811, 1, by norm_num, by norm_num⟩
  · exact ⟨797, 3, by norm_num, by norm_num⟩
  · exact ⟨809, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange409To433 (k : ℕ) (hl : 409 ≤ k) (hr : k < 433) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨811, 2, by norm_num, by norm_num⟩
  · exact ⟨821, 0, by norm_num, by norm_num⟩
  · exact ⟨823, 0, by norm_num, by norm_num⟩
  · exact ⟨823, 1, by norm_num, by norm_num⟩
  · exact ⟨827, 0, by norm_num, by norm_num⟩
  · exact ⟨829, 0, by norm_num, by norm_num⟩
  · exact ⟨829, 1, by norm_num, by norm_num⟩
  · exact ⟨761, 6, by norm_num, by norm_num⟩
  · exact ⟨827, 2, by norm_num, by norm_num⟩
  · exact ⟨829, 2, by norm_num, by norm_num⟩
  · exact ⟨839, 0, by norm_num, by norm_num⟩
  · exact ⟨839, 1, by norm_num, by norm_num⟩
  · exact ⟨811, 4, by norm_num, by norm_num⟩
  · exact ⟨827, 3, by norm_num, by norm_num⟩
  · exact ⟨839, 2, by norm_num, by norm_num⟩
  · exact ⟨751, 7, by norm_num, by norm_num⟩
  · exact ⟨563, 12, by norm_num, by norm_num⟩
  · exact ⟨853, 0, by norm_num, by norm_num⟩
  · exact ⟨853, 1, by norm_num, by norm_num⟩
  · exact ⟨857, 0, by norm_num, by norm_num⟩
  · exact ⟨859, 0, by norm_num, by norm_num⟩
  · exact ⟨859, 1, by norm_num, by norm_num⟩
  · exact ⟨863, 0, by norm_num, by norm_num⟩
  · exact ⟨863, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange385To433 (k : ℕ) (hl : 385 ≤ k) (hr : k < 433) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 409
  · exact statementRange385To409 k hl h
  · exact statementRange409To433 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange361To433 (k : ℕ) (hl : 361 ≤ k) (hr : k < 433) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 385
  · exact statementRange361To385 k hl h
  · exact statementRange385To433 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange433To457 (k : ℕ) (hl : 433 ≤ k) (hr : k < 457) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨859, 2, by norm_num, by norm_num⟩
  · exact ⟨797, 6, by norm_num, by norm_num⟩
  · exact ⟨863, 2, by norm_num, by norm_num⟩
  · exact ⟨823, 5, by norm_num, by norm_num⟩
  · exact ⟨857, 3, by norm_num, by norm_num⟩
  · exact ⟨877, 0, by norm_num, by norm_num⟩
  · exact ⟨877, 1, by norm_num, by norm_num⟩
  · exact ⟨881, 0, by norm_num, by norm_num⟩
  · exact ⟨883, 0, by norm_num, by norm_num⟩
  · exact ⟨883, 1, by norm_num, by norm_num⟩
  · exact ⟨887, 0, by norm_num, by norm_num⟩
  · exact ⟨887, 1, by norm_num, by norm_num⟩
  · exact ⟨883, 2, by norm_num, by norm_num⟩
  · exact ⟨821, 6, by norm_num, by norm_num⟩
  · exact ⟨887, 2, by norm_num, by norm_num⟩
  · exact ⟨769, 8, by norm_num, by norm_num⟩
  · exact ⟨881, 3, by norm_num, by norm_num⟩
  · exact ⟨883, 3, by norm_num, by norm_num⟩
  · exact ⟨853, 5, by norm_num, by norm_num⟩
  · exact ⟨887, 3, by norm_num, by norm_num⟩
  · exact ⟨907, 0, by norm_num, by norm_num⟩
  · exact ⟨907, 1, by norm_num, by norm_num⟩
  · exact ⟨911, 0, by norm_num, by norm_num⟩
  · exact ⟨911, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange457To481 (k : ℕ) (hl : 457 ≤ k) (hr : k < 481) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨907, 2, by norm_num, by norm_num⟩
  · exact ⟨467, 15, by norm_num, by norm_num⟩
  · exact ⟨919, 0, by norm_num, by norm_num⟩
  · exact ⟨919, 1, by norm_num, by norm_num⟩
  · exact ⟨761, 9, by norm_num, by norm_num⟩
  · exact ⟨907, 3, by norm_num, by norm_num⟩
  · exact ⟨919, 2, by norm_num, by norm_num⟩
  · exact ⟨929, 0, by norm_num, by norm_num⟩
  · exact ⟨929, 1, by norm_num, by norm_num⟩
  · exact ⟨883, 5, by norm_num, by norm_num⟩
  · exact ⟨863, 6, by norm_num, by norm_num⟩
  · exact ⟨937, 0, by norm_num, by norm_num⟩
  · exact ⟨937, 1, by norm_num, by norm_num⟩
  · exact ⟨941, 0, by norm_num, by norm_num⟩
  · exact ⟨941, 1, by norm_num, by norm_num⟩
  · exact ⟨937, 2, by norm_num, by norm_num⟩
  · exact ⟨947, 0, by norm_num, by norm_num⟩
  · exact ⟨947, 1, by norm_num, by norm_num⟩
  · exact ⟨919, 4, by norm_num, by norm_num⟩
  · exact ⟨953, 0, by norm_num, by norm_num⟩
  · exact ⟨953, 1, by norm_num, by norm_num⟩
  · exact ⟨907, 5, by norm_num, by norm_num⟩
  · exact ⟨941, 3, by norm_num, by norm_num⟩
  · exact ⟨953, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange433To481 (k : ℕ) (hl : 433 ≤ k) (hr : k < 481) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 457
  · exact statementRange433To457 k hl h
  · exact statementRange457To481 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange481To505 (k : ℕ) (hl : 481 ≤ k) (hr : k < 505) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨571, 14, by norm_num, by norm_num⟩
  · exact ⟨947, 3, by norm_num, by norm_num⟩
  · exact ⟨967, 0, by norm_num, by norm_num⟩
  · exact ⟨967, 1, by norm_num, by norm_num⟩
  · exact ⟨971, 0, by norm_num, by norm_num⟩
  · exact ⟨971, 1, by norm_num, by norm_num⟩
  · exact ⟨967, 2, by norm_num, by norm_num⟩
  · exact ⟨977, 0, by norm_num, by norm_num⟩
  · exact ⟨977, 1, by norm_num, by norm_num⟩
  · exact ⟨883, 7, by norm_num, by norm_num⟩
  · exact ⟨983, 0, by norm_num, by norm_num⟩
  · exact ⟨983, 1, by norm_num, by norm_num⟩
  · exact ⟨937, 5, by norm_num, by norm_num⟩
  · exact ⟨971, 3, by norm_num, by norm_num⟩
  · exact ⟨991, 0, by norm_num, by norm_num⟩
  · exact ⟨991, 1, by norm_num, by norm_num⟩
  · exact ⟨977, 3, by norm_num, by norm_num⟩
  · exact ⟨997, 0, by norm_num, by norm_num⟩
  · exact ⟨997, 1, by norm_num, by norm_num⟩
  · exact ⟨983, 3, by norm_num, by norm_num⟩
  · exact ⟨971, 4, by norm_num, by norm_num⟩
  · exact ⟨997, 2, by norm_num, by norm_num⟩
  · exact ⟨719, 12, by norm_num, by norm_num⟩
  · exact ⟨1009, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange505To529 (k : ℕ) (hl : 505 ≤ k) (hr : k < 529) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1009, 1, by norm_num, by norm_num⟩
  · exact ⟨1013, 0, by norm_num, by norm_num⟩
  · exact ⟨1013, 1, by norm_num, by norm_num⟩
  · exact ⟨1009, 2, by norm_num, by norm_num⟩
  · exact ⟨1019, 0, by norm_num, by norm_num⟩
  · exact ⟨1021, 0, by norm_num, by norm_num⟩
  · exact ⟨1021, 1, by norm_num, by norm_num⟩
  · exact ⟨953, 6, by norm_num, by norm_num⟩
  · exact ⟨1019, 2, by norm_num, by norm_num⟩
  · exact ⟨1021, 2, by norm_num, by norm_num⟩
  · exact ⟨1031, 0, by norm_num, by norm_num⟩
  · exact ⟨1033, 0, by norm_num, by norm_num⟩
  · exact ⟨1033, 1, by norm_num, by norm_num⟩
  · exact ⟨1019, 3, by norm_num, by norm_num⟩
  · exact ⟨1039, 0, by norm_num, by norm_num⟩
  · exact ⟨1039, 1, by norm_num, by norm_num⟩
  · exact ⟨971, 6, by norm_num, by norm_num⟩
  · exact ⟨1013, 4, by norm_num, by norm_num⟩
  · exact ⟨1039, 2, by norm_num, by norm_num⟩
  · exact ⟨1049, 0, by norm_num, by norm_num⟩
  · exact ⟨1051, 0, by norm_num, by norm_num⟩
  · exact ⟨1051, 1, by norm_num, by norm_num⟩
  · exact ⟨983, 6, by norm_num, by norm_num⟩
  · exact ⟨1049, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange481To529 (k : ℕ) (hl : 481 ≤ k) (hr : k < 529) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 505
  · exact statementRange481To505 k hl h
  · exact statementRange505To529 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange433To529 (k : ℕ) (hl : 433 ≤ k) (hr : k < 529) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 481
  · exact statementRange433To481 k hl h
  · exact statementRange481To529 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange361To529 (k : ℕ) (hl : 361 ≤ k) (hr : k < 529) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 433
  · exact statementRange361To433 k hl h
  · exact statementRange433To529 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange529To553 (k : ℕ) (hl : 529 ≤ k) (hr : k < 553) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1051, 2, by norm_num, by norm_num⟩
  · exact ⟨1061, 0, by norm_num, by norm_num⟩
  · exact ⟨1063, 0, by norm_num, by norm_num⟩
  · exact ⟨1063, 1, by norm_num, by norm_num⟩
  · exact ⟨1049, 3, by norm_num, by norm_num⟩
  · exact ⟨1069, 0, by norm_num, by norm_num⟩
  · exact ⟨1069, 1, by norm_num, by norm_num⟩
  · exact ⟨911, 9, by norm_num, by norm_num⟩
  · exact ⟨977, 7, by norm_num, by norm_num⟩
  · exact ⟨1069, 2, by norm_num, by norm_num⟩
  · exact ⟨1061, 3, by norm_num, by norm_num⟩
  · exact ⟨1063, 3, by norm_num, by norm_num⟩
  · exact ⟨1051, 4, by norm_num, by norm_num⟩
  · exact ⟨1013, 6, by norm_num, by norm_num⟩
  · exact ⟨1087, 0, by norm_num, by norm_num⟩
  · exact ⟨1087, 1, by norm_num, by norm_num⟩
  · exact ⟨1091, 0, by norm_num, by norm_num⟩
  · exact ⟨1093, 0, by norm_num, by norm_num⟩
  · exact ⟨1093, 1, by norm_num, by norm_num⟩
  · exact ⟨1097, 0, by norm_num, by norm_num⟩
  · exact ⟨1097, 1, by norm_num, by norm_num⟩
  · exact ⟨1093, 2, by norm_num, by norm_num⟩
  · exact ⟨1103, 0, by norm_num, by norm_num⟩
  · exact ⟨1103, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange553To577 (k : ℕ) (hl : 553 ≤ k) (hr : k < 577) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1009, 7, by norm_num, by norm_num⟩
  · exact ⟨1109, 0, by norm_num, by norm_num⟩
  · exact ⟨1109, 1, by norm_num, by norm_num⟩
  · exact ⟨1063, 5, by norm_num, by norm_num⟩
  · exact ⟨1097, 3, by norm_num, by norm_num⟩
  · exact ⟨1117, 0, by norm_num, by norm_num⟩
  · exact ⟨1117, 1, by norm_num, by norm_num⟩
  · exact ⟨1103, 3, by norm_num, by norm_num⟩
  · exact ⟨1123, 0, by norm_num, by norm_num⟩
  · exact ⟨1123, 1, by norm_num, by norm_num⟩
  · exact ⟨1109, 3, by norm_num, by norm_num⟩
  · exact ⟨1129, 0, by norm_num, by norm_num⟩
  · exact ⟨1129, 1, by norm_num, by norm_num⟩
  · exact ⟨1061, 6, by norm_num, by norm_num⟩
  · exact ⟨1117, 3, by norm_num, by norm_num⟩
  · exact ⟨1129, 2, by norm_num, by norm_num⟩
  · exact ⟨977, 9, by norm_num, by norm_num⟩
  · exact ⟨1123, 3, by norm_num, by norm_num⟩
  · exact ⟨1093, 5, by norm_num, by norm_num⟩
  · exact ⟨983, 9, by norm_num, by norm_num⟩
  · exact ⟨1129, 3, by norm_num, by norm_num⟩
  · exact ⟨1117, 4, by norm_num, by norm_num⟩
  · exact ⟨1151, 0, by norm_num, by norm_num⟩
  · exact ⟨1153, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange529To577 (k : ℕ) (hl : 529 ≤ k) (hr : k < 577) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 553
  · exact statementRange529To553 k hl h
  · exact statementRange553To577 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange577To601 (k : ℕ) (hl : 577 ≤ k) (hr : k < 601) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1153, 1, by norm_num, by norm_num⟩
  · exact ⟨509, 18, by norm_num, by norm_num⟩
  · exact ⟨1151, 2, by norm_num, by norm_num⟩
  · exact ⟨1153, 2, by norm_num, by norm_num⟩
  · exact ⟨1163, 0, by norm_num, by norm_num⟩
  · exact ⟨1163, 1, by norm_num, by norm_num⟩
  · exact ⟨1117, 5, by norm_num, by norm_num⟩
  · exact ⟨1151, 3, by norm_num, by norm_num⟩
  · exact ⟨1171, 0, by norm_num, by norm_num⟩
  · exact ⟨1171, 1, by norm_num, by norm_num⟩
  · exact ⟨1103, 6, by norm_num, by norm_num⟩
  · exact ⟨1049, 8, by norm_num, by norm_num⟩
  · exact ⟨1171, 2, by norm_num, by norm_num⟩
  · exact ⟨1181, 0, by norm_num, by norm_num⟩
  · exact ⟨1181, 1, by norm_num, by norm_num⟩
  · exact ⟨1153, 4, by norm_num, by norm_num⟩
  · exact ⟨1187, 0, by norm_num, by norm_num⟩
  · exact ⟨1187, 1, by norm_num, by norm_num⟩
  · exact ⟨1093, 7, by norm_num, by norm_num⟩
  · exact ⟨1193, 0, by norm_num, by norm_num⟩
  · exact ⟨1193, 1, by norm_num, by norm_num⟩
  · exact ⟨1069, 8, by norm_num, by norm_num⟩
  · exact ⟨1181, 3, by norm_num, by norm_num⟩
  · exact ⟨1201, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange601To625 (k : ℕ) (hl : 601 ≤ k) (hr : k < 625) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1201, 1, by norm_num, by norm_num⟩
  · exact ⟨1187, 3, by norm_num, by norm_num⟩
  · exact ⟨1109, 7, by norm_num, by norm_num⟩
  · exact ⟨1201, 2, by norm_num, by norm_num⟩
  · exact ⟨1193, 3, by norm_num, by norm_num⟩
  · exact ⟨1213, 0, by norm_num, by norm_num⟩
  · exact ⟨1213, 1, by norm_num, by norm_num⟩
  · exact ⟨1217, 0, by norm_num, by norm_num⟩
  · exact ⟨1217, 1, by norm_num, by norm_num⟩
  · exact ⟨1213, 2, by norm_num, by norm_num⟩
  · exact ⟨1223, 0, by norm_num, by norm_num⟩
  · exact ⟨1223, 1, by norm_num, by norm_num⟩
  · exact ⟨1129, 7, by norm_num, by norm_num⟩
  · exact ⟨1229, 0, by norm_num, by norm_num⟩
  · exact ⟨1231, 0, by norm_num, by norm_num⟩
  · exact ⟨1231, 1, by norm_num, by norm_num⟩
  · exact ⟨1217, 3, by norm_num, by norm_num⟩
  · exact ⟨1237, 0, by norm_num, by norm_num⟩
  · exact ⟨1237, 1, by norm_num, by norm_num⟩
  · exact ⟨1223, 3, by norm_num, by norm_num⟩
  · exact ⟨1193, 5, by norm_num, by norm_num⟩
  · exact ⟨1237, 2, by norm_num, by norm_num⟩
  · exact ⟨1229, 3, by norm_num, by norm_num⟩
  · exact ⟨1249, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange577To625 (k : ℕ) (hl : 577 ≤ k) (hr : k < 625) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 601
  · exact statementRange577To601 k hl h
  · exact statementRange601To625 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange529To625 (k : ℕ) (hl : 529 ≤ k) (hr : k < 625) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 577
  · exact statementRange529To577 k hl h
  · exact statementRange577To625 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange625To649 (k : ℕ) (hl : 625 ≤ k) (hr : k < 649) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1249, 1, by norm_num, by norm_num⟩
  · exact ⟨1181, 6, by norm_num, by norm_num⟩
  · exact ⟨1237, 3, by norm_num, by norm_num⟩
  · exact ⟨1249, 2, by norm_num, by norm_num⟩
  · exact ⟨1259, 0, by norm_num, by norm_num⟩
  · exact ⟨1259, 1, by norm_num, by norm_num⟩
  · exact ⟨1231, 4, by norm_num, by norm_num⟩
  · exact ⟨1193, 6, by norm_num, by norm_num⟩
  · exact ⟨1259, 2, by norm_num, by norm_num⟩
  · exact ⟨1237, 4, by norm_num, by norm_num⟩
  · exact ⟨1109, 9, by norm_num, by norm_num⟩
  · exact ⟨1223, 5, by norm_num, by norm_num⟩
  · exact ⟨1033, 11, by norm_num, by norm_num⟩
  · exact ⟨1277, 0, by norm_num, by norm_num⟩
  · exact ⟨1279, 0, by norm_num, by norm_num⟩
  · exact ⟨1279, 1, by norm_num, by norm_num⟩
  · exact ⟨1283, 0, by norm_num, by norm_num⟩
  · exact ⟨1283, 1, by norm_num, by norm_num⟩
  · exact ⟨1279, 2, by norm_num, by norm_num⟩
  · exact ⟨1289, 0, by norm_num, by norm_num⟩
  · exact ⟨1291, 0, by norm_num, by norm_num⟩
  · exact ⟨1291, 1, by norm_num, by norm_num⟩
  · exact ⟨1277, 3, by norm_num, by norm_num⟩
  · exact ⟨1297, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange649To673 (k : ℕ) (hl : 649 ≤ k) (hr : k < 673) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1297, 1, by norm_num, by norm_num⟩
  · exact ⟨1301, 0, by norm_num, by norm_num⟩
  · exact ⟨1303, 0, by norm_num, by norm_num⟩
  · exact ⟨1303, 1, by norm_num, by norm_num⟩
  · exact ⟨1307, 0, by norm_num, by norm_num⟩
  · exact ⟨1307, 1, by norm_num, by norm_num⟩
  · exact ⟨1303, 2, by norm_num, by norm_num⟩
  · exact ⟨1151, 9, by norm_num, by norm_num⟩
  · exact ⟨1307, 2, by norm_num, by norm_num⟩
  · exact ⟨1117, 10, by norm_num, by norm_num⟩
  · exact ⟨1319, 0, by norm_num, by norm_num⟩
  · exact ⟨1321, 0, by norm_num, by norm_num⟩
  · exact ⟨1321, 1, by norm_num, by norm_num⟩
  · exact ⟨1307, 3, by norm_num, by norm_num⟩
  · exact ⟨1327, 0, by norm_num, by norm_num⟩
  · exact ⟨1327, 1, by norm_num, by norm_num⟩
  · exact ⟨1259, 6, by norm_num, by norm_num⟩
  · exact ⟨1301, 4, by norm_num, by norm_num⟩
  · exact ⟨1327, 2, by norm_num, by norm_num⟩
  · exact ⟨1319, 3, by norm_num, by norm_num⟩
  · exact ⟨1321, 3, by norm_num, by norm_num⟩
  · exact ⟨1291, 5, by norm_num, by norm_num⟩
  · exact ⟨1181, 9, by norm_num, by norm_num⟩
  · exact ⟨1327, 3, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange625To673 (k : ℕ) (hl : 625 ≤ k) (hr : k < 673) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 649
  · exact statementRange625To649 k hl h
  · exact statementRange649To673 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange673To697 (k : ℕ) (hl : 673 ≤ k) (hr : k < 697) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1297, 5, by norm_num, by norm_num⟩
  · exact ⟨1277, 6, by norm_num, by norm_num⟩
  · exact ⟨1319, 4, by norm_num, by norm_num⟩
  · exact ⟨1321, 4, by norm_num, by norm_num⟩
  · exact ⟨1283, 6, by norm_num, by norm_num⟩
  · exact ⟨1307, 5, by norm_num, by norm_num⟩
  · exact ⟨1327, 4, by norm_num, by norm_num⟩
  · exact ⟨1361, 0, by norm_num, by norm_num⟩
  · exact ⟨1361, 1, by norm_num, by norm_num⟩
  · exact ⟨1237, 8, by norm_num, by norm_num⟩
  · exact ⟨1367, 0, by norm_num, by norm_num⟩
  · exact ⟨1367, 1, by norm_num, by norm_num⟩
  · exact ⟨1321, 5, by norm_num, by norm_num⟩
  · exact ⟨1373, 0, by norm_num, by norm_num⟩
  · exact ⟨1373, 1, by norm_num, by norm_num⟩
  · exact ⟨1327, 5, by norm_num, by norm_num⟩
  · exact ⟨1361, 3, by norm_num, by norm_num⟩
  · exact ⟨1381, 0, by norm_num, by norm_num⟩
  · exact ⟨1381, 1, by norm_num, by norm_num⟩
  · exact ⟨1367, 3, by norm_num, by norm_num⟩
  · exact ⟨1289, 7, by norm_num, by norm_num⟩
  · exact ⟨1381, 2, by norm_num, by norm_num⟩
  · exact ⟨1373, 3, by norm_num, by norm_num⟩
  · exact ⟨1361, 4, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange697To721 (k : ℕ) (hl : 697 ≤ k) (hr : k < 721) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1297, 7, by norm_num, by norm_num⟩
  · exact ⟨1109, 12, by norm_num, by norm_num⟩
  · exact ⟨1399, 0, by norm_num, by norm_num⟩
  · exact ⟨1399, 1, by norm_num, by norm_num⟩
  · exact ⟨953, 15, by norm_num, by norm_num⟩
  · exact ⟨1373, 4, by norm_num, by norm_num⟩
  · exact ⟨1399, 2, by norm_num, by norm_num⟩
  · exact ⟨1409, 0, by norm_num, by norm_num⟩
  · exact ⟨1409, 1, by norm_num, by norm_num⟩
  · exact ⟨1381, 4, by norm_num, by norm_num⟩
  · exact ⟨263, 24, by norm_num, by norm_num⟩
  · exact ⟨1409, 2, by norm_num, by norm_num⟩
  · exact ⟨1321, 7, by norm_num, by norm_num⟩
  · exact ⟨1259, 9, by norm_num, by norm_num⟩
  · exact ⟨1423, 0, by norm_num, by norm_num⟩
  · exact ⟨1423, 1, by norm_num, by norm_num⟩
  · exact ⟨1427, 0, by norm_num, by norm_num⟩
  · exact ⟨1429, 0, by norm_num, by norm_num⟩
  · exact ⟨1429, 1, by norm_num, by norm_num⟩
  · exact ⟨1433, 0, by norm_num, by norm_num⟩
  · exact ⟨1433, 1, by norm_num, by norm_num⟩
  · exact ⟨1429, 2, by norm_num, by norm_num⟩
  · exact ⟨1439, 0, by norm_num, by norm_num⟩
  · exact ⟨1439, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange673To721 (k : ℕ) (hl : 673 ≤ k) (hr : k < 721) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 697
  · exact statementRange673To697 k hl h
  · exact statementRange697To721 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange625To721 (k : ℕ) (hl : 625 ≤ k) (hr : k < 721) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 673
  · exact statementRange625To673 k hl h
  · exact statementRange673To721 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange529To721 (k : ℕ) (hl : 529 ≤ k) (hr : k < 721) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 625
  · exact statementRange529To625 k hl h
  · exact statementRange625To721 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange361To721 (k : ℕ) (hl : 361 ≤ k) (hr : k < 721) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 529
  · exact statementRange361To529 k hl h
  · exact statementRange529To721 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1To721 (k : ℕ) (hl : 1 ≤ k) (hr : k < 721) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 361
  · exact statementRange1To361 k hl h
  · exact statementRange361To721 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange721To745 (k : ℕ) (hl : 721 ≤ k) (hr : k < 745) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1201, 11, by norm_num, by norm_num⟩
  · exact ⟨1427, 3, by norm_num, by norm_num⟩
  · exact ⟨1447, 0, by norm_num, by norm_num⟩
  · exact ⟨1447, 1, by norm_num, by norm_num⟩
  · exact ⟨1451, 0, by norm_num, by norm_num⟩
  · exact ⟨1453, 0, by norm_num, by norm_num⟩
  · exact ⟨1453, 1, by norm_num, by norm_num⟩
  · exact ⟨1439, 3, by norm_num, by norm_num⟩
  · exact ⟨1459, 0, by norm_num, by norm_num⟩
  · exact ⟨1459, 1, by norm_num, by norm_num⟩
  · exact ⟨1301, 9, by norm_num, by norm_num⟩
  · exact ⟨1447, 3, by norm_num, by norm_num⟩
  · exact ⟨1459, 2, by norm_num, by norm_num⟩
  · exact ⟨1451, 3, by norm_num, by norm_num⟩
  · exact ⟨1471, 0, by norm_num, by norm_num⟩
  · exact ⟨1471, 1, by norm_num, by norm_num⟩
  · exact ⟨1187, 12, by norm_num, by norm_num⟩
  · exact ⟨1459, 3, by norm_num, by norm_num⟩
  · exact ⟨1471, 2, by norm_num, by norm_num⟩
  · exact ⟨1481, 0, by norm_num, by norm_num⟩
  · exact ⟨1483, 0, by norm_num, by norm_num⟩
  · exact ⟨1483, 1, by norm_num, by norm_num⟩
  · exact ⟨1487, 0, by norm_num, by norm_num⟩
  · exact ⟨1489, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange745To769 (k : ℕ) (hl : 745 ≤ k) (hr : k < 769) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1489, 1, by norm_num, by norm_num⟩
  · exact ⟨1493, 0, by norm_num, by norm_num⟩
  · exact ⟨1493, 1, by norm_num, by norm_num⟩
  · exact ⟨1489, 2, by norm_num, by norm_num⟩
  · exact ⟨1499, 0, by norm_num, by norm_num⟩
  · exact ⟨1499, 1, by norm_num, by norm_num⟩
  · exact ⟨1471, 4, by norm_num, by norm_num⟩
  · exact ⟨1487, 3, by norm_num, by norm_num⟩
  · exact ⟨1499, 2, by norm_num, by norm_num⟩
  · exact ⟨1459, 5, by norm_num, by norm_num⟩
  · exact ⟨1511, 0, by norm_num, by norm_num⟩
  · exact ⟨1511, 1, by norm_num, by norm_num⟩
  · exact ⟨1483, 4, by norm_num, by norm_num⟩
  · exact ⟨1499, 3, by norm_num, by norm_num⟩
  · exact ⟨1511, 2, by norm_num, by norm_num⟩
  · exact ⟨1489, 4, by norm_num, by norm_num⟩
  · exact ⟨1523, 0, by norm_num, by norm_num⟩
  · exact ⟨1523, 1, by norm_num, by norm_num⟩
  · exact ⟨1429, 7, by norm_num, by norm_num⟩
  · exact ⟨1511, 3, by norm_num, by norm_num⟩
  · exact ⟨1531, 0, by norm_num, by norm_num⟩
  · exact ⟨1531, 1, by norm_num, by norm_num⟩
  · exact ⟨1373, 9, by norm_num, by norm_num⟩
  · exact ⟨1487, 5, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange769To793 (k : ℕ) (hl : 769 ≤ k) (hr : k < 793) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1531, 2, by norm_num, by norm_num⟩
  · exact ⟨1523, 3, by norm_num, by norm_num⟩
  · exact ⟨1543, 0, by norm_num, by norm_num⟩
  · exact ⟨1543, 1, by norm_num, by norm_num⟩
  · exact ⟨1259, 12, by norm_num, by norm_num⟩
  · exact ⟨1549, 0, by norm_num, by norm_num⟩
  · exact ⟨1549, 1, by norm_num, by norm_num⟩
  · exact ⟨1553, 0, by norm_num, by norm_num⟩
  · exact ⟨1553, 1, by norm_num, by norm_num⟩
  · exact ⟨1549, 2, by norm_num, by norm_num⟩
  · exact ⟨1559, 0, by norm_num, by norm_num⟩
  · exact ⟨1559, 1, by norm_num, by norm_num⟩
  · exact ⟨1531, 4, by norm_num, by norm_num⟩
  · exact ⟨1493, 6, by norm_num, by norm_num⟩
  · exact ⟨1567, 0, by norm_num, by norm_num⟩
  · exact ⟨1567, 1, by norm_num, by norm_num⟩
  · exact ⟨1571, 0, by norm_num, by norm_num⟩
  · exact ⟨1571, 1, by norm_num, by norm_num⟩
  · exact ⟨1567, 2, by norm_num, by norm_num⟩
  · exact ⟨1559, 3, by norm_num, by norm_num⟩
  · exact ⟨1579, 0, by norm_num, by norm_num⟩
  · exact ⟨1579, 1, by norm_num, by norm_num⟩
  · exact ⟨1583, 0, by norm_num, by norm_num⟩
  · exact ⟨1583, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange745To793 (k : ℕ) (hl : 745 ≤ k) (hr : k < 793) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 769
  · exact statementRange745To769 k hl h
  · exact statementRange769To793 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange721To793 (k : ℕ) (hl : 721 ≤ k) (hr : k < 793) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 745
  · exact statementRange721To745 k hl h
  · exact statementRange745To793 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange793To817 (k : ℕ) (hl : 793 ≤ k) (hr : k < 817) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1579, 2, by norm_num, by norm_num⟩
  · exact ⟨1571, 3, by norm_num, by norm_num⟩
  · exact ⟨1583, 2, by norm_num, by norm_num⟩
  · exact ⟨1543, 5, by norm_num, by norm_num⟩
  · exact ⟨1523, 6, by norm_num, by norm_num⟩
  · exact ⟨1597, 0, by norm_num, by norm_num⟩
  · exact ⟨1597, 1, by norm_num, by norm_num⟩
  · exact ⟨1601, 0, by norm_num, by norm_num⟩
  · exact ⟨1601, 1, by norm_num, by norm_num⟩
  · exact ⟨1597, 2, by norm_num, by norm_num⟩
  · exact ⟨1607, 0, by norm_num, by norm_num⟩
  · exact ⟨1609, 0, by norm_num, by norm_num⟩
  · exact ⟨1609, 1, by norm_num, by norm_num⟩
  · exact ⟨1613, 0, by norm_num, by norm_num⟩
  · exact ⟨1613, 1, by norm_num, by norm_num⟩
  · exact ⟨1609, 2, by norm_num, by norm_num⟩
  · exact ⟨1619, 0, by norm_num, by norm_num⟩
  · exact ⟨1621, 0, by norm_num, by norm_num⟩
  · exact ⟨1621, 1, by norm_num, by norm_num⟩
  · exact ⟨1607, 3, by norm_num, by norm_num⟩
  · exact ⟨1627, 0, by norm_num, by norm_num⟩
  · exact ⟨1627, 1, by norm_num, by norm_num⟩
  · exact ⟨1613, 3, by norm_num, by norm_num⟩
  · exact ⟨1601, 4, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange817To841 (k : ℕ) (hl : 817 ≤ k) (hr : k < 841) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1627, 2, by norm_num, by norm_num⟩
  · exact ⟨1637, 0, by norm_num, by norm_num⟩
  · exact ⟨1637, 1, by norm_num, by norm_num⟩
  · exact ⟨1609, 4, by norm_num, by norm_num⟩
  · exact ⟨1571, 6, by norm_num, by norm_num⟩
  · exact ⟨1637, 2, by norm_num, by norm_num⟩
  · exact ⟨1597, 5, by norm_num, by norm_num⟩
  · exact ⟨1487, 9, by norm_num, by norm_num⟩
  · exact ⟨1619, 4, by norm_num, by norm_num⟩
  · exact ⟨1621, 4, by norm_num, by norm_num⟩
  · exact ⟨1637, 3, by norm_num, by norm_num⟩
  · exact ⟨1657, 0, by norm_num, by norm_num⟩
  · exact ⟨1657, 1, by norm_num, by norm_num⟩
  · exact ⟨1499, 9, by norm_num, by norm_num⟩
  · exact ⟨1663, 0, by norm_num, by norm_num⟩
  · exact ⟨1663, 1, by norm_num, by norm_num⟩
  · exact ⟨1667, 0, by norm_num, by norm_num⟩
  · exact ⟨1669, 0, by norm_num, by norm_num⟩
  · exact ⟨1669, 1, by norm_num, by norm_num⟩
  · exact ⟨1601, 6, by norm_num, by norm_num⟩
  · exact ⟨1667, 2, by norm_num, by norm_num⟩
  · exact ⟨1669, 2, by norm_num, by norm_num⟩
  · exact ⟨1607, 6, by norm_num, by norm_num⟩
  · exact ⟨1663, 3, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange793To841 (k : ℕ) (hl : 793 ≤ k) (hr : k < 841) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 817
  · exact statementRange793To817 k hl h
  · exact statementRange817To841 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange841To865 (k : ℕ) (hl : 841 ≤ k) (hr : k < 865) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1483, 10, by norm_num, by norm_num⟩
  · exact ⟨1667, 3, by norm_num, by norm_num⟩
  · exact ⟨1669, 3, by norm_num, by norm_num⟩
  · exact ⟨1657, 4, by norm_num, by norm_num⟩
  · exact ⟨1619, 6, by norm_num, by norm_num⟩
  · exact ⟨1693, 0, by norm_num, by norm_num⟩
  · exact ⟨1693, 1, by norm_num, by norm_num⟩
  · exact ⟨1697, 0, by norm_num, by norm_num⟩
  · exact ⟨1699, 0, by norm_num, by norm_num⟩
  · exact ⟨1699, 1, by norm_num, by norm_num⟩
  · exact ⟨821, 21, by norm_num, by norm_num⟩
  · exact ⟨1697, 2, by norm_num, by norm_num⟩
  · exact ⟨1699, 2, by norm_num, by norm_num⟩
  · exact ⟨1709, 0, by norm_num, by norm_num⟩
  · exact ⟨1709, 1, by norm_num, by norm_num⟩
  · exact ⟨1663, 5, by norm_num, by norm_num⟩
  · exact ⟨1697, 3, by norm_num, by norm_num⟩
  · exact ⟨1709, 2, by norm_num, by norm_num⟩
  · exact ⟨1669, 5, by norm_num, by norm_num⟩
  · exact ⟨1721, 0, by norm_num, by norm_num⟩
  · exact ⟨1723, 0, by norm_num, by norm_num⟩
  · exact ⟨1723, 1, by norm_num, by norm_num⟩
  · exact ⟨1709, 3, by norm_num, by norm_num⟩
  · exact ⟨1721, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange865To889 (k : ℕ) (hl : 865 ≤ k) (hr : k < 889) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1723, 2, by norm_num, by norm_num⟩
  · exact ⟨1733, 0, by norm_num, by norm_num⟩
  · exact ⟨1733, 1, by norm_num, by norm_num⟩
  · exact ⟨1609, 8, by norm_num, by norm_num⟩
  · exact ⟨1721, 3, by norm_num, by norm_num⟩
  · exact ⟨1741, 0, by norm_num, by norm_num⟩
  · exact ⟨1741, 1, by norm_num, by norm_num⟩
  · exact ⟨1583, 9, by norm_num, by norm_num⟩
  · exact ⟨1747, 0, by norm_num, by norm_num⟩
  · exact ⟨1747, 1, by norm_num, by norm_num⟩
  · exact ⟨1733, 3, by norm_num, by norm_num⟩
  · exact ⟨1753, 0, by norm_num, by norm_num⟩
  · exact ⟨1753, 1, by norm_num, by norm_num⟩
  · exact ⟨1307, 15, by norm_num, by norm_num⟩
  · exact ⟨1759, 0, by norm_num, by norm_num⟩
  · exact ⟨1759, 1, by norm_num, by norm_num⟩
  · exact ⟨1601, 9, by norm_num, by norm_num⟩
  · exact ⟨1747, 3, by norm_num, by norm_num⟩
  · exact ⟨1759, 2, by norm_num, by norm_num⟩
  · exact ⟨1697, 6, by norm_num, by norm_num⟩
  · exact ⟨1753, 3, by norm_num, by norm_num⟩
  · exact ⟨1741, 4, by norm_num, by norm_num⟩
  · exact ⟨1613, 9, by norm_num, by norm_num⟩
  · exact ⟨1777, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange841To889 (k : ℕ) (hl : 841 ≤ k) (hr : k < 889) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 865
  · exact statementRange841To865 k hl h
  · exact statementRange865To889 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange793To889 (k : ℕ) (hl : 793 ≤ k) (hr : k < 889) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 841
  · exact statementRange793To841 k hl h
  · exact statementRange841To889 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange721To889 (k : ℕ) (hl : 721 ≤ k) (hr : k < 889) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 793
  · exact statementRange721To793 k hl h
  · exact statementRange793To889 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange889To913 (k : ℕ) (hl : 889 ≤ k) (hr : k < 913) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1777, 1, by norm_num, by norm_num⟩
  · exact ⟨1709, 6, by norm_num, by norm_num⟩
  · exact ⟨1783, 0, by norm_num, by norm_num⟩
  · exact ⟨1783, 1, by norm_num, by norm_num⟩
  · exact ⟨1787, 0, by norm_num, by norm_num⟩
  · exact ⟨1789, 0, by norm_num, by norm_num⟩
  · exact ⟨1789, 1, by norm_num, by norm_num⟩
  · exact ⟨1721, 6, by norm_num, by norm_num⟩
  · exact ⟨1787, 2, by norm_num, by norm_num⟩
  · exact ⟨1789, 2, by norm_num, by norm_num⟩
  · exact ⟨1637, 9, by norm_num, by norm_num⟩
  · exact ⟨1801, 0, by norm_num, by norm_num⟩
  · exact ⟨1801, 1, by norm_num, by norm_num⟩
  · exact ⟨1787, 3, by norm_num, by norm_num⟩
  · exact ⟨1789, 3, by norm_num, by norm_num⟩
  · exact ⟨1801, 2, by norm_num, by norm_num⟩
  · exact ⟨1811, 0, by norm_num, by norm_num⟩
  · exact ⟨1811, 1, by norm_num, by norm_num⟩
  · exact ⟨1783, 4, by norm_num, by norm_num⟩
  · exact ⟨1367, 15, by norm_num, by norm_num⟩
  · exact ⟨1811, 2, by norm_num, by norm_num⟩
  · exact ⟨1789, 4, by norm_num, by norm_num⟩
  · exact ⟨1823, 0, by norm_num, by norm_num⟩
  · exact ⟨1823, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange913To937 (k : ℕ) (hl : 913 ≤ k) (hr : k < 937) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1777, 5, by norm_num, by norm_num⟩
  · exact ⟨1811, 3, by norm_num, by norm_num⟩
  · exact ⟨1831, 0, by norm_num, by norm_num⟩
  · exact ⟨1831, 1, by norm_num, by norm_num⟩
  · exact ⟨1187, 18, by norm_num, by norm_num⟩
  · exact ⟨1787, 5, by norm_num, by norm_num⟩
  · exact ⟨1831, 2, by norm_num, by norm_num⟩
  · exact ⟨1823, 3, by norm_num, by norm_num⟩
  · exact ⟨1811, 4, by norm_num, by norm_num⟩
  · exact ⟨1747, 7, by norm_num, by norm_num⟩
  · exact ⟨1847, 0, by norm_num, by norm_num⟩
  · exact ⟨1847, 1, by norm_num, by norm_num⟩
  · exact ⟨1801, 5, by norm_num, by norm_num⟩
  · exact ⟨971, 21, by norm_num, by norm_num⟩
  · exact ⟨1847, 2, by norm_num, by norm_num⟩
  · exact ⟨1759, 7, by norm_num, by norm_num⟩
  · exact ⟨1787, 6, by norm_num, by norm_num⟩
  · exact ⟨1861, 0, by norm_num, by norm_num⟩
  · exact ⟨1861, 1, by norm_num, by norm_num⟩
  · exact ⟨1847, 3, by norm_num, by norm_num⟩
  · exact ⟨1867, 0, by norm_num, by norm_num⟩
  · exact ⟨1867, 1, by norm_num, by norm_num⟩
  · exact ⟨1871, 0, by norm_num, by norm_num⟩
  · exact ⟨1873, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange889To937 (k : ℕ) (hl : 889 ≤ k) (hr : k < 937) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 913
  · exact statementRange889To913 k hl h
  · exact statementRange913To937 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange937To961 (k : ℕ) (hl : 937 ≤ k) (hr : k < 961) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1873, 1, by norm_num, by norm_num⟩
  · exact ⟨1877, 0, by norm_num, by norm_num⟩
  · exact ⟨1879, 0, by norm_num, by norm_num⟩
  · exact ⟨1879, 1, by norm_num, by norm_num⟩
  · exact ⟨1811, 6, by norm_num, by norm_num⟩
  · exact ⟨1877, 2, by norm_num, by norm_num⟩
  · exact ⟨1879, 2, by norm_num, by norm_num⟩
  · exact ⟨1889, 0, by norm_num, by norm_num⟩
  · exact ⟨1889, 1, by norm_num, by norm_num⟩
  · exact ⟨1861, 4, by norm_num, by norm_num⟩
  · exact ⟨1877, 3, by norm_num, by norm_num⟩
  · exact ⟨1889, 2, by norm_num, by norm_num⟩
  · exact ⟨1867, 4, by norm_num, by norm_num⟩
  · exact ⟨1901, 0, by norm_num, by norm_num⟩
  · exact ⟨1901, 1, by norm_num, by norm_num⟩
  · exact ⟨1873, 4, by norm_num, by norm_num⟩
  · exact ⟨1907, 0, by norm_num, by norm_num⟩
  · exact ⟨1907, 1, by norm_num, by norm_num⟩
  · exact ⟨1879, 4, by norm_num, by norm_num⟩
  · exact ⟨1913, 0, by norm_num, by norm_num⟩
  · exact ⟨1913, 1, by norm_num, by norm_num⟩
  · exact ⟨1867, 5, by norm_num, by norm_num⟩
  · exact ⟨1901, 3, by norm_num, by norm_num⟩
  · exact ⟨1913, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange961To985 (k : ℕ) (hl : 961 ≤ k) (hr : k < 985) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1873, 5, by norm_num, by norm_num⟩
  · exact ⟨1907, 3, by norm_num, by norm_num⟩
  · exact ⟨1877, 5, by norm_num, by norm_num⟩
  · exact ⟨1879, 5, by norm_num, by norm_num⟩
  · exact ⟨1931, 0, by norm_num, by norm_num⟩
  · exact ⟨1933, 0, by norm_num, by norm_num⟩
  · exact ⟨1933, 1, by norm_num, by norm_num⟩
  · exact ⟨1487, 15, by norm_num, by norm_num⟩
  · exact ⟨1931, 2, by norm_num, by norm_num⟩
  · exact ⟨1933, 2, by norm_num, by norm_num⟩
  · exact ⟨1871, 6, by norm_num, by norm_num⟩
  · exact ⟨1913, 4, by norm_num, by norm_num⟩
  · exact ⟨1747, 10, by norm_num, by norm_num⟩
  · exact ⟨1949, 0, by norm_num, by norm_num⟩
  · exact ⟨1951, 0, by norm_num, by norm_num⟩
  · exact ⟨1951, 1, by norm_num, by norm_num⟩
  · exact ⟨1667, 12, by norm_num, by norm_num⟩
  · exact ⟨1949, 2, by norm_num, by norm_num⟩
  · exact ⟨1951, 2, by norm_num, by norm_num⟩
  · exact ⟨1889, 6, by norm_num, by norm_num⟩
  · exact ⟨1931, 4, by norm_num, by norm_num⟩
  · exact ⟨1933, 4, by norm_num, by norm_num⟩
  · exact ⟨1949, 3, by norm_num, by norm_num⟩
  · exact ⟨1951, 3, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange937To985 (k : ℕ) (hl : 937 ≤ k) (hr : k < 985) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 961
  · exact statementRange937To961 k hl h
  · exact statementRange961To985 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange889To985 (k : ℕ) (hl : 889 ≤ k) (hr : k < 985) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 937
  · exact statementRange889To937 k hl h
  · exact statementRange937To985 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange985To1009 (k : ℕ) (hl : 985 ≤ k) (hr : k < 1009) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨1873, 7, by norm_num, by norm_num⟩
  · exact ⟨1973, 0, by norm_num, by norm_num⟩
  · exact ⟨1973, 1, by norm_num, by norm_num⟩
  · exact ⟨1879, 7, by norm_num, by norm_num⟩
  · exact ⟨1979, 0, by norm_num, by norm_num⟩
  · exact ⟨1979, 1, by norm_num, by norm_num⟩
  · exact ⟨1951, 4, by norm_num, by norm_num⟩
  · exact ⟨1913, 6, by norm_num, by norm_num⟩
  · exact ⟨1987, 0, by norm_num, by norm_num⟩
  · exact ⟨1987, 1, by norm_num, by norm_num⟩
  · exact ⟨1973, 3, by norm_num, by norm_num⟩
  · exact ⟨1993, 0, by norm_num, by norm_num⟩
  · exact ⟨1993, 1, by norm_num, by norm_num⟩
  · exact ⟨1997, 0, by norm_num, by norm_num⟩
  · exact ⟨1999, 0, by norm_num, by norm_num⟩
  · exact ⟨1999, 1, by norm_num, by norm_num⟩
  · exact ⟨2003, 0, by norm_num, by norm_num⟩
  · exact ⟨2003, 1, by norm_num, by norm_num⟩
  · exact ⟨1999, 2, by norm_num, by norm_num⟩
  · exact ⟨1847, 9, by norm_num, by norm_num⟩
  · exact ⟨2011, 0, by norm_num, by norm_num⟩
  · exact ⟨2011, 1, by norm_num, by norm_num⟩
  · exact ⟨1997, 3, by norm_num, by norm_num⟩
  · exact ⟨2017, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1009To1033 (k : ℕ) (hl : 1009 ≤ k) (hr : k < 1033) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2017, 1, by norm_num, by norm_num⟩
  · exact ⟨2003, 3, by norm_num, by norm_num⟩
  · exact ⟨1973, 5, by norm_num, by norm_num⟩
  · exact ⟨2017, 2, by norm_num, by norm_num⟩
  · exact ⟨2027, 0, by norm_num, by norm_num⟩
  · exact ⟨2029, 0, by norm_num, by norm_num⟩
  · exact ⟨2029, 1, by norm_num, by norm_num⟩
  · exact ⟨1871, 9, by norm_num, by norm_num⟩
  · exact ⟨2027, 2, by norm_num, by norm_num⟩
  · exact ⟨2029, 2, by norm_num, by norm_num⟩
  · exact ⟨2039, 0, by norm_num, by norm_num⟩
  · exact ⟨2039, 1, by norm_num, by norm_num⟩
  · exact ⟨2011, 4, by norm_num, by norm_num⟩
  · exact ⟨2027, 3, by norm_num, by norm_num⟩
  · exact ⟨2039, 2, by norm_num, by norm_num⟩
  · exact ⟨2017, 4, by norm_num, by norm_num⟩
  · exact ⟨1979, 6, by norm_num, by norm_num⟩
  · exact ⟨2053, 0, by norm_num, by norm_num⟩
  · exact ⟨2053, 1, by norm_num, by norm_num⟩
  · exact ⟨2039, 3, by norm_num, by norm_num⟩
  · exact ⟨2027, 4, by norm_num, by norm_num⟩
  · exact ⟨2053, 2, by norm_num, by norm_num⟩
  · exact ⟨2063, 0, by norm_num, by norm_num⟩
  · exact ⟨2063, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange985To1033 (k : ℕ) (hl : 985 ≤ k) (hr : k < 1033) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1009
  · exact statementRange985To1009 k hl h
  · exact statementRange1009To1033 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1033To1057 (k : ℕ) (hl : 1033 ≤ k) (hr : k < 1057) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2017, 5, by norm_num, by norm_num⟩
  · exact ⟨2069, 0, by norm_num, by norm_num⟩
  · exact ⟨2069, 1, by norm_num, by norm_num⟩
  · exact ⟨1873, 10, by norm_num, by norm_num⟩
  · exact ⟨2003, 6, by norm_num, by norm_num⟩
  · exact ⟨2069, 2, by norm_num, by norm_num⟩
  · exact ⟨2029, 5, by norm_num, by norm_num⟩
  · exact ⟨2081, 0, by norm_num, by norm_num⟩
  · exact ⟨2083, 0, by norm_num, by norm_num⟩
  · exact ⟨2083, 1, by norm_num, by norm_num⟩
  · exact ⟨2087, 0, by norm_num, by norm_num⟩
  · exact ⟨2089, 0, by norm_num, by norm_num⟩
  · exact ⟨2089, 1, by norm_num, by norm_num⟩
  · exact ⟨1931, 9, by norm_num, by norm_num⟩
  · exact ⟨2087, 2, by norm_num, by norm_num⟩
  · exact ⟨2089, 2, by norm_num, by norm_num⟩
  · exact ⟨2099, 0, by norm_num, by norm_num⟩
  · exact ⟨2099, 1, by norm_num, by norm_num⟩
  · exact ⟨2053, 5, by norm_num, by norm_num⟩
  · exact ⟨2087, 3, by norm_num, by norm_num⟩
  · exact ⟨2099, 2, by norm_num, by norm_num⟩
  · exact ⟨2011, 7, by norm_num, by norm_num⟩
  · exact ⟨2111, 0, by norm_num, by norm_num⟩
  · exact ⟨2113, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1057To1081 (k : ℕ) (hl : 1057 ≤ k) (hr : k < 1081) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2113, 1, by norm_num, by norm_num⟩
  · exact ⟨2099, 3, by norm_num, by norm_num⟩
  · exact ⟨2111, 2, by norm_num, by norm_num⟩
  · exact ⟨2113, 2, by norm_num, by norm_num⟩
  · exact ⟨971, 24, by norm_num, by norm_num⟩
  · exact ⟨2053, 6, by norm_num, by norm_num⟩
  · exact ⟨2029, 7, by norm_num, by norm_num⟩
  · exact ⟨2129, 0, by norm_num, by norm_num⟩
  · exact ⟨2131, 0, by norm_num, by norm_num⟩
  · exact ⟨2131, 1, by norm_num, by norm_num⟩
  · exact ⟨2063, 6, by norm_num, by norm_num⟩
  · exact ⟨2137, 0, by norm_num, by norm_num⟩
  · exact ⟨2137, 1, by norm_num, by norm_num⟩
  · exact ⟨2141, 0, by norm_num, by norm_num⟩
  · exact ⟨2143, 0, by norm_num, by norm_num⟩
  · exact ⟨2143, 1, by norm_num, by norm_num⟩
  · exact ⟨2129, 3, by norm_num, by norm_num⟩
  · exact ⟨2141, 2, by norm_num, by norm_num⟩
  · exact ⟨2143, 2, by norm_num, by norm_num⟩
  · exact ⟨2153, 0, by norm_num, by norm_num⟩
  · exact ⟨2153, 1, by norm_num, by norm_num⟩
  · exact ⟨2029, 8, by norm_num, by norm_num⟩
  · exact ⟨2141, 3, by norm_num, by norm_num⟩
  · exact ⟨2161, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1033To1081 (k : ℕ) (hl : 1033 ≤ k) (hr : k < 1081) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1057
  · exact statementRange1033To1057 k hl h
  · exact statementRange1057To1081 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange985To1081 (k : ℕ) (hl : 985 ≤ k) (hr : k < 1081) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1033
  · exact statementRange985To1033 k hl h
  · exact statementRange1033To1081 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange889To1081 (k : ℕ) (hl : 889 ≤ k) (hr : k < 1081) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 985
  · exact statementRange889To985 k hl h
  · exact statementRange985To1081 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange721To1081 (k : ℕ) (hl : 721 ≤ k) (hr : k < 1081) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 889
  · exact statementRange721To889 k hl h
  · exact statementRange889To1081 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1081To1105 (k : ℕ) (hl : 1081 ≤ k) (hr : k < 1105) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2161, 1, by norm_num, by norm_num⟩
  · exact ⟨2003, 9, by norm_num, by norm_num⟩
  · exact ⟨2069, 7, by norm_num, by norm_num⟩
  · exact ⟨2161, 2, by norm_num, by norm_num⟩
  · exact ⟨2153, 3, by norm_num, by norm_num⟩
  · exact ⟨2141, 4, by norm_num, by norm_num⟩
  · exact ⟨2143, 4, by norm_num, by norm_num⟩
  · exact ⟨1889, 12, by norm_num, by norm_num⟩
  · exact ⟨2179, 0, by norm_num, by norm_num⟩
  · exact ⟨2179, 1, by norm_num, by norm_num⟩
  · exact ⟨2111, 6, by norm_num, by norm_num⟩
  · exact ⟨2153, 4, by norm_num, by norm_num⟩
  · exact ⟨2179, 2, by norm_num, by norm_num⟩
  · exact ⟨2027, 9, by norm_num, by norm_num⟩
  · exact ⟨2141, 5, by norm_num, by norm_num⟩
  · exact ⟨2161, 4, by norm_num, by norm_num⟩
  · exact ⟨1907, 12, by norm_num, by norm_num⟩
  · exact ⟨2179, 3, by norm_num, by norm_num⟩
  · exact ⟨1999, 10, by norm_num, by norm_num⟩
  · exact ⟨2129, 6, by norm_num, by norm_num⟩
  · exact ⟨2203, 0, by norm_num, by norm_num⟩
  · exact ⟨2203, 1, by norm_num, by norm_num⟩
  · exact ⟨2207, 0, by norm_num, by norm_num⟩
  · exact ⟨2207, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1105To1129 (k : ℕ) (hl : 1105 ≤ k) (hr : k < 1129) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2203, 2, by norm_num, by norm_num⟩
  · exact ⟨2213, 0, by norm_num, by norm_num⟩
  · exact ⟨2213, 1, by norm_num, by norm_num⟩
  · exact ⟨2089, 8, by norm_num, by norm_num⟩
  · exact ⟨1931, 12, by norm_num, by norm_num⟩
  · exact ⟨2221, 0, by norm_num, by norm_num⟩
  · exact ⟨2221, 1, by norm_num, by norm_num⟩
  · exact ⟨2207, 3, by norm_num, by norm_num⟩
  · exact ⟨2129, 7, by norm_num, by norm_num⟩
  · exact ⟨2221, 2, by norm_num, by norm_num⟩
  · exact ⟨2213, 3, by norm_num, by norm_num⟩
  · exact ⟨2161, 6, by norm_num, by norm_num⟩
  · exact ⟨2203, 4, by norm_num, by norm_num⟩
  · exact ⟨2237, 0, by norm_num, by norm_num⟩
  · exact ⟨2239, 0, by norm_num, by norm_num⟩
  · exact ⟨2239, 1, by norm_num, by norm_num⟩
  · exact ⟨2243, 0, by norm_num, by norm_num⟩
  · exact ⟨2243, 1, by norm_num, by norm_num⟩
  · exact ⟨2239, 2, by norm_num, by norm_num⟩
  · exact ⟨2087, 9, by norm_num, by norm_num⟩
  · exact ⟨2251, 0, by norm_num, by norm_num⟩
  · exact ⟨2251, 1, by norm_num, by norm_num⟩
  · exact ⟨2237, 3, by norm_num, by norm_num⟩
  · exact ⟨2239, 3, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1129To1153 (k : ℕ) (hl : 1129 ≤ k) (hr : k < 1153) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2251, 2, by norm_num, by norm_num⟩
  · exact ⟨2243, 3, by norm_num, by norm_num⟩
  · exact ⟨2213, 5, by norm_num, by norm_num⟩
  · exact ⟨2137, 8, by norm_num, by norm_num⟩
  · exact ⟨2267, 0, by norm_num, by norm_num⟩
  · exact ⟨2269, 0, by norm_num, by norm_num⟩
  · exact ⟨2269, 1, by norm_num, by norm_num⟩
  · exact ⟨2273, 0, by norm_num, by norm_num⟩
  · exact ⟨2273, 1, by norm_num, by norm_num⟩
  · exact ⟨2269, 2, by norm_num, by norm_num⟩
  · exact ⟨2207, 6, by norm_num, by norm_num⟩
  · exact ⟨2281, 0, by norm_num, by norm_num⟩
  · exact ⟨2281, 1, by norm_num, by norm_num⟩
  · exact ⟨2267, 3, by norm_num, by norm_num⟩
  · exact ⟨2287, 0, by norm_num, by norm_num⟩
  · exact ⟨2287, 1, by norm_num, by norm_num⟩
  · exact ⟨2273, 3, by norm_num, by norm_num⟩
  · exact ⟨2293, 0, by norm_num, by norm_num⟩
  · exact ⟨2293, 1, by norm_num, by norm_num⟩
  · exact ⟨2297, 0, by norm_num, by norm_num⟩
  · exact ⟨2297, 1, by norm_num, by norm_num⟩
  · exact ⟨2293, 2, by norm_num, by norm_num⟩
  · exact ⟨2141, 9, by norm_num, by norm_num⟩
  · exact ⟨2297, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1105To1153 (k : ℕ) (hl : 1105 ≤ k) (hr : k < 1153) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1129
  · exact statementRange1105To1129 k hl h
  · exact statementRange1129To1153 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1081To1153 (k : ℕ) (hl : 1081 ≤ k) (hr : k < 1153) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1105
  · exact statementRange1081To1105 k hl h
  · exact statementRange1105To1153 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1153To1177 (k : ℕ) (hl : 1153 ≤ k) (hr : k < 1177) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2179, 8, by norm_num, by norm_num⟩
  · exact ⟨2309, 0, by norm_num, by norm_num⟩
  · exact ⟨2311, 0, by norm_num, by norm_num⟩
  · exact ⟨2311, 1, by norm_num, by norm_num⟩
  · exact ⟨2297, 3, by norm_num, by norm_num⟩
  · exact ⟨2309, 2, by norm_num, by norm_num⟩
  · exact ⟨2311, 2, by norm_num, by norm_num⟩
  · exact ⟨1871, 15, by norm_num, by norm_num⟩
  · exact ⟨2273, 5, by norm_num, by norm_num⟩
  · exact ⟨2293, 4, by norm_num, by norm_num⟩
  · exact ⟨2309, 3, by norm_num, by norm_num⟩
  · exact ⟨2311, 3, by norm_num, by norm_num⟩
  · exact ⟨2281, 5, by norm_num, by norm_num⟩
  · exact ⟨2333, 0, by norm_num, by norm_num⟩
  · exact ⟨2333, 1, by norm_num, by norm_num⟩
  · exact ⟨2287, 5, by norm_num, by norm_num⟩
  · exact ⟨2339, 0, by norm_num, by norm_num⟩
  · exact ⟨2341, 0, by norm_num, by norm_num⟩
  · exact ⟨2341, 1, by norm_num, by norm_num⟩
  · exact ⟨2273, 6, by norm_num, by norm_num⟩
  · exact ⟨2347, 0, by norm_num, by norm_num⟩
  · exact ⟨2347, 1, by norm_num, by norm_num⟩
  · exact ⟨2351, 0, by norm_num, by norm_num⟩
  · exact ⟨2351, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1177To1201 (k : ℕ) (hl : 1177 ≤ k) (hr : k < 1201) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2347, 2, by norm_num, by norm_num⟩
  · exact ⟨2357, 0, by norm_num, by norm_num⟩
  · exact ⟨2357, 1, by norm_num, by norm_num⟩
  · exact ⟨2311, 5, by norm_num, by norm_num⟩
  · exact ⟨1913, 15, by norm_num, by norm_num⟩
  · exact ⟨2357, 2, by norm_num, by norm_num⟩
  · exact ⟨2269, 7, by norm_num, by norm_num⟩
  · exact ⟨2351, 3, by norm_num, by norm_num⟩
  · exact ⟨2371, 0, by norm_num, by norm_num⟩
  · exact ⟨2371, 1, by norm_num, by norm_num⟩
  · exact ⟨2357, 3, by norm_num, by norm_num⟩
  · exact ⟨2377, 0, by norm_num, by norm_num⟩
  · exact ⟨2377, 1, by norm_num, by norm_num⟩
  · exact ⟨2381, 0, by norm_num, by norm_num⟩
  · exact ⟨2383, 0, by norm_num, by norm_num⟩
  · exact ⟨2383, 1, by norm_num, by norm_num⟩
  · exact ⟨2099, 12, by norm_num, by norm_num⟩
  · exact ⟨2389, 0, by norm_num, by norm_num⟩
  · exact ⟨2389, 1, by norm_num, by norm_num⟩
  · exact ⟨2393, 0, by norm_num, by norm_num⟩
  · exact ⟨2393, 1, by norm_num, by norm_num⟩
  · exact ⟨2389, 2, by norm_num, by norm_num⟩
  · exact ⟨2399, 0, by norm_num, by norm_num⟩
  · exact ⟨2399, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1153To1201 (k : ℕ) (hl : 1153 ≤ k) (hr : k < 1201) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1177
  · exact statementRange1153To1177 k hl h
  · exact statementRange1177To1201 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1201To1225 (k : ℕ) (hl : 1201 ≤ k) (hr : k < 1225) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2371, 4, by norm_num, by norm_num⟩
  · exact ⟨2333, 6, by norm_num, by norm_num⟩
  · exact ⟨2399, 2, by norm_num, by norm_num⟩
  · exact ⟨2377, 4, by norm_num, by norm_num⟩
  · exact ⟨2411, 0, by norm_num, by norm_num⟩
  · exact ⟨2411, 1, by norm_num, by norm_num⟩
  · exact ⟨2383, 4, by norm_num, by norm_num⟩
  · exact ⟨2417, 0, by norm_num, by norm_num⟩
  · exact ⟨2417, 1, by norm_num, by norm_num⟩
  · exact ⟨2389, 4, by norm_num, by norm_num⟩
  · exact ⟨2423, 0, by norm_num, by norm_num⟩
  · exact ⟨2423, 1, by norm_num, by norm_num⟩
  · exact ⟨2377, 5, by norm_num, by norm_num⟩
  · exact ⟨2411, 3, by norm_num, by norm_num⟩
  · exact ⟨2423, 2, by norm_num, by norm_num⟩
  · exact ⟨2383, 5, by norm_num, by norm_num⟩
  · exact ⟨2417, 3, by norm_num, by norm_num⟩
  · exact ⟨2437, 0, by norm_num, by norm_num⟩
  · exact ⟨2437, 1, by norm_num, by norm_num⟩
  · exact ⟨2441, 0, by norm_num, by norm_num⟩
  · exact ⟨2441, 1, by norm_num, by norm_num⟩
  · exact ⟨2437, 2, by norm_num, by norm_num⟩
  · exact ⟨2447, 0, by norm_num, by norm_num⟩
  · exact ⟨2447, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1225To1249 (k : ℕ) (hl : 1225 ≤ k) (hr : k < 1249) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2251, 10, by norm_num, by norm_num⟩
  · exact ⟨2381, 6, by norm_num, by norm_num⟩
  · exact ⟨2447, 2, by norm_num, by norm_num⟩
  · exact ⟨1879, 17, by norm_num, by norm_num⟩
  · exact ⟨2459, 0, by norm_num, by norm_num⟩
  · exact ⟨2459, 1, by norm_num, by norm_num⟩
  · exact ⟨2221, 11, by norm_num, by norm_num⟩
  · exact ⟨2447, 3, by norm_num, by norm_num⟩
  · exact ⟨2467, 0, by norm_num, by norm_num⟩
  · exact ⟨2467, 1, by norm_num, by norm_num⟩
  · exact ⟨2399, 6, by norm_num, by norm_num⟩
  · exact ⟨2473, 0, by norm_num, by norm_num⟩
  · exact ⟨2473, 1, by norm_num, by norm_num⟩
  · exact ⟨2477, 0, by norm_num, by norm_num⟩
  · exact ⟨2477, 1, by norm_num, by norm_num⟩
  · exact ⟨2473, 2, by norm_num, by norm_num⟩
  · exact ⟨2411, 6, by norm_num, by norm_num⟩
  · exact ⟨2477, 2, by norm_num, by norm_num⟩
  · exact ⟨2437, 5, by norm_num, by norm_num⟩
  · exact ⟨2417, 6, by norm_num, by norm_num⟩
  · exact ⟨2473, 3, by norm_num, by norm_num⟩
  · exact ⟨2293, 10, by norm_num, by norm_num⟩
  · exact ⟨2477, 3, by norm_num, by norm_num⟩
  · exact ⟨2447, 5, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1201To1249 (k : ℕ) (hl : 1201 ≤ k) (hr : k < 1249) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1225
  · exact statementRange1201To1225 k hl h
  · exact statementRange1225To1249 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1153To1249 (k : ℕ) (hl : 1153 ≤ k) (hr : k < 1249) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1201
  · exact statementRange1153To1201 k hl h
  · exact statementRange1201To1249 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1081To1249 (k : ℕ) (hl : 1081 ≤ k) (hr : k < 1249) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1153
  · exact statementRange1081To1153 k hl h
  · exact statementRange1153To1249 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1249To1273 (k : ℕ) (hl : 1249 ≤ k) (hr : k < 1273) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2467, 4, by norm_num, by norm_num⟩
  · exact ⟨2339, 9, by norm_num, by norm_num⟩
  · exact ⟨2503, 0, by norm_num, by norm_num⟩
  · exact ⟨2503, 1, by norm_num, by norm_num⟩
  · exact ⟨1049, 27, by norm_num, by norm_num⟩
  · exact ⟨2477, 4, by norm_num, by norm_num⟩
  · exact ⟨2503, 2, by norm_num, by norm_num⟩
  · exact ⟨2441, 6, by norm_num, by norm_num⟩
  · exact ⟨2417, 7, by norm_num, by norm_num⟩
  · exact ⟨2467, 5, by norm_num, by norm_num⟩
  · exact ⟨2447, 6, by norm_num, by norm_num⟩
  · exact ⟨2521, 0, by norm_num, by norm_num⟩
  · exact ⟨2521, 1, by norm_num, by norm_num⟩
  · exact ⟨2237, 12, by norm_num, by norm_num⟩
  · exact ⟨2477, 5, by norm_num, by norm_num⟩
  · exact ⟨2521, 2, by norm_num, by norm_num⟩
  · exact ⟨2531, 0, by norm_num, by norm_num⟩
  · exact ⟨2531, 1, by norm_num, by norm_num⟩
  · exact ⟨2503, 4, by norm_num, by norm_num⟩
  · exact ⟨2087, 15, by norm_num, by norm_num⟩
  · exact ⟨2539, 0, by norm_num, by norm_num⟩
  · exact ⟨2539, 1, by norm_num, by norm_num⟩
  · exact ⟨2543, 0, by norm_num, by norm_num⟩
  · exact ⟨2543, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1273To1297 (k : ℕ) (hl : 1273 ≤ k) (hr : k < 1297) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2539, 2, by norm_num, by norm_num⟩
  · exact ⟨2549, 0, by norm_num, by norm_num⟩
  · exact ⟨2551, 0, by norm_num, by norm_num⟩
  · exact ⟨2551, 1, by norm_num, by norm_num⟩
  · exact ⟨2393, 9, by norm_num, by norm_num⟩
  · exact ⟨2557, 0, by norm_num, by norm_num⟩
  · exact ⟨2557, 1, by norm_num, by norm_num⟩
  · exact ⟨2543, 3, by norm_num, by norm_num⟩
  · exact ⟨2531, 4, by norm_num, by norm_num⟩
  · exact ⟨2557, 2, by norm_num, by norm_num⟩
  · exact ⟨2549, 3, by norm_num, by norm_num⟩
  · exact ⟨2551, 3, by norm_num, by norm_num⟩
  · exact ⟨2539, 4, by norm_num, by norm_num⟩
  · exact ⟨2411, 9, by norm_num, by norm_num⟩
  · exact ⟨2557, 3, by norm_num, by norm_num⟩
  · exact ⟨2377, 10, by norm_num, by norm_num⟩
  · exact ⟨2579, 0, by norm_num, by norm_num⟩
  · exact ⟨2579, 1, by norm_num, by norm_num⟩
  · exact ⟨2551, 4, by norm_num, by norm_num⟩
  · exact ⟨2423, 9, by norm_num, by norm_num⟩
  · exact ⟨2579, 2, by norm_num, by norm_num⟩
  · exact ⟨2557, 4, by norm_num, by norm_num⟩
  · exact ⟨2591, 0, by norm_num, by norm_num⟩
  · exact ⟨2593, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1249To1297 (k : ℕ) (hl : 1249 ≤ k) (hr : k < 1297) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1273
  · exact statementRange1249To1273 k hl h
  · exact statementRange1273To1297 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1297To1321 (k : ℕ) (hl : 1297 ≤ k) (hr : k < 1321) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2593, 1, by norm_num, by norm_num⟩
  · exact ⟨2579, 3, by norm_num, by norm_num⟩
  · exact ⟨2591, 2, by norm_num, by norm_num⟩
  · exact ⟨2593, 2, by norm_num, by norm_num⟩
  · exact ⟨2531, 6, by norm_num, by norm_num⟩
  · exact ⟨2477, 8, by norm_num, by norm_num⟩
  · exact ⟨2557, 5, by norm_num, by norm_num⟩
  · exact ⟨2609, 0, by norm_num, by norm_num⟩
  · exact ⟨2609, 1, by norm_num, by norm_num⟩
  · exact ⟨2371, 11, by norm_num, by norm_num⟩
  · exact ⟨2543, 6, by norm_num, by norm_num⟩
  · exact ⟨2617, 0, by norm_num, by norm_num⟩
  · exact ⟨2617, 1, by norm_num, by norm_num⟩
  · exact ⟨2621, 0, by norm_num, by norm_num⟩
  · exact ⟨2621, 1, by norm_num, by norm_num⟩
  · exact ⟨2617, 2, by norm_num, by norm_num⟩
  · exact ⟨2609, 3, by norm_num, by norm_num⟩
  · exact ⟨2621, 2, by norm_num, by norm_num⟩
  · exact ⟨2503, 8, by norm_num, by norm_num⟩
  · exact ⟨2633, 0, by norm_num, by norm_num⟩
  · exact ⟨2633, 1, by norm_num, by norm_num⟩
  · exact ⟨2539, 7, by norm_num, by norm_num⟩
  · exact ⟨2621, 3, by norm_num, by norm_num⟩
  · exact ⟨2633, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1321To1345 (k : ℕ) (hl : 1321 ≤ k) (hr : k < 1345) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2593, 5, by norm_num, by norm_num⟩
  · exact ⟨2357, 12, by norm_num, by norm_num⟩
  · exact ⟨2647, 0, by norm_num, by norm_num⟩
  · exact ⟨2647, 1, by norm_num, by norm_num⟩
  · exact ⟨2633, 3, by norm_num, by norm_num⟩
  · exact ⟨2621, 4, by norm_num, by norm_num⟩
  · exact ⟨2647, 2, by norm_num, by norm_num⟩
  · exact ⟨2657, 0, by norm_num, by norm_num⟩
  · exact ⟨2659, 0, by norm_num, by norm_num⟩
  · exact ⟨2659, 1, by norm_num, by norm_num⟩
  · exact ⟨2663, 0, by norm_num, by norm_num⟩
  · exact ⟨2663, 1, by norm_num, by norm_num⟩
  · exact ⟨2659, 2, by norm_num, by norm_num⟩
  · exact ⟨2381, 12, by norm_num, by norm_num⟩
  · exact ⟨2671, 0, by norm_num, by norm_num⟩
  · exact ⟨2671, 1, by norm_num, by norm_num⟩
  · exact ⟨2657, 3, by norm_num, by norm_num⟩
  · exact ⟨2677, 0, by norm_num, by norm_num⟩
  · exact ⟨2677, 1, by norm_num, by norm_num⟩
  · exact ⟨2663, 3, by norm_num, by norm_num⟩
  · exact ⟨2683, 0, by norm_num, by norm_num⟩
  · exact ⟨2683, 1, by norm_num, by norm_num⟩
  · exact ⟨2687, 0, by norm_num, by norm_num⟩
  · exact ⟨2689, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1297To1345 (k : ℕ) (hl : 1297 ≤ k) (hr : k < 1345) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1321
  · exact statementRange1297To1321 k hl h
  · exact statementRange1321To1345 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1249To1345 (k : ℕ) (hl : 1249 ≤ k) (hr : k < 1345) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1297
  · exact statementRange1249To1297 k hl h
  · exact statementRange1297To1345 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1345To1369 (k : ℕ) (hl : 1345 ≤ k) (hr : k < 1369) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2689, 1, by norm_num, by norm_num⟩
  · exact ⟨2693, 0, by norm_num, by norm_num⟩
  · exact ⟨2693, 1, by norm_num, by norm_num⟩
  · exact ⟨2689, 2, by norm_num, by norm_num⟩
  · exact ⟨2699, 0, by norm_num, by norm_num⟩
  · exact ⟨2699, 1, by norm_num, by norm_num⟩
  · exact ⟨2671, 4, by norm_num, by norm_num⟩
  · exact ⟨2687, 3, by norm_num, by norm_num⟩
  · exact ⟨2707, 0, by norm_num, by norm_num⟩
  · exact ⟨2707, 1, by norm_num, by norm_num⟩
  · exact ⟨2711, 0, by norm_num, by norm_num⟩
  · exact ⟨2713, 0, by norm_num, by norm_num⟩
  · exact ⟨2713, 1, by norm_num, by norm_num⟩
  · exact ⟨2699, 3, by norm_num, by norm_num⟩
  · exact ⟨2719, 0, by norm_num, by norm_num⟩
  · exact ⟨2719, 1, by norm_num, by norm_num⟩
  · exact ⟨2273, 15, by norm_num, by norm_num⟩
  · exact ⟨2707, 3, by norm_num, by norm_num⟩
  · exact ⟨2719, 2, by norm_num, by norm_num⟩
  · exact ⟨2729, 0, by norm_num, by norm_num⟩
  · exact ⟨2731, 0, by norm_num, by norm_num⟩
  · exact ⟨2731, 1, by norm_num, by norm_num⟩
  · exact ⟨2663, 6, by norm_num, by norm_num⟩
  · exact ⟨2729, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1369To1393 (k : ℕ) (hl : 1369 ≤ k) (hr : k < 1393) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2731, 2, by norm_num, by norm_num⟩
  · exact ⟨2741, 0, by norm_num, by norm_num⟩
  · exact ⟨2741, 1, by norm_num, by norm_num⟩
  · exact ⟨2713, 4, by norm_num, by norm_num⟩
  · exact ⟨2729, 3, by norm_num, by norm_num⟩
  · exact ⟨2749, 0, by norm_num, by norm_num⟩
  · exact ⟨2749, 1, by norm_num, by norm_num⟩
  · exact ⟨2753, 0, by norm_num, by norm_num⟩
  · exact ⟨2753, 1, by norm_num, by norm_num⟩
  · exact ⟨2749, 2, by norm_num, by norm_num⟩
  · exact ⟨2741, 3, by norm_num, by norm_num⟩
  · exact ⟨2753, 2, by norm_num, by norm_num⟩
  · exact ⟨2731, 4, by norm_num, by norm_num⟩
  · exact ⟨2693, 6, by norm_num, by norm_num⟩
  · exact ⟨2767, 0, by norm_num, by norm_num⟩
  · exact ⟨2767, 1, by norm_num, by norm_num⟩
  · exact ⟨2753, 3, by norm_num, by norm_num⟩
  · exact ⟨2741, 4, by norm_num, by norm_num⟩
  · exact ⟨2767, 2, by norm_num, by norm_num⟩
  · exact ⟨2777, 0, by norm_num, by norm_num⟩
  · exact ⟨2777, 1, by norm_num, by norm_num⟩
  · exact ⟨2749, 4, by norm_num, by norm_num⟩
  · exact ⟨2711, 6, by norm_num, by norm_num⟩
  · exact ⟨2777, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1345To1393 (k : ℕ) (hl : 1345 ≤ k) (hr : k < 1393) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1369
  · exact statementRange1345To1369 k hl h
  · exact statementRange1369To1393 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1393To1417 (k : ℕ) (hl : 1393 ≤ k) (hr : k < 1417) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2689, 7, by norm_num, by norm_num⟩
  · exact ⟨2789, 0, by norm_num, by norm_num⟩
  · exact ⟨2791, 0, by norm_num, by norm_num⟩
  · exact ⟨2791, 1, by norm_num, by norm_num⟩
  · exact ⟨2777, 3, by norm_num, by norm_num⟩
  · exact ⟨2797, 0, by norm_num, by norm_num⟩
  · exact ⟨2797, 1, by norm_num, by norm_num⟩
  · exact ⟨2801, 0, by norm_num, by norm_num⟩
  · exact ⟨2803, 0, by norm_num, by norm_num⟩
  · exact ⟨2803, 1, by norm_num, by norm_num⟩
  · exact ⟨2789, 3, by norm_num, by norm_num⟩
  · exact ⟨2801, 2, by norm_num, by norm_num⟩
  · exact ⟨2803, 2, by norm_num, by norm_num⟩
  · exact ⟨2741, 6, by norm_num, by norm_num⟩
  · exact ⟨2797, 3, by norm_num, by norm_num⟩
  · exact ⟨2767, 5, by norm_num, by norm_num⟩
  · exact ⟨2819, 0, by norm_num, by norm_num⟩
  · exact ⟨2819, 1, by norm_num, by norm_num⟩
  · exact ⟨2791, 4, by norm_num, by norm_num⟩
  · exact ⟨2753, 6, by norm_num, by norm_num⟩
  · exact ⟨2819, 2, by norm_num, by norm_num⟩
  · exact ⟨2797, 4, by norm_num, by norm_num⟩
  · exact ⟨2543, 12, by norm_num, by norm_num⟩
  · exact ⟨2833, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1417To1441 (k : ℕ) (hl : 1417 ≤ k) (hr : k < 1441) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2833, 1, by norm_num, by norm_num⟩
  · exact ⟨2837, 0, by norm_num, by norm_num⟩
  · exact ⟨2837, 1, by norm_num, by norm_num⟩
  · exact ⟨2833, 2, by norm_num, by norm_num⟩
  · exact ⟨2843, 0, by norm_num, by norm_num⟩
  · exact ⟨2843, 1, by norm_num, by norm_num⟩
  · exact ⟨2797, 5, by norm_num, by norm_num⟩
  · exact ⟨2777, 6, by norm_num, by norm_num⟩
  · exact ⟨2851, 0, by norm_num, by norm_num⟩
  · exact ⟨2851, 1, by norm_num, by norm_num⟩
  · exact ⟨2837, 3, by norm_num, by norm_num⟩
  · exact ⟨2857, 0, by norm_num, by norm_num⟩
  · exact ⟨2857, 1, by norm_num, by norm_num⟩
  · exact ⟨2861, 0, by norm_num, by norm_num⟩
  · exact ⟨2861, 1, by norm_num, by norm_num⟩
  · exact ⟨2857, 2, by norm_num, by norm_num⟩
  · exact ⟨2579, 12, by norm_num, by norm_num⟩
  · exact ⟨2861, 2, by norm_num, by norm_num⟩
  · exact ⟨2671, 10, by norm_num, by norm_num⟩
  · exact ⟨2801, 6, by norm_num, by norm_num⟩
  · exact ⟨2857, 3, by norm_num, by norm_num⟩
  · exact ⟨2749, 8, by norm_num, by norm_num⟩
  · exact ⟨2879, 0, by norm_num, by norm_num⟩
  · exact ⟨2879, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1393To1441 (k : ℕ) (hl : 1393 ≤ k) (hr : k < 1441) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1417
  · exact statementRange1393To1417 k hl h
  · exact statementRange1417To1441 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1345To1441 (k : ℕ) (hl : 1345 ≤ k) (hr : k < 1441) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1393
  · exact statementRange1345To1393 k hl h
  · exact statementRange1393To1441 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1249To1441 (k : ℕ) (hl : 1249 ≤ k) (hr : k < 1441) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1345
  · exact statementRange1249To1345 k hl h
  · exact statementRange1345To1441 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1081To1441 (k : ℕ) (hl : 1081 ≤ k) (hr : k < 1441) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1249
  · exact statementRange1081To1249 k hl h
  · exact statementRange1249To1441 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange721To1441 (k : ℕ) (hl : 721 ≤ k) (hr : k < 1441) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1081
  · exact statementRange721To1081 k hl h
  · exact statementRange1081To1441 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1To1441 (k : ℕ) (hl : 1 ≤ k) (hr : k < 1441) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 721
  · exact statementRange1To721 k hl h
  · exact statementRange721To1441 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1441To1465 (k : ℕ) (hl : 1441 ≤ k) (hr : k < 1465) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2851, 4, by norm_num, by norm_num⟩
  · exact ⟨2237, 18, by norm_num, by norm_num⟩
  · exact ⟨2887, 0, by norm_num, by norm_num⟩
  · exact ⟨2887, 1, by norm_num, by norm_num⟩
  · exact ⟨2819, 6, by norm_num, by norm_num⟩
  · exact ⟨2861, 4, by norm_num, by norm_num⟩
  · exact ⟨2887, 2, by norm_num, by norm_num⟩
  · exact ⟨2897, 0, by norm_num, by norm_num⟩
  · exact ⟨2897, 1, by norm_num, by norm_num⟩
  · exact ⟨2851, 5, by norm_num, by norm_num⟩
  · exact ⟨2903, 0, by norm_num, by norm_num⟩
  · exact ⟨2903, 1, by norm_num, by norm_num⟩
  · exact ⟨2857, 5, by norm_num, by norm_num⟩
  · exact ⟨2909, 0, by norm_num, by norm_num⟩
  · exact ⟨2909, 1, by norm_num, by norm_num⟩
  · exact ⟨2713, 10, by norm_num, by norm_num⟩
  · exact ⟨2897, 3, by norm_num, by norm_num⟩
  · exact ⟨2917, 0, by norm_num, by norm_num⟩
  · exact ⟨2917, 1, by norm_num, by norm_num⟩
  · exact ⟨2903, 3, by norm_num, by norm_num⟩
  · exact ⟨2851, 6, by norm_num, by norm_num⟩
  · exact ⟨2917, 2, by norm_num, by norm_num⟩
  · exact ⟨2927, 0, by norm_num, by norm_num⟩
  · exact ⟨2927, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1465To1489 (k : ℕ) (hl : 1465 ≤ k) (hr : k < 1489) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2833, 7, by norm_num, by norm_num⟩
  · exact ⟨2861, 6, by norm_num, by norm_num⟩
  · exact ⟨2927, 2, by norm_num, by norm_num⟩
  · exact ⟨2887, 5, by norm_num, by norm_num⟩
  · exact ⟨2939, 0, by norm_num, by norm_num⟩
  · exact ⟨2939, 1, by norm_num, by norm_num⟩
  · exact ⟨2551, 14, by norm_num, by norm_num⟩
  · exact ⟨2927, 3, by norm_num, by norm_num⟩
  · exact ⟨2939, 2, by norm_num, by norm_num⟩
  · exact ⟨2917, 4, by norm_num, by norm_num⟩
  · exact ⟨2879, 6, by norm_num, by norm_num⟩
  · exact ⟨2953, 0, by norm_num, by norm_num⟩
  · exact ⟨2953, 1, by norm_num, by norm_num⟩
  · exact ⟨2957, 0, by norm_num, by norm_num⟩
  · exact ⟨2957, 1, by norm_num, by norm_num⟩
  · exact ⟨2953, 2, by norm_num, by norm_num⟩
  · exact ⟨2963, 0, by norm_num, by norm_num⟩
  · exact ⟨2963, 1, by norm_num, by norm_num⟩
  · exact ⟨2917, 5, by norm_num, by norm_num⟩
  · exact ⟨2969, 0, by norm_num, by norm_num⟩
  · exact ⟨2971, 0, by norm_num, by norm_num⟩
  · exact ⟨2971, 1, by norm_num, by norm_num⟩
  · exact ⟨2957, 3, by norm_num, by norm_num⟩
  · exact ⟨2969, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1489To1513 (k : ℕ) (hl : 1489 ≤ k) (hr : k < 1513) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨2971, 2, by norm_num, by norm_num⟩
  · exact ⟨2963, 3, by norm_num, by norm_num⟩
  · exact ⟨2741, 11, by norm_num, by norm_num⟩
  · exact ⟨2953, 4, by norm_num, by norm_num⟩
  · exact ⟨2969, 3, by norm_num, by norm_num⟩
  · exact ⟨2971, 3, by norm_num, by norm_num⟩
  · exact ⟨2791, 10, by norm_num, by norm_num⟩
  · exact ⟨2543, 15, by norm_num, by norm_num⟩
  · exact ⟨2963, 4, by norm_num, by norm_num⟩
  · exact ⟨2797, 10, by norm_num, by norm_num⟩
  · exact ⟨2999, 0, by norm_num, by norm_num⟩
  · exact ⟨3001, 0, by norm_num, by norm_num⟩
  · exact ⟨3001, 1, by norm_num, by norm_num⟩
  · exact ⟨2843, 9, by norm_num, by norm_num⟩
  · exact ⟨2999, 2, by norm_num, by norm_num⟩
  · exact ⟨3001, 2, by norm_num, by norm_num⟩
  · exact ⟨3011, 0, by norm_num, by norm_num⟩
  · exact ⟨3011, 1, by norm_num, by norm_num⟩
  · exact ⟨2917, 7, by norm_num, by norm_num⟩
  · exact ⟨2999, 3, by norm_num, by norm_num⟩
  · exact ⟨3019, 0, by norm_num, by norm_num⟩
  · exact ⟨3019, 1, by norm_num, by norm_num⟩
  · exact ⟨3023, 0, by norm_num, by norm_num⟩
  · exact ⟨3023, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1465To1513 (k : ℕ) (hl : 1465 ≤ k) (hr : k < 1513) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1489
  · exact statementRange1465To1489 k hl h
  · exact statementRange1489To1513 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1441To1513 (k : ℕ) (hl : 1441 ≤ k) (hr : k < 1513) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1465
  · exact statementRange1441To1465 k hl h
  · exact statementRange1465To1513 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1513To1537 (k : ℕ) (hl : 1513 ≤ k) (hr : k < 1537) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3019, 2, by norm_num, by norm_num⟩
  · exact ⟨3011, 3, by norm_num, by norm_num⟩
  · exact ⟨3023, 2, by norm_num, by norm_num⟩
  · exact ⟨3001, 4, by norm_num, by norm_num⟩
  · exact ⟨2963, 6, by norm_num, by norm_num⟩
  · exact ⟨3037, 0, by norm_num, by norm_num⟩
  · exact ⟨3037, 1, by norm_num, by norm_num⟩
  · exact ⟨3041, 0, by norm_num, by norm_num⟩
  · exact ⟨3041, 1, by norm_num, by norm_num⟩
  · exact ⟨3037, 2, by norm_num, by norm_num⟩
  · exact ⟨2399, 18, by norm_num, by norm_num⟩
  · exact ⟨3049, 0, by norm_num, by norm_num⟩
  · exact ⟨3049, 1, by norm_num, by norm_num⟩
  · exact ⟨1901, 24, by norm_num, by norm_num⟩
  · exact ⟨3037, 3, by norm_num, by norm_num⟩
  · exact ⟨3049, 2, by norm_num, by norm_num⟩
  · exact ⟨3041, 3, by norm_num, by norm_num⟩
  · exact ⟨3061, 0, by norm_num, by norm_num⟩
  · exact ⟨3061, 1, by norm_num, by norm_num⟩
  · exact ⟨2903, 9, by norm_num, by norm_num⟩
  · exact ⟨3067, 0, by norm_num, by norm_num⟩
  · exact ⟨3067, 1, by norm_num, by norm_num⟩
  · exact ⟨2999, 6, by norm_num, by norm_num⟩
  · exact ⟨3041, 4, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1537To1561 (k : ℕ) (hl : 1537 ≤ k) (hr : k < 1561) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3067, 2, by norm_num, by norm_num⟩
  · exact ⟨2789, 12, by norm_num, by norm_num⟩
  · exact ⟨3079, 0, by norm_num, by norm_num⟩
  · exact ⟨3079, 1, by norm_num, by norm_num⟩
  · exact ⟨3083, 0, by norm_num, by norm_num⟩
  · exact ⟨3083, 1, by norm_num, by norm_num⟩
  · exact ⟨3079, 2, by norm_num, by norm_num⟩
  · exact ⟨3089, 0, by norm_num, by norm_num⟩
  · exact ⟨3089, 1, by norm_num, by norm_num⟩
  · exact ⟨3061, 4, by norm_num, by norm_num⟩
  · exact ⟨3023, 6, by norm_num, by norm_num⟩
  · exact ⟨3089, 2, by norm_num, by norm_num⟩
  · exact ⟨3067, 4, by norm_num, by norm_num⟩
  · exact ⟨3083, 3, by norm_num, by norm_num⟩
  · exact ⟨2903, 10, by norm_num, by norm_num⟩
  · exact ⟨2767, 13, by norm_num, by norm_num⟩
  · exact ⟨3089, 3, by norm_num, by norm_num⟩
  · exact ⟨3109, 0, by norm_num, by norm_num⟩
  · exact ⟨3109, 1, by norm_num, by norm_num⟩
  · exact ⟨3041, 6, by norm_num, by norm_num⟩
  · exact ⟨3083, 4, by norm_num, by norm_num⟩
  · exact ⟨3109, 2, by norm_num, by norm_num⟩
  · exact ⟨3119, 0, by norm_num, by norm_num⟩
  · exact ⟨3121, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1513To1561 (k : ℕ) (hl : 1513 ≤ k) (hr : k < 1561) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1537
  · exact statementRange1513To1537 k hl h
  · exact statementRange1537To1561 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1561To1585 (k : ℕ) (hl : 1561 ≤ k) (hr : k < 1585) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3121, 1, by norm_num, by norm_num⟩
  · exact ⟨2963, 9, by norm_num, by norm_num⟩
  · exact ⟨3119, 2, by norm_num, by norm_num⟩
  · exact ⟨3121, 2, by norm_num, by norm_num⟩
  · exact ⟨2969, 9, by norm_num, by norm_num⟩
  · exact ⟨3083, 5, by norm_num, by norm_num⟩
  · exact ⟨3037, 7, by norm_num, by norm_num⟩
  · exact ⟨3137, 0, by norm_num, by norm_num⟩
  · exact ⟨3137, 1, by norm_num, by norm_num⟩
  · exact ⟨3109, 4, by norm_num, by norm_num⟩
  · exact ⟨2693, 15, by norm_num, by norm_num⟩
  · exact ⟨3137, 2, by norm_num, by norm_num⟩
  · exact ⟨3049, 7, by norm_num, by norm_num⟩
  · exact ⟨2861, 12, by norm_num, by norm_num⟩
  · exact ⟨3119, 4, by norm_num, by norm_num⟩
  · exact ⟨3121, 4, by norm_num, by norm_num⟩
  · exact ⟨3137, 3, by norm_num, by norm_num⟩
  · exact ⟨2957, 10, by norm_num, by norm_num⟩
  · exact ⟨3109, 5, by norm_num, by norm_num⟩
  · exact ⟨3089, 6, by norm_num, by norm_num⟩
  · exact ⟨3163, 0, by norm_num, by norm_num⟩
  · exact ⟨3163, 1, by norm_num, by norm_num⟩
  · exact ⟨3167, 0, by norm_num, by norm_num⟩
  · exact ⟨3169, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1585To1609 (k : ℕ) (hl : 1585 ≤ k) (hr : k < 1609) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3169, 1, by norm_num, by norm_num⟩
  · exact ⟨3011, 9, by norm_num, by norm_num⟩
  · exact ⟨3167, 2, by norm_num, by norm_num⟩
  · exact ⟨3169, 2, by norm_num, by norm_num⟩
  · exact ⟨2729, 15, by norm_num, by norm_num⟩
  · exact ⟨3181, 0, by norm_num, by norm_num⟩
  · exact ⟨3181, 1, by norm_num, by norm_num⟩
  · exact ⟨3167, 3, by norm_num, by norm_num⟩
  · exact ⟨3187, 0, by norm_num, by norm_num⟩
  · exact ⟨3187, 1, by norm_num, by norm_num⟩
  · exact ⟨3191, 0, by norm_num, by norm_num⟩
  · exact ⟨3191, 1, by norm_num, by norm_num⟩
  · exact ⟨3187, 2, by norm_num, by norm_num⟩
  · exact ⟨2909, 12, by norm_num, by norm_num⟩
  · exact ⟨3191, 2, by norm_num, by norm_num⟩
  · exact ⟨3169, 4, by norm_num, by norm_num⟩
  · exact ⟨3203, 0, by norm_num, by norm_num⟩
  · exact ⟨3203, 1, by norm_num, by norm_num⟩
  · exact ⟨3109, 7, by norm_num, by norm_num⟩
  · exact ⟨3209, 0, by norm_num, by norm_num⟩
  · exact ⟨3209, 1, by norm_num, by norm_num⟩
  · exact ⟨3181, 4, by norm_num, by norm_num⟩
  · exact ⟨2927, 12, by norm_num, by norm_num⟩
  · exact ⟨3217, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1561To1609 (k : ℕ) (hl : 1561 ≤ k) (hr : k < 1609) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1585
  · exact statementRange1561To1585 k hl h
  · exact statementRange1585To1609 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1513To1609 (k : ℕ) (hl : 1513 ≤ k) (hr : k < 1609) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1561
  · exact statementRange1513To1561 k hl h
  · exact statementRange1561To1609 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1441To1609 (k : ℕ) (hl : 1441 ≤ k) (hr : k < 1609) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1513
  · exact statementRange1441To1513 k hl h
  · exact statementRange1513To1609 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1609To1633 (k : ℕ) (hl : 1609 ≤ k) (hr : k < 1633) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3217, 1, by norm_num, by norm_num⟩
  · exact ⟨3221, 0, by norm_num, by norm_num⟩
  · exact ⟨3221, 1, by norm_num, by norm_num⟩
  · exact ⟨3217, 2, by norm_num, by norm_num⟩
  · exact ⟨3209, 3, by norm_num, by norm_num⟩
  · exact ⟨3229, 0, by norm_num, by norm_num⟩
  · exact ⟨3229, 1, by norm_num, by norm_num⟩
  · exact ⟨2351, 21, by norm_num, by norm_num⟩
  · exact ⟨3217, 3, by norm_num, by norm_num⟩
  · exact ⟨3229, 2, by norm_num, by norm_num⟩
  · exact ⟨3221, 3, by norm_num, by norm_num⟩
  · exact ⟨3209, 4, by norm_num, by norm_num⟩
  · exact ⟨3001, 11, by norm_num, by norm_num⟩
  · exact ⟨3083, 9, by norm_num, by norm_num⟩
  · exact ⟨3229, 3, by norm_num, by norm_num⟩
  · exact ⟨3217, 4, by norm_num, by norm_num⟩
  · exact ⟨3251, 0, by norm_num, by norm_num⟩
  · exact ⟨3253, 0, by norm_num, by norm_num⟩
  · exact ⟨3253, 1, by norm_num, by norm_num⟩
  · exact ⟨3257, 0, by norm_num, by norm_num⟩
  · exact ⟨3259, 0, by norm_num, by norm_num⟩
  · exact ⟨3259, 1, by norm_num, by norm_num⟩
  · exact ⟨3191, 6, by norm_num, by norm_num⟩
  · exact ⟨3257, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1633To1657 (k : ℕ) (hl : 1633 ≤ k) (hr : k < 1657) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3259, 2, by norm_num, by norm_num⟩
  · exact ⟨3251, 3, by norm_num, by norm_num⟩
  · exact ⟨3271, 0, by norm_num, by norm_num⟩
  · exact ⟨3271, 1, by norm_num, by norm_num⟩
  · exact ⟨3257, 3, by norm_num, by norm_num⟩
  · exact ⟨3259, 3, by norm_num, by norm_num⟩
  · exact ⟨3271, 2, by norm_num, by norm_num⟩
  · exact ⟨3209, 6, by norm_num, by norm_num⟩
  · exact ⟨3251, 4, by norm_num, by norm_num⟩
  · exact ⟨3253, 4, by norm_num, by norm_num⟩
  · exact ⟨2999, 12, by norm_num, by norm_num⟩
  · exact ⟨3271, 3, by norm_num, by norm_num⟩
  · exact ⟨3259, 4, by norm_num, by norm_num⟩
  · exact ⟨3221, 6, by norm_num, by norm_num⟩
  · exact ⟨3167, 8, by norm_num, by norm_num⟩
  · exact ⟨3169, 8, by norm_num, by norm_num⟩
  · exact ⟨3299, 0, by norm_num, by norm_num⟩
  · exact ⟨3301, 0, by norm_num, by norm_num⟩
  · exact ⟨3301, 1, by norm_num, by norm_num⟩
  · exact ⟨2657, 18, by norm_num, by norm_num⟩
  · exact ⟨3307, 0, by norm_num, by norm_num⟩
  · exact ⟨3307, 1, by norm_num, by norm_num⟩
  · exact ⟨3023, 12, by norm_num, by norm_num⟩
  · exact ⟨3313, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1609To1657 (k : ℕ) (hl : 1609 ≤ k) (hr : k < 1657) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1633
  · exact statementRange1609To1633 k hl h
  · exact statementRange1633To1657 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1657To1681 (k : ℕ) (hl : 1657 ≤ k) (hr : k < 1681) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3313, 1, by norm_num, by norm_num⟩
  · exact ⟨3299, 3, by norm_num, by norm_num⟩
  · exact ⟨3319, 0, by norm_num, by norm_num⟩
  · exact ⟨3319, 1, by norm_num, by norm_num⟩
  · exact ⟨3323, 0, by norm_num, by norm_num⟩
  · exact ⟨3323, 1, by norm_num, by norm_num⟩
  · exact ⟨3319, 2, by norm_num, by norm_num⟩
  · exact ⟨3329, 0, by norm_num, by norm_num⟩
  · exact ⟨3331, 0, by norm_num, by norm_num⟩
  · exact ⟨3331, 1, by norm_num, by norm_num⟩
  · exact ⟨2687, 18, by norm_num, by norm_num⟩
  · exact ⟨3329, 2, by norm_num, by norm_num⟩
  · exact ⟨3331, 2, by norm_num, by norm_num⟩
  · exact ⟨3323, 3, by norm_num, by norm_num⟩
  · exact ⟨3343, 0, by norm_num, by norm_num⟩
  · exact ⟨3343, 1, by norm_num, by norm_num⟩
  · exact ⟨3347, 0, by norm_num, by norm_num⟩
  · exact ⟨3347, 1, by norm_num, by norm_num⟩
  · exact ⟨3343, 2, by norm_num, by norm_num⟩
  · exact ⟨3191, 9, by norm_num, by norm_num⟩
  · exact ⟨3347, 2, by norm_num, by norm_num⟩
  · exact ⟨3307, 5, by norm_num, by norm_num⟩
  · exact ⟨3359, 0, by norm_num, by norm_num⟩
  · exact ⟨3361, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1681To1705 (k : ℕ) (hl : 1681 ≤ k) (hr : k < 1705) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3361, 1, by norm_num, by norm_num⟩
  · exact ⟨3347, 3, by norm_num, by norm_num⟩
  · exact ⟨3359, 2, by norm_num, by norm_num⟩
  · exact ⟨3361, 2, by norm_num, by norm_num⟩
  · exact ⟨3371, 0, by norm_num, by norm_num⟩
  · exact ⟨3373, 0, by norm_num, by norm_num⟩
  · exact ⟨3373, 1, by norm_num, by norm_num⟩
  · exact ⟨3359, 3, by norm_num, by norm_num⟩
  · exact ⟨3371, 2, by norm_num, by norm_num⟩
  · exact ⟨3373, 2, by norm_num, by norm_num⟩
  · exact ⟨3221, 9, by norm_num, by norm_num⟩
  · exact ⟨3313, 6, by norm_num, by norm_num⟩
  · exact ⟨3259, 8, by norm_num, by norm_num⟩
  · exact ⟨3389, 0, by norm_num, by norm_num⟩
  · exact ⟨3391, 0, by norm_num, by norm_num⟩
  · exact ⟨3391, 1, by norm_num, by norm_num⟩
  · exact ⟨3323, 6, by norm_num, by norm_num⟩
  · exact ⟨3389, 2, by norm_num, by norm_num⟩
  · exact ⟨3391, 2, by norm_num, by norm_num⟩
  · exact ⟨3329, 6, by norm_num, by norm_num⟩
  · exact ⟨3371, 4, by norm_num, by norm_num⟩
  · exact ⟨3373, 4, by norm_num, by norm_num⟩
  · exact ⟨3407, 0, by norm_num, by norm_num⟩
  · exact ⟨3407, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1657To1705 (k : ℕ) (hl : 1657 ≤ k) (hr : k < 1705) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1681
  · exact statementRange1657To1681 k hl h
  · exact statementRange1681To1705 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1609To1705 (k : ℕ) (hl : 1609 ≤ k) (hr : k < 1705) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1657
  · exact statementRange1609To1657 k hl h
  · exact statementRange1657To1705 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1705To1729 (k : ℕ) (hl : 1705 ≤ k) (hr : k < 1729) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3361, 5, by norm_num, by norm_num⟩
  · exact ⟨3413, 0, by norm_num, by norm_num⟩
  · exact ⟨3413, 1, by norm_num, by norm_num⟩
  · exact ⟨3319, 7, by norm_num, by norm_num⟩
  · exact ⟨3347, 6, by norm_num, by norm_num⟩
  · exact ⟨3413, 2, by norm_num, by norm_num⟩
  · exact ⟨3391, 4, by norm_num, by norm_num⟩
  · exact ⟨3407, 3, by norm_num, by norm_num⟩
  · exact ⟨3329, 7, by norm_num, by norm_num⟩
  · exact ⟨3331, 7, by norm_num, by norm_num⟩
  · exact ⟨3413, 3, by norm_num, by norm_num⟩
  · exact ⟨3433, 0, by norm_num, by norm_num⟩
  · exact ⟨3433, 1, by norm_num, by norm_num⟩
  · exact ⟨2789, 18, by norm_num, by norm_num⟩
  · exact ⟨3407, 4, by norm_num, by norm_num⟩
  · exact ⟨3433, 2, by norm_num, by norm_num⟩
  · exact ⟨3371, 6, by norm_num, by norm_num⟩
  · exact ⟨3413, 4, by norm_num, by norm_num⟩
  · exact ⟨3319, 8, by norm_num, by norm_num⟩
  · exact ⟨3449, 0, by norm_num, by norm_num⟩
  · exact ⟨3449, 1, by norm_num, by norm_num⟩
  · exact ⟨3253, 10, by norm_num, by norm_num⟩
  · exact ⟨3167, 12, by norm_num, by norm_num⟩
  · exact ⟨3457, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1729To1753 (k : ℕ) (hl : 1729 ≤ k) (hr : k < 1753) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3457, 1, by norm_num, by norm_num⟩
  · exact ⟨3461, 0, by norm_num, by norm_num⟩
  · exact ⟨3463, 0, by norm_num, by norm_num⟩
  · exact ⟨3463, 1, by norm_num, by norm_num⟩
  · exact ⟨3467, 0, by norm_num, by norm_num⟩
  · exact ⟨3469, 0, by norm_num, by norm_num⟩
  · exact ⟨3469, 1, by norm_num, by norm_num⟩
  · exact ⟨3023, 15, by norm_num, by norm_num⟩
  · exact ⟨3467, 2, by norm_num, by norm_num⟩
  · exact ⟨3469, 2, by norm_num, by norm_num⟩
  · exact ⟨3461, 3, by norm_num, by norm_num⟩
  · exact ⟨3463, 3, by norm_num, by norm_num⟩
  · exact ⟨3433, 5, by norm_num, by norm_num⟩
  · exact ⟨3467, 3, by norm_num, by norm_num⟩
  · exact ⟨3469, 3, by norm_num, by norm_num⟩
  · exact ⟨3457, 4, by norm_num, by norm_num⟩
  · exact ⟨3491, 0, by norm_num, by norm_num⟩
  · exact ⟨3491, 1, by norm_num, by norm_num⟩
  · exact ⟨3463, 4, by norm_num, by norm_num⟩
  · exact ⟨3209, 12, by norm_num, by norm_num⟩
  · exact ⟨3499, 0, by norm_num, by norm_num⟩
  · exact ⟨3499, 1, by norm_num, by norm_num⟩
  · exact ⟨2621, 21, by norm_num, by norm_num⟩
  · exact ⟨3433, 6, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1705To1753 (k : ℕ) (hl : 1705 ≤ k) (hr : k < 1753) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1729
  · exact statementRange1705To1729 k hl h
  · exact statementRange1729To1753 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1753To1777 (k : ℕ) (hl : 1753 ≤ k) (hr : k < 1777) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3499, 2, by norm_num, by norm_num⟩
  · exact ⟨3491, 3, by norm_num, by norm_num⟩
  · exact ⟨3511, 0, by norm_num, by norm_num⟩
  · exact ⟨3511, 1, by norm_num, by norm_num⟩
  · exact ⟨2633, 21, by norm_num, by norm_num⟩
  · exact ⟨3517, 0, by norm_num, by norm_num⟩
  · exact ⟨3517, 1, by norm_num, by norm_num⟩
  · exact ⟨3449, 6, by norm_num, by norm_num⟩
  · exact ⟨3491, 4, by norm_num, by norm_num⟩
  · exact ⟨3517, 2, by norm_num, by norm_num⟩
  · exact ⟨3527, 0, by norm_num, by norm_num⟩
  · exact ⟨3529, 0, by norm_num, by norm_num⟩
  · exact ⟨3529, 1, by norm_num, by norm_num⟩
  · exact ⟨3533, 0, by norm_num, by norm_num⟩
  · exact ⟨3533, 1, by norm_num, by norm_num⟩
  · exact ⟨3529, 2, by norm_num, by norm_num⟩
  · exact ⟨3539, 0, by norm_num, by norm_num⟩
  · exact ⟨3541, 0, by norm_num, by norm_num⟩
  · exact ⟨3541, 1, by norm_num, by norm_num⟩
  · exact ⟨3527, 3, by norm_num, by norm_num⟩
  · exact ⟨3547, 0, by norm_num, by norm_num⟩
  · exact ⟨3547, 1, by norm_num, by norm_num⟩
  · exact ⟨3533, 3, by norm_num, by norm_num⟩
  · exact ⟨3391, 9, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1777To1801 (k : ℕ) (hl : 1777 ≤ k) (hr : k < 1801) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3547, 2, by norm_num, by norm_num⟩
  · exact ⟨3557, 0, by norm_num, by norm_num⟩
  · exact ⟨3559, 0, by norm_num, by norm_num⟩
  · exact ⟨3559, 1, by norm_num, by norm_num⟩
  · exact ⟨3491, 6, by norm_num, by norm_num⟩
  · exact ⟨3557, 2, by norm_num, by norm_num⟩
  · exact ⟨3559, 2, by norm_num, by norm_num⟩
  · exact ⟨3407, 9, by norm_num, by norm_num⟩
  · exact ⟨3571, 0, by norm_num, by norm_num⟩
  · exact ⟨3571, 1, by norm_num, by norm_num⟩
  · exact ⟨3557, 3, by norm_num, by norm_num⟩
  · exact ⟨3559, 3, by norm_num, by norm_num⟩
  · exact ⟨3571, 2, by norm_num, by norm_num⟩
  · exact ⟨3581, 0, by norm_num, by norm_num⟩
  · exact ⟨3583, 0, by norm_num, by norm_num⟩
  · exact ⟨3583, 1, by norm_num, by norm_num⟩
  · exact ⟨3299, 12, by norm_num, by norm_num⟩
  · exact ⟨3581, 2, by norm_num, by norm_num⟩
  · exact ⟨3583, 2, by norm_num, by norm_num⟩
  · exact ⟨3593, 0, by norm_num, by norm_num⟩
  · exact ⟨3593, 1, by norm_num, by norm_num⟩
  · exact ⟨3547, 5, by norm_num, by norm_num⟩
  · exact ⟨3581, 3, by norm_num, by norm_num⟩
  · exact ⟨3593, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1753To1801 (k : ℕ) (hl : 1753 ≤ k) (hr : k < 1801) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1777
  · exact statementRange1753To1777 k hl h
  · exact statementRange1777To1801 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1705To1801 (k : ℕ) (hl : 1705 ≤ k) (hr : k < 1801) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1753
  · exact statementRange1705To1753 k hl h
  · exact statementRange1753To1801 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1609To1801 (k : ℕ) (hl : 1609 ≤ k) (hr : k < 1801) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1705
  · exact statementRange1609To1705 k hl h
  · exact statementRange1705To1801 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1441To1801 (k : ℕ) (hl : 1441 ≤ k) (hr : k < 1801) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1609
  · exact statementRange1441To1609 k hl h
  · exact statementRange1609To1801 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1801To1825 (k : ℕ) (hl : 1801 ≤ k) (hr : k < 1825) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3571, 4, by norm_num, by norm_num⟩
  · exact ⟨3533, 6, by norm_num, by norm_num⟩
  · exact ⟨3607, 0, by norm_num, by norm_num⟩
  · exact ⟨3607, 1, by norm_num, by norm_num⟩
  · exact ⟨3593, 3, by norm_num, by norm_num⟩
  · exact ⟨3613, 0, by norm_num, by norm_num⟩
  · exact ⟨3613, 1, by norm_num, by norm_num⟩
  · exact ⟨3617, 0, by norm_num, by norm_num⟩
  · exact ⟨3617, 1, by norm_num, by norm_num⟩
  · exact ⟨3613, 2, by norm_num, by norm_num⟩
  · exact ⟨3623, 0, by norm_num, by norm_num⟩
  · exact ⟨3623, 1, by norm_num, by norm_num⟩
  · exact ⟨3529, 7, by norm_num, by norm_num⟩
  · exact ⟨3557, 6, by norm_num, by norm_num⟩
  · exact ⟨3631, 0, by norm_num, by norm_num⟩
  · exact ⟨3631, 1, by norm_num, by norm_num⟩
  · exact ⟨3617, 3, by norm_num, by norm_num⟩
  · exact ⟨3637, 0, by norm_num, by norm_num⟩
  · exact ⟨3637, 1, by norm_num, by norm_num⟩
  · exact ⟨3623, 3, by norm_num, by norm_num⟩
  · exact ⟨3643, 0, by norm_num, by norm_num⟩
  · exact ⟨3643, 1, by norm_num, by norm_num⟩
  · exact ⟨3359, 12, by norm_num, by norm_num⟩
  · exact ⟨3631, 3, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1825To1849 (k : ℕ) (hl : 1825 ≤ k) (hr : k < 1849) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3643, 2, by norm_num, by norm_num⟩
  · exact ⟨3581, 6, by norm_num, by norm_num⟩
  · exact ⟨3637, 3, by norm_num, by norm_num⟩
  · exact ⟨3607, 5, by norm_num, by norm_num⟩
  · exact ⟨3659, 0, by norm_num, by norm_num⟩
  · exact ⟨3659, 1, by norm_num, by norm_num⟩
  · exact ⟨3631, 4, by norm_num, by norm_num⟩
  · exact ⟨3593, 6, by norm_num, by norm_num⟩
  · exact ⟨3659, 2, by norm_num, by norm_num⟩
  · exact ⟨3637, 4, by norm_num, by norm_num⟩
  · exact ⟨3671, 0, by norm_num, by norm_num⟩
  · exact ⟨3673, 0, by norm_num, by norm_num⟩
  · exact ⟨3673, 1, by norm_num, by norm_num⟩
  · exact ⟨3677, 0, by norm_num, by norm_num⟩
  · exact ⟨3677, 1, by norm_num, by norm_num⟩
  · exact ⟨3673, 2, by norm_num, by norm_num⟩
  · exact ⟨2801, 21, by norm_num, by norm_num⟩
  · exact ⟨3677, 2, by norm_num, by norm_num⟩
  · exact ⟨3637, 5, by norm_num, by norm_num⟩
  · exact ⟨3671, 3, by norm_num, by norm_num⟩
  · exact ⟨3691, 0, by norm_num, by norm_num⟩
  · exact ⟨3691, 1, by norm_num, by norm_num⟩
  · exact ⟨3677, 3, by norm_num, by norm_num⟩
  · exact ⟨3697, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1849To1873 (k : ℕ) (hl : 1849 ≤ k) (hr : k < 1873) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3697, 1, by norm_num, by norm_num⟩
  · exact ⟨3701, 0, by norm_num, by norm_num⟩
  · exact ⟨3701, 1, by norm_num, by norm_num⟩
  · exact ⟨3697, 2, by norm_num, by norm_num⟩
  · exact ⟨3257, 15, by norm_num, by norm_num⟩
  · exact ⟨3709, 0, by norm_num, by norm_num⟩
  · exact ⟨3709, 1, by norm_num, by norm_num⟩
  · exact ⟨1913, 30, by norm_num, by norm_num⟩
  · exact ⟨3697, 3, by norm_num, by norm_num⟩
  · exact ⟨3709, 2, by norm_num, by norm_num⟩
  · exact ⟨3719, 0, by norm_num, by norm_num⟩
  · exact ⟨3719, 1, by norm_num, by norm_num⟩
  · exact ⟨3691, 4, by norm_num, by norm_num⟩
  · exact ⟨2843, 21, by norm_num, by norm_num⟩
  · exact ⟨3727, 0, by norm_num, by norm_num⟩
  · exact ⟨3727, 1, by norm_num, by norm_num⟩
  · exact ⟨3659, 6, by norm_num, by norm_num⟩
  · exact ⟨3733, 0, by norm_num, by norm_num⟩
  · exact ⟨3733, 1, by norm_num, by norm_num⟩
  · exact ⟨3719, 3, by norm_num, by norm_num⟩
  · exact ⟨3739, 0, by norm_num, by norm_num⟩
  · exact ⟨3739, 1, by norm_num, by norm_num⟩
  · exact ⟨3671, 6, by norm_num, by norm_num⟩
  · exact ⟨3727, 3, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1825To1873 (k : ℕ) (hl : 1825 ≤ k) (hr : k < 1873) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1849
  · exact statementRange1825To1849 k hl h
  · exact statementRange1849To1873 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1801To1873 (k : ℕ) (hl : 1801 ≤ k) (hr : k < 1873) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1825
  · exact statementRange1801To1825 k hl h
  · exact statementRange1825To1873 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1873To1897 (k : ℕ) (hl : 1873 ≤ k) (hr : k < 1897) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3739, 2, by norm_num, by norm_num⟩
  · exact ⟨3677, 6, by norm_num, by norm_num⟩
  · exact ⟨3733, 3, by norm_num, by norm_num⟩
  · exact ⟨3511, 11, by norm_num, by norm_num⟩
  · exact ⟨3593, 9, by norm_num, by norm_num⟩
  · exact ⟨3739, 3, by norm_num, by norm_num⟩
  · exact ⟨3727, 4, by norm_num, by norm_num⟩
  · exact ⟨3761, 0, by norm_num, by norm_num⟩
  · exact ⟨3761, 1, by norm_num, by norm_num⟩
  · exact ⟨3733, 4, by norm_num, by norm_num⟩
  · exact ⟨3767, 0, by norm_num, by norm_num⟩
  · exact ⟨3769, 0, by norm_num, by norm_num⟩
  · exact ⟨3769, 1, by norm_num, by norm_num⟩
  · exact ⟨3701, 6, by norm_num, by norm_num⟩
  · exact ⟨3767, 2, by norm_num, by norm_num⟩
  · exact ⟨3769, 2, by norm_num, by norm_num⟩
  · exact ⟨3779, 0, by norm_num, by norm_num⟩
  · exact ⟨3779, 1, by norm_num, by norm_num⟩
  · exact ⟨3733, 5, by norm_num, by norm_num⟩
  · exact ⟨3767, 3, by norm_num, by norm_num⟩
  · exact ⟨3779, 2, by norm_num, by norm_num⟩
  · exact ⟨3739, 5, by norm_num, by norm_num⟩
  · exact ⟨3719, 6, by norm_num, by norm_num⟩
  · exact ⟨3793, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1897To1921 (k : ℕ) (hl : 1897 ≤ k) (hr : k < 1921) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3793, 1, by norm_num, by norm_num⟩
  · exact ⟨3797, 0, by norm_num, by norm_num⟩
  · exact ⟨3797, 1, by norm_num, by norm_num⟩
  · exact ⟨3793, 2, by norm_num, by norm_num⟩
  · exact ⟨3803, 0, by norm_num, by norm_num⟩
  · exact ⟨3803, 1, by norm_num, by norm_num⟩
  · exact ⟨3709, 7, by norm_num, by norm_num⟩
  · exact ⟨3359, 15, by norm_num, by norm_num⟩
  · exact ⟨3803, 2, by norm_num, by norm_num⟩
  · exact ⟨3613, 10, by norm_num, by norm_num⟩
  · exact ⟨3797, 3, by norm_num, by norm_num⟩
  · exact ⟨3767, 5, by norm_num, by norm_num⟩
  · exact ⟨3769, 5, by norm_num, by norm_num⟩
  · exact ⟨3821, 0, by norm_num, by norm_num⟩
  · exact ⟨3823, 0, by norm_num, by norm_num⟩
  · exact ⟨3823, 1, by norm_num, by norm_num⟩
  · exact ⟨3539, 12, by norm_num, by norm_num⟩
  · exact ⟨3821, 2, by norm_num, by norm_num⟩
  · exact ⟨3823, 2, by norm_num, by norm_num⟩
  · exact ⟨3833, 0, by norm_num, by norm_num⟩
  · exact ⟨3833, 1, by norm_num, by norm_num⟩
  · exact ⟨3739, 7, by norm_num, by norm_num⟩
  · exact ⟨3821, 3, by norm_num, by norm_num⟩
  · exact ⟨3833, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1873To1921 (k : ℕ) (hl : 1873 ≤ k) (hr : k < 1921) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1897
  · exact statementRange1873To1897 k hl h
  · exact statementRange1897To1921 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1921To1945 (k : ℕ) (hl : 1921 ≤ k) (hr : k < 1945) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3793, 5, by norm_num, by norm_num⟩
  · exact ⟨3557, 12, by norm_num, by norm_num⟩
  · exact ⟨3847, 0, by norm_num, by norm_num⟩
  · exact ⟨3847, 1, by norm_num, by norm_num⟩
  · exact ⟨3851, 0, by norm_num, by norm_num⟩
  · exact ⟨3853, 0, by norm_num, by norm_num⟩
  · exact ⟨3853, 1, by norm_num, by norm_num⟩
  · exact ⟨3407, 15, by norm_num, by norm_num⟩
  · exact ⟨3851, 2, by norm_num, by norm_num⟩
  · exact ⟨3853, 2, by norm_num, by norm_num⟩
  · exact ⟨3863, 0, by norm_num, by norm_num⟩
  · exact ⟨3863, 1, by norm_num, by norm_num⟩
  · exact ⟨3769, 7, by norm_num, by norm_num⟩
  · exact ⟨3851, 3, by norm_num, by norm_num⟩
  · exact ⟨3863, 2, by norm_num, by norm_num⟩
  · exact ⟨3823, 5, by norm_num, by norm_num⟩
  · exact ⟨3803, 6, by norm_num, by norm_num⟩
  · exact ⟨3877, 0, by norm_num, by norm_num⟩
  · exact ⟨3877, 1, by norm_num, by norm_num⟩
  · exact ⟨3881, 0, by norm_num, by norm_num⟩
  · exact ⟨3881, 1, by norm_num, by norm_num⟩
  · exact ⟨3877, 2, by norm_num, by norm_num⟩
  · exact ⟨2087, 30, by norm_num, by norm_num⟩
  · exact ⟨3889, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1945To1969 (k : ℕ) (hl : 1945 ≤ k) (hr : k < 1969) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3889, 1, by norm_num, by norm_num⟩
  · exact ⟨3821, 6, by norm_num, by norm_num⟩
  · exact ⟨3877, 3, by norm_num, by norm_num⟩
  · exact ⟨3889, 2, by norm_num, by norm_num⟩
  · exact ⟨3881, 3, by norm_num, by norm_num⟩
  · exact ⟨3851, 5, by norm_num, by norm_num⟩
  · exact ⟨3853, 5, by norm_num, by norm_num⟩
  · exact ⟨3833, 6, by norm_num, by norm_num⟩
  · exact ⟨3907, 0, by norm_num, by norm_num⟩
  · exact ⟨3907, 1, by norm_num, by norm_num⟩
  · exact ⟨3911, 0, by norm_num, by norm_num⟩
  · exact ⟨3911, 1, by norm_num, by norm_num⟩
  · exact ⟨3907, 2, by norm_num, by norm_num⟩
  · exact ⟨3917, 0, by norm_num, by norm_num⟩
  · exact ⟨3919, 0, by norm_num, by norm_num⟩
  · exact ⟨3919, 1, by norm_num, by norm_num⟩
  · exact ⟨3923, 0, by norm_num, by norm_num⟩
  · exact ⟨3923, 1, by norm_num, by norm_num⟩
  · exact ⟨3919, 2, by norm_num, by norm_num⟩
  · exact ⟨3929, 0, by norm_num, by norm_num⟩
  · exact ⟨3931, 0, by norm_num, by norm_num⟩
  · exact ⟨3931, 1, by norm_num, by norm_num⟩
  · exact ⟨3917, 3, by norm_num, by norm_num⟩
  · exact ⟨3929, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1921To1969 (k : ℕ) (hl : 1921 ≤ k) (hr : k < 1969) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1945
  · exact statementRange1921To1945 k hl h
  · exact statementRange1945To1969 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1873To1969 (k : ℕ) (hl : 1873 ≤ k) (hr : k < 1969) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1921
  · exact statementRange1873To1921 k hl h
  · exact statementRange1921To1969 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1801To1969 (k : ℕ) (hl : 1801 ≤ k) (hr : k < 1969) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1873
  · exact statementRange1801To1873 k hl h
  · exact statementRange1873To1969 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1969To1993 (k : ℕ) (hl : 1969 ≤ k) (hr : k < 1993) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3931, 2, by norm_num, by norm_num⟩
  · exact ⟨3923, 3, by norm_num, by norm_num⟩
  · exact ⟨3943, 0, by norm_num, by norm_num⟩
  · exact ⟨3943, 1, by norm_num, by norm_num⟩
  · exact ⟨3947, 0, by norm_num, by norm_num⟩
  · exact ⟨3947, 1, by norm_num, by norm_num⟩
  · exact ⟨3943, 2, by norm_num, by norm_num⟩
  · exact ⟨3881, 6, by norm_num, by norm_num⟩
  · exact ⟨3947, 2, by norm_num, by norm_num⟩
  · exact ⟨3907, 5, by norm_num, by norm_num⟩
  · exact ⟨3797, 9, by norm_num, by norm_num⟩
  · exact ⟨3943, 3, by norm_num, by norm_num⟩
  · exact ⟨3931, 4, by norm_num, by norm_num⟩
  · exact ⟨3947, 3, by norm_num, by norm_num⟩
  · exact ⟨3967, 0, by norm_num, by norm_num⟩
  · exact ⟨3967, 1, by norm_num, by norm_num⟩
  · exact ⟨3323, 18, by norm_num, by norm_num⟩
  · exact ⟨3923, 5, by norm_num, by norm_num⟩
  · exact ⟨3967, 2, by norm_num, by norm_num⟩
  · exact ⟨3527, 15, by norm_num, by norm_num⟩
  · exact ⟨3947, 4, by norm_num, by norm_num⟩
  · exact ⟨3931, 5, by norm_num, by norm_num⟩
  · exact ⟨3911, 6, by norm_num, by norm_num⟩
  · exact ⟨3967, 3, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1993To2017 (k : ℕ) (hl : 1993 ≤ k) (hr : k < 2017) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3889, 7, by norm_num, by norm_num⟩
  · exact ⟨3989, 0, by norm_num, by norm_num⟩
  · exact ⟨3989, 1, by norm_num, by norm_num⟩
  · exact ⟨3943, 5, by norm_num, by norm_num⟩
  · exact ⟨3923, 6, by norm_num, by norm_num⟩
  · exact ⟨3989, 2, by norm_num, by norm_num⟩
  · exact ⟨3967, 4, by norm_num, by norm_num⟩
  · exact ⟨4001, 0, by norm_num, by norm_num⟩
  · exact ⟨4003, 0, by norm_num, by norm_num⟩
  · exact ⟨4003, 1, by norm_num, by norm_num⟩
  · exact ⟨4007, 0, by norm_num, by norm_num⟩
  · exact ⟨4007, 1, by norm_num, by norm_num⟩
  · exact ⟨4003, 2, by norm_num, by norm_num⟩
  · exact ⟨4013, 0, by norm_num, by norm_num⟩
  · exact ⟨4013, 1, by norm_num, by norm_num⟩
  · exact ⟨3967, 5, by norm_num, by norm_num⟩
  · exact ⟨4019, 0, by norm_num, by norm_num⟩
  · exact ⟨4021, 0, by norm_num, by norm_num⟩
  · exact ⟨4021, 1, by norm_num, by norm_num⟩
  · exact ⟨4007, 3, by norm_num, by norm_num⟩
  · exact ⟨4027, 0, by norm_num, by norm_num⟩
  · exact ⟨4027, 1, by norm_num, by norm_num⟩
  · exact ⟨4013, 3, by norm_num, by norm_num⟩
  · exact ⟨4001, 4, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange1969To2017 (k : ℕ) (hl : 1969 ≤ k) (hr : k < 2017) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1993
  · exact statementRange1969To1993 k hl h
  · exact statementRange1993To2017 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2017To2041 (k : ℕ) (hl : 2017 ≤ k) (hr : k < 2041) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4027, 2, by norm_num, by norm_num⟩
  · exact ⟨4019, 3, by norm_num, by norm_num⟩
  · exact ⟨4021, 3, by norm_num, by norm_num⟩
  · exact ⟨3943, 7, by norm_num, by norm_num⟩
  · exact ⟨3881, 9, by norm_num, by norm_num⟩
  · exact ⟨4027, 3, by norm_num, by norm_num⟩
  · exact ⟨3919, 8, by norm_num, by norm_num⟩
  · exact ⟨4049, 0, by norm_num, by norm_num⟩
  · exact ⟨4051, 0, by norm_num, by norm_num⟩
  · exact ⟨4051, 1, by norm_num, by norm_num⟩
  · exact ⟨3767, 12, by norm_num, by norm_num⟩
  · exact ⟨4057, 0, by norm_num, by norm_num⟩
  · exact ⟨4057, 1, by norm_num, by norm_num⟩
  · exact ⟨3989, 6, by norm_num, by norm_num⟩
  · exact ⟨4013, 5, by norm_num, by norm_num⟩
  · exact ⟨4057, 2, by norm_num, by norm_num⟩
  · exact ⟨4049, 3, by norm_num, by norm_num⟩
  · exact ⟨4051, 3, by norm_num, by norm_num⟩
  · exact ⟨4021, 5, by norm_num, by norm_num⟩
  · exact ⟨4073, 0, by norm_num, by norm_num⟩
  · exact ⟨4073, 1, by norm_num, by norm_num⟩
  · exact ⟨4027, 5, by norm_num, by norm_num⟩
  · exact ⟨4079, 0, by norm_num, by norm_num⟩
  · exact ⟨4079, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2041To2065 (k : ℕ) (hl : 2041 ≤ k) (hr : k < 2065) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4051, 4, by norm_num, by norm_num⟩
  · exact ⟨4013, 6, by norm_num, by norm_num⟩
  · exact ⟨4079, 2, by norm_num, by norm_num⟩
  · exact ⟨4057, 4, by norm_num, by norm_num⟩
  · exact ⟨4091, 0, by norm_num, by norm_num⟩
  · exact ⟨4093, 0, by norm_num, by norm_num⟩
  · exact ⟨4093, 1, by norm_num, by norm_num⟩
  · exact ⟨4079, 3, by norm_num, by norm_num⟩
  · exact ⟨4099, 0, by norm_num, by norm_num⟩
  · exact ⟨4099, 1, by norm_num, by norm_num⟩
  · exact ⟨3221, 21, by norm_num, by norm_num⟩
  · exact ⟨4073, 4, by norm_num, by norm_num⟩
  · exact ⟨4099, 2, by norm_num, by norm_num⟩
  · exact ⟨4091, 3, by norm_num, by norm_num⟩
  · exact ⟨4111, 0, by norm_num, by norm_num⟩
  · exact ⟨4111, 1, by norm_num, by norm_num⟩
  · exact ⟨3467, 18, by norm_num, by norm_num⟩
  · exact ⟨4099, 3, by norm_num, by norm_num⟩
  · exact ⟨4111, 2, by norm_num, by norm_num⟩
  · exact ⟨4049, 6, by norm_num, by norm_num⟩
  · exact ⟨4091, 4, by norm_num, by norm_num⟩
  · exact ⟨4093, 4, by norm_num, by norm_num⟩
  · exact ⟨4127, 0, by norm_num, by norm_num⟩
  · exact ⟨4129, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2017To2065 (k : ℕ) (hl : 2017 ≤ k) (hr : k < 2065) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2041
  · exact statementRange2017To2041 k hl h
  · exact statementRange2041To2065 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1969To2065 (k : ℕ) (hl : 1969 ≤ k) (hr : k < 2065) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2017
  · exact statementRange1969To2017 k hl h
  · exact statementRange2017To2065 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2065To2089 (k : ℕ) (hl : 2065 ≤ k) (hr : k < 2089) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4129, 1, by norm_num, by norm_num⟩
  · exact ⟨4133, 0, by norm_num, by norm_num⟩
  · exact ⟨4133, 1, by norm_num, by norm_num⟩
  · exact ⟨4129, 2, by norm_num, by norm_num⟩
  · exact ⟨4139, 0, by norm_num, by norm_num⟩
  · exact ⟨4139, 1, by norm_num, by norm_num⟩
  · exact ⟨4111, 4, by norm_num, by norm_num⟩
  · exact ⟨4127, 3, by norm_num, by norm_num⟩
  · exact ⟨4139, 2, by norm_num, by norm_num⟩
  · exact ⟨4099, 5, by norm_num, by norm_num⟩
  · exact ⟨4133, 3, by norm_num, by norm_num⟩
  · exact ⟨4153, 0, by norm_num, by norm_num⟩
  · exact ⟨4153, 1, by norm_num, by norm_num⟩
  · exact ⟨4157, 0, by norm_num, by norm_num⟩
  · exact ⟨4159, 0, by norm_num, by norm_num⟩
  · exact ⟨4159, 1, by norm_num, by norm_num⟩
  · exact ⟨4091, 6, by norm_num, by norm_num⟩
  · exact ⟨4157, 2, by norm_num, by norm_num⟩
  · exact ⟨4159, 2, by norm_num, by norm_num⟩
  · exact ⟨4007, 9, by norm_num, by norm_num⟩
  · exact ⟨4153, 3, by norm_num, by norm_num⟩
  · exact ⟨3931, 11, by norm_num, by norm_num⟩
  · exact ⟨4157, 3, by norm_num, by norm_num⟩
  · exact ⟨4177, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2089To2113 (k : ℕ) (hl : 2089 ≤ k) (hr : k < 2113) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4177, 1, by norm_num, by norm_num⟩
  · exact ⟨4019, 9, by norm_num, by norm_num⟩
  · exact ⟨4133, 5, by norm_num, by norm_num⟩
  · exact ⟨4177, 2, by norm_num, by norm_num⟩
  · exact ⟨3539, 18, by norm_num, by norm_num⟩
  · exact ⟨4157, 4, by norm_num, by norm_num⟩
  · exact ⟨4159, 4, by norm_num, by norm_num⟩
  · exact ⟨3041, 24, by norm_num, by norm_num⟩
  · exact ⟨4177, 3, by norm_num, by norm_num⟩
  · exact ⟨4099, 7, by norm_num, by norm_num⟩
  · exact ⟨4127, 6, by norm_num, by norm_num⟩
  · exact ⟨4201, 0, by norm_num, by norm_num⟩
  · exact ⟨4201, 1, by norm_num, by norm_num⟩
  · exact ⟨4133, 6, by norm_num, by norm_num⟩
  · exact ⟨4157, 5, by norm_num, by norm_num⟩
  · exact ⟨4201, 2, by norm_num, by norm_num⟩
  · exact ⟨4211, 0, by norm_num, by norm_num⟩
  · exact ⟨4211, 1, by norm_num, by norm_num⟩
  · exact ⟨3877, 13, by norm_num, by norm_num⟩
  · exact ⟨4217, 0, by norm_num, by norm_num⟩
  · exact ⟨4219, 0, by norm_num, by norm_num⟩
  · exact ⟨4219, 1, by norm_num, by norm_num⟩
  · exact ⟨2423, 30, by norm_num, by norm_num⟩
  · exact ⟨4217, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2065To2113 (k : ℕ) (hl : 2065 ≤ k) (hr : k < 2113) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2089
  · exact statementRange2065To2089 k hl h
  · exact statementRange2089To2113 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2113To2137 (k : ℕ) (hl : 2113 ≤ k) (hr : k < 2137) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4219, 2, by norm_num, by norm_num⟩
  · exact ⟨4229, 0, by norm_num, by norm_num⟩
  · exact ⟨4231, 0, by norm_num, by norm_num⟩
  · exact ⟨4231, 1, by norm_num, by norm_num⟩
  · exact ⟨4217, 3, by norm_num, by norm_num⟩
  · exact ⟨4229, 2, by norm_num, by norm_num⟩
  · exact ⟨4231, 2, by norm_num, by norm_num⟩
  · exact ⟨4241, 0, by norm_num, by norm_num⟩
  · exact ⟨4243, 0, by norm_num, by norm_num⟩
  · exact ⟨4243, 1, by norm_num, by norm_num⟩
  · exact ⟨4229, 3, by norm_num, by norm_num⟩
  · exact ⟨4241, 2, by norm_num, by norm_num⟩
  · exact ⟨4243, 2, by norm_num, by norm_num⟩
  · exact ⟨4253, 0, by norm_num, by norm_num⟩
  · exact ⟨4253, 1, by norm_num, by norm_num⟩
  · exact ⟨4159, 7, by norm_num, by norm_num⟩
  · exact ⟨4259, 0, by norm_num, by norm_num⟩
  · exact ⟨4261, 0, by norm_num, by norm_num⟩
  · exact ⟨4261, 1, by norm_num, by norm_num⟩
  · exact ⟨3617, 18, by norm_num, by norm_num⟩
  · exact ⟨4259, 2, by norm_num, by norm_num⟩
  · exact ⟨4261, 2, by norm_num, by norm_num⟩
  · exact ⟨4271, 0, by norm_num, by norm_num⟩
  · exact ⟨4273, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2137To2161 (k : ℕ) (hl : 2137 ≤ k) (hr : k < 2161) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4273, 1, by norm_num, by norm_num⟩
  · exact ⟨4259, 3, by norm_num, by norm_num⟩
  · exact ⟨4271, 2, by norm_num, by norm_num⟩
  · exact ⟨4273, 2, by norm_num, by norm_num⟩
  · exact ⟨4283, 0, by norm_num, by norm_num⟩
  · exact ⟨4283, 1, by norm_num, by norm_num⟩
  · exact ⟨4159, 8, by norm_num, by norm_num⟩
  · exact ⟨4289, 0, by norm_num, by norm_num⟩
  · exact ⟨4289, 1, by norm_num, by norm_num⟩
  · exact ⟨4261, 4, by norm_num, by norm_num⟩
  · exact ⟨4133, 9, by norm_num, by norm_num⟩
  · exact ⟨4297, 0, by norm_num, by norm_num⟩
  · exact ⟨4297, 1, by norm_num, by norm_num⟩
  · exact ⟨4283, 3, by norm_num, by norm_num⟩
  · exact ⟨4271, 4, by norm_num, by norm_num⟩
  · exact ⟨4297, 2, by norm_num, by norm_num⟩
  · exact ⟨4289, 3, by norm_num, by norm_num⟩
  · exact ⟨4259, 5, by norm_num, by norm_num⟩
  · exact ⟨4261, 5, by norm_num, by norm_num⟩
  · exact ⟨4241, 6, by norm_num, by norm_num⟩
  · exact ⟨4297, 3, by norm_num, by norm_num⟩
  · exact ⟨4219, 7, by norm_num, by norm_num⟩
  · exact ⟨4157, 9, by norm_num, by norm_num⟩
  · exact ⟨4289, 4, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2113To2161 (k : ℕ) (hl : 2113 ≤ k) (hr : k < 2161) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2137
  · exact statementRange2113To2137 k hl h
  · exact statementRange2137To2161 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2065To2161 (k : ℕ) (hl : 2065 ≤ k) (hr : k < 2161) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2113
  · exact statementRange2065To2113 k hl h
  · exact statementRange2113To2161 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1969To2161 (k : ℕ) (hl : 1969 ≤ k) (hr : k < 2161) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2065
  · exact statementRange1969To2065 k hl h
  · exact statementRange2065To2161 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1801To2161 (k : ℕ) (hl : 1801 ≤ k) (hr : k < 2161) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1969
  · exact statementRange1801To1969 k hl h
  · exact statementRange1969To2161 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1441To2161 (k : ℕ) (hl : 1441 ≤ k) (hr : k < 2161) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1801
  · exact statementRange1441To1801 k hl h
  · exact statementRange1801To2161 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2161To2185 (k : ℕ) (hl : 2161 ≤ k) (hr : k < 2185) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4273, 5, by norm_num, by norm_num⟩
  · exact ⟨4253, 6, by norm_num, by norm_num⟩
  · exact ⟨4327, 0, by norm_num, by norm_num⟩
  · exact ⟨4327, 1, by norm_num, by norm_num⟩
  · exact ⟨4259, 6, by norm_num, by norm_num⟩
  · exact ⟨4283, 5, by norm_num, by norm_num⟩
  · exact ⟨4327, 2, by norm_num, by norm_num⟩
  · exact ⟨4337, 0, by norm_num, by norm_num⟩
  · exact ⟨4339, 0, by norm_num, by norm_num⟩
  · exact ⟨4339, 1, by norm_num, by norm_num⟩
  · exact ⟨4271, 6, by norm_num, by norm_num⟩
  · exact ⟨4337, 2, by norm_num, by norm_num⟩
  · exact ⟨4339, 2, by norm_num, by norm_num⟩
  · exact ⟨4349, 0, by norm_num, by norm_num⟩
  · exact ⟨4349, 1, by norm_num, by norm_num⟩
  · exact ⟨4153, 10, by norm_num, by norm_num⟩
  · exact ⟨4337, 3, by norm_num, by norm_num⟩
  · exact ⟨4357, 0, by norm_num, by norm_num⟩
  · exact ⟨4357, 1, by norm_num, by norm_num⟩
  · exact ⟨4289, 6, by norm_num, by norm_num⟩
  · exact ⟨4363, 0, by norm_num, by norm_num⟩
  · exact ⟨4363, 1, by norm_num, by norm_num⟩
  · exact ⟨4349, 3, by norm_num, by norm_num⟩
  · exact ⟨4337, 4, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2185To2209 (k : ℕ) (hl : 2185 ≤ k) (hr : k < 2209) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4363, 2, by norm_num, by norm_num⟩
  · exact ⟨4373, 0, by norm_num, by norm_num⟩
  · exact ⟨4373, 1, by norm_num, by norm_num⟩
  · exact ⟨4327, 5, by norm_num, by norm_num⟩
  · exact ⟨4217, 9, by norm_num, by norm_num⟩
  · exact ⟨4373, 2, by norm_num, by norm_num⟩
  · exact ⟨3583, 20, by norm_num, by norm_num⟩
  · exact ⟨2927, 27, by norm_num, by norm_num⟩
  · exact ⟨4337, 5, by norm_num, by norm_num⟩
  · exact ⟨4357, 4, by norm_num, by norm_num⟩
  · exact ⟨4391, 0, by norm_num, by norm_num⟩
  · exact ⟨4391, 1, by norm_num, by norm_num⟩
  · exact ⟨4363, 4, by norm_num, by norm_num⟩
  · exact ⟨4397, 0, by norm_num, by norm_num⟩
  · exact ⟨4397, 1, by norm_num, by norm_num⟩
  · exact ⟨4273, 8, by norm_num, by norm_num⟩
  · exact ⟨4241, 9, by norm_num, by norm_num⟩
  · exact ⟨4397, 2, by norm_num, by norm_num⟩
  · exact ⟨4357, 5, by norm_num, by norm_num⟩
  · exact ⟨4409, 0, by norm_num, by norm_num⟩
  · exact ⟨4409, 1, by norm_num, by norm_num⟩
  · exact ⟨4363, 5, by norm_num, by norm_num⟩
  · exact ⟨4397, 3, by norm_num, by norm_num⟩
  · exact ⟨4409, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2209To2233 (k : ℕ) (hl : 2209 ≤ k) (hr : k < 2233) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4219, 10, by norm_num, by norm_num⟩
  · exact ⟨4421, 0, by norm_num, by norm_num⟩
  · exact ⟨4423, 0, by norm_num, by norm_num⟩
  · exact ⟨4423, 1, by norm_num, by norm_num⟩
  · exact ⟨4409, 3, by norm_num, by norm_num⟩
  · exact ⟨4421, 2, by norm_num, by norm_num⟩
  · exact ⟨4423, 2, by norm_num, by norm_num⟩
  · exact ⟨4271, 9, by norm_num, by norm_num⟩
  · exact ⟨4363, 6, by norm_num, by norm_num⟩
  · exact ⟨4339, 7, by norm_num, by norm_num⟩
  · exact ⟨4421, 3, by norm_num, by norm_num⟩
  · exact ⟨4441, 0, by norm_num, by norm_num⟩
  · exact ⟨4441, 1, by norm_num, by norm_num⟩
  · exact ⟨4373, 6, by norm_num, by norm_num⟩
  · exact ⟨4447, 0, by norm_num, by norm_num⟩
  · exact ⟨4447, 1, by norm_num, by norm_num⟩
  · exact ⟨4451, 0, by norm_num, by norm_num⟩
  · exact ⟨4451, 1, by norm_num, by norm_num⟩
  · exact ⟨4447, 2, by norm_num, by norm_num⟩
  · exact ⟨4457, 0, by norm_num, by norm_num⟩
  · exact ⟨4457, 1, by norm_num, by norm_num⟩
  · exact ⟨4363, 7, by norm_num, by norm_num⟩
  · exact ⟨4463, 0, by norm_num, by norm_num⟩
  · exact ⟨4463, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2185To2233 (k : ℕ) (hl : 2185 ≤ k) (hr : k < 2233) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2209
  · exact statementRange2185To2209 k hl h
  · exact statementRange2209To2233 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2161To2233 (k : ℕ) (hl : 2161 ≤ k) (hr : k < 2233) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2185
  · exact statementRange2161To2185 k hl h
  · exact statementRange2185To2233 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2233To2257 (k : ℕ) (hl : 2233 ≤ k) (hr : k < 2257) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4339, 8, by norm_num, by norm_num⟩
  · exact ⟨4451, 3, by norm_num, by norm_num⟩
  · exact ⟨4463, 2, by norm_num, by norm_num⟩
  · exact ⟨4441, 4, by norm_num, by norm_num⟩
  · exact ⟨4457, 3, by norm_num, by norm_num⟩
  · exact ⟨4349, 8, by norm_num, by norm_num⟩
  · exact ⟨4447, 4, by norm_num, by norm_num⟩
  · exact ⟨4481, 0, by norm_num, by norm_num⟩
  · exact ⟨4483, 0, by norm_num, by norm_num⟩
  · exact ⟨4483, 1, by norm_num, by norm_num⟩
  · exact ⟨2687, 30, by norm_num, by norm_num⟩
  · exact ⟨4481, 2, by norm_num, by norm_num⟩
  · exact ⟨4483, 2, by norm_num, by norm_num⟩
  · exact ⟨4493, 0, by norm_num, by norm_num⟩
  · exact ⟨4493, 1, by norm_num, by norm_num⟩
  · exact ⟨4447, 5, by norm_num, by norm_num⟩
  · exact ⟨4481, 3, by norm_num, by norm_num⟩
  · exact ⟨4493, 2, by norm_num, by norm_num⟩
  · exact ⟨4261, 11, by norm_num, by norm_num⟩
  · exact ⟨4217, 12, by norm_num, by norm_num⟩
  · exact ⟨4507, 0, by norm_num, by norm_num⟩
  · exact ⟨4507, 1, by norm_num, by norm_num⟩
  · exact ⟨4493, 3, by norm_num, by norm_num⟩
  · exact ⟨4513, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2257To2281 (k : ℕ) (hl : 2257 ≤ k) (hr : k < 2281) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4513, 1, by norm_num, by norm_num⟩
  · exact ⟨4517, 0, by norm_num, by norm_num⟩
  · exact ⟨4519, 0, by norm_num, by norm_num⟩
  · exact ⟨4519, 1, by norm_num, by norm_num⟩
  · exact ⟨4523, 0, by norm_num, by norm_num⟩
  · exact ⟨4523, 1, by norm_num, by norm_num⟩
  · exact ⟨4519, 2, by norm_num, by norm_num⟩
  · exact ⟨4457, 6, by norm_num, by norm_num⟩
  · exact ⟨4523, 2, by norm_num, by norm_num⟩
  · exact ⟨4483, 5, by norm_num, by norm_num⟩
  · exact ⟨4517, 3, by norm_num, by norm_num⟩
  · exact ⟨4519, 3, by norm_num, by norm_num⟩
  · exact ⟨4507, 4, by norm_num, by norm_num⟩
  · exact ⟨4523, 3, by norm_num, by norm_num⟩
  · exact ⟨4493, 5, by norm_num, by norm_num⟩
  · exact ⟨4513, 4, by norm_num, by norm_num⟩
  · exact ⟨4547, 0, by norm_num, by norm_num⟩
  · exact ⟨4549, 0, by norm_num, by norm_num⟩
  · exact ⟨4549, 1, by norm_num, by norm_num⟩
  · exact ⟨4481, 6, by norm_num, by norm_num⟩
  · exact ⟨4547, 2, by norm_num, by norm_num⟩
  · exact ⟨4549, 2, by norm_num, by norm_num⟩
  · exact ⟨4397, 9, by norm_num, by norm_num⟩
  · exact ⟨4561, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2233To2281 (k : ℕ) (hl : 2233 ≤ k) (hr : k < 2281) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2257
  · exact statementRange2233To2257 k hl h
  · exact statementRange2257To2281 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2281To2305 (k : ℕ) (hl : 2281 ≤ k) (hr : k < 2305) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4561, 1, by norm_num, by norm_num⟩
  · exact ⟨4547, 3, by norm_num, by norm_num⟩
  · exact ⟨4567, 0, by norm_num, by norm_num⟩
  · exact ⟨4567, 1, by norm_num, by norm_num⟩
  · exact ⟨4409, 9, by norm_num, by norm_num⟩
  · exact ⟨4523, 5, by norm_num, by norm_num⟩
  · exact ⟨4567, 2, by norm_num, by norm_num⟩
  · exact ⟨4289, 12, by norm_num, by norm_num⟩
  · exact ⟨4561, 3, by norm_num, by norm_num⟩
  · exact ⟨4549, 4, by norm_num, by norm_num⟩
  · exact ⟨4583, 0, by norm_num, by norm_num⟩
  · exact ⟨4583, 1, by norm_num, by norm_num⟩
  · exact ⟨3529, 23, by norm_num, by norm_num⟩
  · exact ⟨4517, 6, by norm_num, by norm_num⟩
  · exact ⟨4591, 0, by norm_num, by norm_num⟩
  · exact ⟨4591, 1, by norm_num, by norm_num⟩
  · exact ⟨4523, 6, by norm_num, by norm_num⟩
  · exact ⟨4597, 0, by norm_num, by norm_num⟩
  · exact ⟨4597, 1, by norm_num, by norm_num⟩
  · exact ⟨4583, 3, by norm_num, by norm_num⟩
  · exact ⟨4603, 0, by norm_num, by norm_num⟩
  · exact ⟨4603, 1, by norm_num, by norm_num⟩
  · exact ⟨4157, 15, by norm_num, by norm_num⟩
  · exact ⟨4591, 3, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2305To2329 (k : ℕ) (hl : 2305 ≤ k) (hr : k < 2329) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4603, 2, by norm_num, by norm_num⟩
  · exact ⟨4451, 9, by norm_num, by norm_num⟩
  · exact ⟨4597, 3, by norm_num, by norm_num⟩
  · exact ⟨4567, 5, by norm_num, by norm_num⟩
  · exact ⟨4547, 6, by norm_num, by norm_num⟩
  · exact ⟨4621, 0, by norm_num, by norm_num⟩
  · exact ⟨4621, 1, by norm_num, by norm_num⟩
  · exact ⟨4463, 9, by norm_num, by norm_num⟩
  · exact ⟨4339, 12, by norm_num, by norm_num⟩
  · exact ⟨4621, 2, by norm_num, by norm_num⟩
  · exact ⟨2039, 36, by norm_num, by norm_num⟩
  · exact ⟨4583, 5, by norm_num, by norm_num⟩
  · exact ⟨4603, 4, by norm_num, by norm_num⟩
  · exact ⟨4637, 0, by norm_num, by norm_num⟩
  · exact ⟨4639, 0, by norm_num, by norm_num⟩
  · exact ⟨4639, 1, by norm_num, by norm_num⟩
  · exact ⟨4643, 0, by norm_num, by norm_num⟩
  · exact ⟨4643, 1, by norm_num, by norm_num⟩
  · exact ⟨4639, 2, by norm_num, by norm_num⟩
  · exact ⟨4649, 0, by norm_num, by norm_num⟩
  · exact ⟨4651, 0, by norm_num, by norm_num⟩
  · exact ⟨4651, 1, by norm_num, by norm_num⟩
  · exact ⟨4637, 3, by norm_num, by norm_num⟩
  · exact ⟨4657, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2281To2329 (k : ℕ) (hl : 2281 ≤ k) (hr : k < 2329) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2305
  · exact statementRange2281To2305 k hl h
  · exact statementRange2305To2329 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2233To2329 (k : ℕ) (hl : 2233 ≤ k) (hr : k < 2329) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2281
  · exact statementRange2233To2281 k hl h
  · exact statementRange2281To2329 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2161To2329 (k : ℕ) (hl : 2161 ≤ k) (hr : k < 2329) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2233
  · exact statementRange2161To2233 k hl h
  · exact statementRange2233To2329 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2329To2353 (k : ℕ) (hl : 2329 ≤ k) (hr : k < 2353) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4657, 1, by norm_num, by norm_num⟩
  · exact ⟨4643, 3, by norm_num, by norm_num⟩
  · exact ⟨4663, 0, by norm_num, by norm_num⟩
  · exact ⟨4663, 1, by norm_num, by norm_num⟩
  · exact ⟨4649, 3, by norm_num, by norm_num⟩
  · exact ⟨4651, 3, by norm_num, by norm_num⟩
  · exact ⟨4663, 2, by norm_num, by norm_num⟩
  · exact ⟨4673, 0, by norm_num, by norm_num⟩
  · exact ⟨4673, 1, by norm_num, by norm_num⟩
  · exact ⟨4549, 8, by norm_num, by norm_num⟩
  · exact ⟨4679, 0, by norm_num, by norm_num⟩
  · exact ⟨4679, 1, by norm_num, by norm_num⟩
  · exact ⟨4651, 4, by norm_num, by norm_num⟩
  · exact ⟨4523, 9, by norm_num, by norm_num⟩
  · exact ⟨4679, 2, by norm_num, by norm_num⟩
  · exact ⟨4657, 4, by norm_num, by norm_num⟩
  · exact ⟨4691, 0, by norm_num, by norm_num⟩
  · exact ⟨4691, 1, by norm_num, by norm_num⟩
  · exact ⟨4663, 4, by norm_num, by norm_num⟩
  · exact ⟨4679, 3, by norm_num, by norm_num⟩
  · exact ⟨4691, 2, by norm_num, by norm_num⟩
  · exact ⟨4651, 5, by norm_num, by norm_num⟩
  · exact ⟨4703, 0, by norm_num, by norm_num⟩
  · exact ⟨4703, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2353To2377 (k : ℕ) (hl : 2353 ≤ k) (hr : k < 2377) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4657, 5, by norm_num, by norm_num⟩
  · exact ⟨4691, 3, by norm_num, by norm_num⟩
  · exact ⟨4703, 2, by norm_num, by norm_num⟩
  · exact ⟨4663, 5, by norm_num, by norm_num⟩
  · exact ⟨4643, 6, by norm_num, by norm_num⟩
  · exact ⟨4517, 10, by norm_num, by norm_num⟩
  · exact ⟨4621, 7, by norm_num, by norm_num⟩
  · exact ⟨4721, 0, by norm_num, by norm_num⟩
  · exact ⟨4723, 0, by norm_num, by norm_num⟩
  · exact ⟨4723, 1, by norm_num, by norm_num⟩
  · exact ⟨4079, 18, by norm_num, by norm_num⟩
  · exact ⟨4729, 0, by norm_num, by norm_num⟩
  · exact ⟨4729, 1, by norm_num, by norm_num⟩
  · exact ⟨4733, 0, by norm_num, by norm_num⟩
  · exact ⟨4733, 1, by norm_num, by norm_num⟩
  · exact ⟨4729, 2, by norm_num, by norm_num⟩
  · exact ⟨4721, 3, by norm_num, by norm_num⟩
  · exact ⟨4733, 2, by norm_num, by norm_num⟩
  · exact ⟨4231, 16, by norm_num, by norm_num⟩
  · exact ⟨4673, 6, by norm_num, by norm_num⟩
  · exact ⟨4729, 3, by norm_num, by norm_num⟩
  · exact ⟨4651, 7, by norm_num, by norm_num⟩
  · exact ⟨4751, 0, by norm_num, by norm_num⟩
  · exact ⟨4751, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2329To2377 (k : ℕ) (hl : 2329 ≤ k) (hr : k < 2377) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2353
  · exact statementRange2329To2353 k hl h
  · exact statementRange2353To2377 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2377To2401 (k : ℕ) (hl : 2377 ≤ k) (hr : k < 2401) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4723, 4, by norm_num, by norm_num⟩
  · exact ⟨3299, 27, by norm_num, by norm_num⟩
  · exact ⟨4759, 0, by norm_num, by norm_num⟩
  · exact ⟨4759, 1, by norm_num, by norm_num⟩
  · exact ⟨4691, 6, by norm_num, by norm_num⟩
  · exact ⟨4733, 4, by norm_num, by norm_num⟩
  · exact ⟨4759, 2, by norm_num, by norm_num⟩
  · exact ⟨4751, 3, by norm_num, by norm_num⟩
  · exact ⟨4721, 5, by norm_num, by norm_num⟩
  · exact ⟨4723, 5, by norm_num, by norm_num⟩
  · exact ⟨4703, 6, by norm_num, by norm_num⟩
  · exact ⟨4759, 3, by norm_num, by norm_num⟩
  · exact ⟨4729, 5, by norm_num, by norm_num⟩
  · exact ⟨4493, 12, by norm_num, by norm_num⟩
  · exact ⟨4783, 0, by norm_num, by norm_num⟩
  · exact ⟨4783, 1, by norm_num, by norm_num⟩
  · exact ⟨4787, 0, by norm_num, by norm_num⟩
  · exact ⟨4789, 0, by norm_num, by norm_num⟩
  · exact ⟨4789, 1, by norm_num, by norm_num⟩
  · exact ⟨4793, 0, by norm_num, by norm_num⟩
  · exact ⟨4793, 1, by norm_num, by norm_num⟩
  · exact ⟨4789, 2, by norm_num, by norm_num⟩
  · exact ⟨4799, 0, by norm_num, by norm_num⟩
  · exact ⟨4801, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2401To2425 (k : ℕ) (hl : 2401 ≤ k) (hr : k < 2425) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4801, 1, by norm_num, by norm_num⟩
  · exact ⟨4787, 3, by norm_num, by norm_num⟩
  · exact ⟨4799, 2, by norm_num, by norm_num⟩
  · exact ⟨4801, 2, by norm_num, by norm_num⟩
  · exact ⟨4793, 3, by norm_num, by norm_num⟩
  · exact ⟨4813, 0, by norm_num, by norm_num⟩
  · exact ⟨4813, 1, by norm_num, by norm_num⟩
  · exact ⟨4817, 0, by norm_num, by norm_num⟩
  · exact ⟨4817, 1, by norm_num, by norm_num⟩
  · exact ⟨4813, 2, by norm_num, by norm_num⟩
  · exact ⟨4751, 6, by norm_num, by norm_num⟩
  · exact ⟨4817, 2, by norm_num, by norm_num⟩
  · exact ⟨4729, 7, by norm_num, by norm_num⟩
  · exact ⟨3947, 21, by norm_num, by norm_num⟩
  · exact ⟨4831, 0, by norm_num, by norm_num⟩
  · exact ⟨4831, 1, by norm_num, by norm_num⟩
  · exact ⟨4817, 3, by norm_num, by norm_num⟩
  · exact ⟨4787, 5, by norm_num, by norm_num⟩
  · exact ⟨4831, 2, by norm_num, by norm_num⟩
  · exact ⟨4679, 9, by norm_num, by norm_num⟩
  · exact ⟨4793, 5, by norm_num, by norm_num⟩
  · exact ⟨4813, 4, by norm_num, by norm_num⟩
  · exact ⟨4397, 15, by norm_num, by norm_num⟩
  · exact ⟨4831, 3, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2377To2425 (k : ℕ) (hl : 2377 ≤ k) (hr : k < 2425) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2401
  · exact statementRange2377To2401 k hl h
  · exact statementRange2401To2425 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2329To2425 (k : ℕ) (hl : 2329 ≤ k) (hr : k < 2425) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2377
  · exact statementRange2329To2377 k hl h
  · exact statementRange2377To2425 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2425To2449 (k : ℕ) (hl : 2425 ≤ k) (hr : k < 2449) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4801, 5, by norm_num, by norm_num⟩
  · exact ⟨4691, 9, by norm_num, by norm_num⟩
  · exact ⟨4783, 6, by norm_num, by norm_num⟩
  · exact ⟨4759, 7, by norm_num, by norm_num⟩
  · exact ⟨4787, 6, by norm_num, by norm_num⟩
  · exact ⟨4861, 0, by norm_num, by norm_num⟩
  · exact ⟨4861, 1, by norm_num, by norm_num⟩
  · exact ⟨4793, 6, by norm_num, by norm_num⟩
  · exact ⟨4817, 5, by norm_num, by norm_num⟩
  · exact ⟨4861, 2, by norm_num, by norm_num⟩
  · exact ⟨4871, 0, by norm_num, by norm_num⟩
  · exact ⟨4871, 1, by norm_num, by norm_num⟩
  · exact ⟨4483, 14, by norm_num, by norm_num⟩
  · exact ⟨4877, 0, by norm_num, by norm_num⟩
  · exact ⟨4877, 1, by norm_num, by norm_num⟩
  · exact ⟨4831, 5, by norm_num, by norm_num⟩
  · exact ⟨4721, 9, by norm_num, by norm_num⟩
  · exact ⟨4877, 2, by norm_num, by norm_num⟩
  · exact ⟨4789, 7, by norm_num, by norm_num⟩
  · exact ⟨4889, 0, by norm_num, by norm_num⟩
  · exact ⟨4889, 1, by norm_num, by norm_num⟩
  · exact ⟨4861, 4, by norm_num, by norm_num⟩
  · exact ⟨4877, 3, by norm_num, by norm_num⟩
  · exact ⟨4889, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2449To2473 (k : ℕ) (hl : 2449 ≤ k) (hr : k < 2473) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4801, 7, by norm_num, by norm_num⟩
  · exact ⟨4451, 15, by norm_num, by norm_num⟩
  · exact ⟨4903, 0, by norm_num, by norm_num⟩
  · exact ⟨4903, 1, by norm_num, by norm_num⟩
  · exact ⟨4889, 3, by norm_num, by norm_num⟩
  · exact ⟨4909, 0, by norm_num, by norm_num⟩
  · exact ⟨4909, 1, by norm_num, by norm_num⟩
  · exact ⟨4751, 9, by norm_num, by norm_num⟩
  · exact ⟨4817, 7, by norm_num, by norm_num⟩
  · exact ⟨4909, 2, by norm_num, by norm_num⟩
  · exact ⟨4919, 0, by norm_num, by norm_num⟩
  · exact ⟨4919, 1, by norm_num, by norm_num⟩
  · exact ⟨4723, 10, by norm_num, by norm_num⟩
  · exact ⟨4637, 12, by norm_num, by norm_num⟩
  · exact ⟨4919, 2, by norm_num, by norm_num⟩
  · exact ⟨4831, 7, by norm_num, by norm_num⟩
  · exact ⟨4931, 0, by norm_num, by norm_num⟩
  · exact ⟨4933, 0, by norm_num, by norm_num⟩
  · exact ⟨4933, 1, by norm_num, by norm_num⟩
  · exact ⟨4937, 0, by norm_num, by norm_num⟩
  · exact ⟨4937, 1, by norm_num, by norm_num⟩
  · exact ⟨4933, 2, by norm_num, by norm_num⟩
  · exact ⟨4943, 0, by norm_num, by norm_num⟩
  · exact ⟨4943, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2425To2473 (k : ℕ) (hl : 2425 ≤ k) (hr : k < 2473) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2449
  · exact statementRange2425To2449 k hl h
  · exact statementRange2449To2473 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2473To2497 (k : ℕ) (hl : 2473 ≤ k) (hr : k < 2497) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨3889, 23, by norm_num, by norm_num⟩
  · exact ⟨4931, 3, by norm_num, by norm_num⟩
  · exact ⟨4951, 0, by norm_num, by norm_num⟩
  · exact ⟨4951, 1, by norm_num, by norm_num⟩
  · exact ⟨4937, 3, by norm_num, by norm_num⟩
  · exact ⟨4957, 0, by norm_num, by norm_num⟩
  · exact ⟨4957, 1, by norm_num, by norm_num⟩
  · exact ⟨4943, 3, by norm_num, by norm_num⟩
  · exact ⟨4931, 4, by norm_num, by norm_num⟩
  · exact ⟨4957, 2, by norm_num, by norm_num⟩
  · exact ⟨4967, 0, by norm_num, by norm_num⟩
  · exact ⟨4969, 0, by norm_num, by norm_num⟩
  · exact ⟨4969, 1, by norm_num, by norm_num⟩
  · exact ⟨4973, 0, by norm_num, by norm_num⟩
  · exact ⟨4973, 1, by norm_num, by norm_num⟩
  · exact ⟨4969, 2, by norm_num, by norm_num⟩
  · exact ⟨4817, 9, by norm_num, by norm_num⟩
  · exact ⟨4973, 2, by norm_num, by norm_num⟩
  · exact ⟨4951, 4, by norm_num, by norm_num⟩
  · exact ⟨4967, 3, by norm_num, by norm_num⟩
  · exact ⟨4987, 0, by norm_num, by norm_num⟩
  · exact ⟨4987, 1, by norm_num, by norm_num⟩
  · exact ⟨4973, 3, by norm_num, by norm_num⟩
  · exact ⟨4993, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2497To2521 (k : ℕ) (hl : 2497 ≤ k) (hr : k < 2521) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨4993, 1, by norm_num, by norm_num⟩
  · exact ⟨4547, 15, by norm_num, by norm_num⟩
  · exact ⟨4999, 0, by norm_num, by norm_num⟩
  · exact ⟨4999, 1, by norm_num, by norm_num⟩
  · exact ⟨5003, 0, by norm_num, by norm_num⟩
  · exact ⟨5003, 1, by norm_num, by norm_num⟩
  · exact ⟨4999, 2, by norm_num, by norm_num⟩
  · exact ⟨5009, 0, by norm_num, by norm_num⟩
  · exact ⟨5011, 0, by norm_num, by norm_num⟩
  · exact ⟨5011, 1, by norm_num, by norm_num⟩
  · exact ⟨4943, 6, by norm_num, by norm_num⟩
  · exact ⟨5009, 2, by norm_num, by norm_num⟩
  · exact ⟨5011, 2, by norm_num, by norm_num⟩
  · exact ⟨5021, 0, by norm_num, by norm_num⟩
  · exact ⟨5023, 0, by norm_num, by norm_num⟩
  · exact ⟨5023, 1, by norm_num, by norm_num⟩
  · exact ⟨5009, 3, by norm_num, by norm_num⟩
  · exact ⟨5021, 2, by norm_num, by norm_num⟩
  · exact ⟨5023, 2, by norm_num, by norm_num⟩
  · exact ⟨4871, 9, by norm_num, by norm_num⟩
  · exact ⟨5003, 4, by norm_num, by norm_num⟩
  · exact ⟨4987, 5, by norm_num, by norm_num⟩
  · exact ⟨5039, 0, by norm_num, by norm_num⟩
  · exact ⟨5039, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2473To2521 (k : ℕ) (hl : 2473 ≤ k) (hr : k < 2521) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2497
  · exact statementRange2473To2497 k hl h
  · exact statementRange2497To2521 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2425To2521 (k : ℕ) (hl : 2425 ≤ k) (hr : k < 2521) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2473
  · exact statementRange2425To2473 k hl h
  · exact statementRange2473To2521 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2329To2521 (k : ℕ) (hl : 2329 ≤ k) (hr : k < 2521) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2425
  · exact statementRange2329To2425 k hl h
  · exact statementRange2425To2521 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2161To2521 (k : ℕ) (hl : 2161 ≤ k) (hr : k < 2521) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2329
  · exact statementRange2161To2329 k hl h
  · exact statementRange2329To2521 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2521To2545 (k : ℕ) (hl : 2521 ≤ k) (hr : k < 2545) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨5011, 4, by norm_num, by norm_num⟩
  · exact ⟨4973, 6, by norm_num, by norm_num⟩
  · exact ⟨5039, 2, by norm_num, by norm_num⟩
  · exact ⟨4999, 5, by norm_num, by norm_num⟩
  · exact ⟨5051, 0, by norm_num, by norm_num⟩
  · exact ⟨5051, 1, by norm_num, by norm_num⟩
  · exact ⟨5023, 4, by norm_num, by norm_num⟩
  · exact ⟨5039, 3, by norm_num, by norm_num⟩
  · exact ⟨5059, 0, by norm_num, by norm_num⟩
  · exact ⟨5059, 1, by norm_num, by norm_num⟩
  · exact ⟨3911, 24, by norm_num, by norm_num⟩
  · exact ⟨4993, 6, by norm_num, by norm_num⟩
  · exact ⟨5059, 2, by norm_num, by norm_num⟩
  · exact ⟨5051, 3, by norm_num, by norm_num⟩
  · exact ⟨5039, 4, by norm_num, by norm_num⟩
  · exact ⟨5023, 5, by norm_num, by norm_num⟩
  · exact ⟨5003, 6, by norm_num, by norm_num⟩
  · exact ⟨5077, 0, by norm_num, by norm_num⟩
  · exact ⟨5077, 1, by norm_num, by norm_num⟩
  · exact ⟨5081, 0, by norm_num, by norm_num⟩
  · exact ⟨5081, 1, by norm_num, by norm_num⟩
  · exact ⟨5077, 2, by norm_num, by norm_num⟩
  · exact ⟨5087, 0, by norm_num, by norm_num⟩
  · exact ⟨5087, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2545To2569 (k : ℕ) (hl : 2545 ≤ k) (hr : k < 2569) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨5059, 4, by norm_num, by norm_num⟩
  · exact ⟨5021, 6, by norm_num, by norm_num⟩
  · exact ⟨5087, 2, by norm_num, by norm_num⟩
  · exact ⟨4999, 7, by norm_num, by norm_num⟩
  · exact ⟨5099, 0, by norm_num, by norm_num⟩
  · exact ⟨5101, 0, by norm_num, by norm_num⟩
  · exact ⟨5101, 1, by norm_num, by norm_num⟩
  · exact ⟨5087, 3, by norm_num, by norm_num⟩
  · exact ⟨5107, 0, by norm_num, by norm_num⟩
  · exact ⟨5107, 1, by norm_num, by norm_num⟩
  · exact ⟨5039, 6, by norm_num, by norm_num⟩
  · exact ⟨5113, 0, by norm_num, by norm_num⟩
  · exact ⟨5113, 1, by norm_num, by norm_num⟩
  · exact ⟨5099, 3, by norm_num, by norm_num⟩
  · exact ⟨5119, 0, by norm_num, by norm_num⟩
  · exact ⟨5119, 1, by norm_num, by norm_num⟩
  · exact ⟨5051, 6, by norm_num, by norm_num⟩
  · exact ⟨5107, 3, by norm_num, by norm_num⟩
  · exact ⟨5119, 2, by norm_num, by norm_num⟩
  · exact ⟨4967, 9, by norm_num, by norm_num⟩
  · exact ⟨5113, 3, by norm_num, by norm_num⟩
  · exact ⟨5101, 4, by norm_num, by norm_num⟩
  · exact ⟨4973, 9, by norm_num, by norm_num⟩
  · exact ⟨5119, 3, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2521To2569 (k : ℕ) (hl : 2521 ≤ k) (hr : k < 2569) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2545
  · exact statementRange2521To2545 k hl h
  · exact statementRange2545To2569 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2569To2593 (k : ℕ) (hl : 2569 ≤ k) (hr : k < 2593) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨5107, 4, by norm_num, by norm_num⟩
  · exact ⟨4691, 15, by norm_num, by norm_num⟩
  · exact ⟨4943, 10, by norm_num, by norm_num⟩
  · exact ⟨5113, 4, by norm_num, by norm_num⟩
  · exact ⟨5147, 0, by norm_num, by norm_num⟩
  · exact ⟨5147, 1, by norm_num, by norm_num⟩
  · exact ⟨5119, 4, by norm_num, by norm_num⟩
  · exact ⟨5153, 0, by norm_num, by norm_num⟩
  · exact ⟨5153, 1, by norm_num, by norm_num⟩
  · exact ⟨5107, 5, by norm_num, by norm_num⟩
  · exact ⟨5087, 6, by norm_num, by norm_num⟩
  · exact ⟨5153, 2, by norm_num, by norm_num⟩
  · exact ⟨5113, 5, by norm_num, by norm_num⟩
  · exact ⟨5147, 3, by norm_num, by norm_num⟩
  · exact ⟨5167, 0, by norm_num, by norm_num⟩
  · exact ⟨5167, 1, by norm_num, by norm_num⟩
  · exact ⟨5171, 0, by norm_num, by norm_num⟩
  · exact ⟨5171, 1, by norm_num, by norm_num⟩
  · exact ⟨5167, 2, by norm_num, by norm_num⟩
  · exact ⟨4889, 12, by norm_num, by norm_num⟩
  · exact ⟨5179, 0, by norm_num, by norm_num⟩
  · exact ⟨5179, 1, by norm_num, by norm_num⟩
  · exact ⟨5021, 9, by norm_num, by norm_num⟩
  · exact ⟨5167, 3, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2593To2617 (k : ℕ) (hl : 2593 ≤ k) (hr : k < 2617) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨5179, 2, by norm_num, by norm_num⟩
  · exact ⟨5189, 0, by norm_num, by norm_num⟩
  · exact ⟨5189, 1, by norm_num, by norm_num⟩
  · exact ⟨4993, 10, by norm_num, by norm_num⟩
  · exact ⟨4547, 18, by norm_num, by norm_num⟩
  · exact ⟨5197, 0, by norm_num, by norm_num⟩
  · exact ⟨5197, 1, by norm_num, by norm_num⟩
  · exact ⟨5039, 9, by norm_num, by norm_num⟩
  · exact ⟨5171, 4, by norm_num, by norm_num⟩
  · exact ⟨5197, 2, by norm_num, by norm_num⟩
  · exact ⟨5189, 3, by norm_num, by norm_num⟩
  · exact ⟨5209, 0, by norm_num, by norm_num⟩
  · exact ⟨5209, 1, by norm_num, by norm_num⟩
  · exact ⟨5051, 9, by norm_num, by norm_num⟩
  · exact ⟨5197, 3, by norm_num, by norm_num⟩
  · exact ⟨5209, 2, by norm_num, by norm_num⟩
  · exact ⟨5147, 6, by norm_num, by norm_num⟩
  · exact ⟨5189, 4, by norm_num, by norm_num⟩
  · exact ⟨5023, 10, by norm_num, by norm_num⟩
  · exact ⟨5153, 6, by norm_num, by norm_num⟩
  · exact ⟨5227, 0, by norm_num, by norm_num⟩
  · exact ⟨5227, 1, by norm_num, by norm_num⟩
  · exact ⟨5231, 0, by norm_num, by norm_num⟩
  · exact ⟨5233, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2569To2617 (k : ℕ) (hl : 2569 ≤ k) (hr : k < 2617) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2593
  · exact statementRange2569To2593 k hl h
  · exact statementRange2593To2617 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2521To2617 (k : ℕ) (hl : 2521 ≤ k) (hr : k < 2617) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2569
  · exact statementRange2521To2569 k hl h
  · exact statementRange2569To2617 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2617To2641 (k : ℕ) (hl : 2617 ≤ k) (hr : k < 2641) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨5233, 1, by norm_num, by norm_num⟩
  · exact ⟨5237, 0, by norm_num, by norm_num⟩
  · exact ⟨5237, 1, by norm_num, by norm_num⟩
  · exact ⟨5233, 2, by norm_num, by norm_num⟩
  · exact ⟨5171, 6, by norm_num, by norm_num⟩
  · exact ⟨5237, 2, by norm_num, by norm_num⟩
  · exact ⟨5197, 5, by norm_num, by norm_num⟩
  · exact ⟨5231, 3, by norm_num, by norm_num⟩
  · exact ⟨5233, 3, by norm_num, by norm_num⟩
  · exact ⟨5011, 11, by norm_num, by norm_num⟩
  · exact ⟨5237, 3, by norm_num, by norm_num⟩
  · exact ⟨4969, 12, by norm_num, by norm_num⟩
  · exact ⟨5227, 4, by norm_num, by norm_num⟩
  · exact ⟨5261, 0, by norm_num, by norm_num⟩
  · exact ⟨5261, 1, by norm_num, by norm_num⟩
  · exact ⟨5233, 4, by norm_num, by norm_num⟩
  · exact ⟨4817, 15, by norm_num, by norm_num⟩
  · exact ⟨5261, 2, by norm_num, by norm_num⟩
  · exact ⟨4933, 13, by norm_num, by norm_num⟩
  · exact ⟨5273, 0, by norm_num, by norm_num⟩
  · exact ⟨5273, 1, by norm_num, by norm_num⟩
  · exact ⟨5227, 5, by norm_num, by norm_num⟩
  · exact ⟨5279, 0, by norm_num, by norm_num⟩
  · exact ⟨5281, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2641To2665 (k : ℕ) (hl : 2641 ≤ k) (hr : k < 2665) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨5281, 1, by norm_num, by norm_num⟩
  · exact ⟨4637, 18, by norm_num, by norm_num⟩
  · exact ⟨5279, 2, by norm_num, by norm_num⟩
  · exact ⟨5281, 2, by norm_num, by norm_num⟩
  · exact ⟨5273, 3, by norm_num, by norm_num⟩
  · exact ⟨5261, 4, by norm_num, by norm_num⟩
  · exact ⟨5197, 7, by norm_num, by norm_num⟩
  · exact ⟨5297, 0, by norm_num, by norm_num⟩
  · exact ⟨5297, 1, by norm_num, by norm_num⟩
  · exact ⟨5101, 10, by norm_num, by norm_num⟩
  · exact ⟨5303, 0, by norm_num, by norm_num⟩
  · exact ⟨5303, 1, by norm_num, by norm_num⟩
  · exact ⟨5209, 7, by norm_num, by norm_num⟩
  · exact ⟨5309, 0, by norm_num, by norm_num⟩
  · exact ⟨5309, 1, by norm_num, by norm_num⟩
  · exact ⟨5281, 4, by norm_num, by norm_num⟩
  · exact ⟨5297, 3, by norm_num, by norm_num⟩
  · exact ⟨5309, 2, by norm_num, by norm_num⟩
  · exact ⟨5119, 10, by norm_num, by norm_num⟩
  · exact ⟨5303, 3, by norm_num, by norm_num⟩
  · exact ⟨5323, 0, by norm_num, by norm_num⟩
  · exact ⟨5323, 1, by norm_num, by norm_num⟩
  · exact ⟨5309, 3, by norm_num, by norm_num⟩
  · exact ⟨5297, 4, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2617To2665 (k : ℕ) (hl : 2617 ≤ k) (hr : k < 2665) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2641
  · exact statementRange2617To2641 k hl h
  · exact statementRange2641To2665 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2665To2689 (k : ℕ) (hl : 2665 ≤ k) (hr : k < 2689) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨5323, 2, by norm_num, by norm_num⟩
  · exact ⟨5333, 0, by norm_num, by norm_num⟩
  · exact ⟨5333, 1, by norm_num, by norm_num⟩
  · exact ⟨5209, 8, by norm_num, by norm_num⟩
  · exact ⟨5051, 12, by norm_num, by norm_num⟩
  · exact ⟨5333, 2, by norm_num, by norm_num⟩
  · exact ⟨5101, 11, by norm_num, by norm_num⟩
  · exact ⟨5273, 6, by norm_num, by norm_num⟩
  · exact ⟨5347, 0, by norm_num, by norm_num⟩
  · exact ⟨5347, 1, by norm_num, by norm_num⟩
  · exact ⟨5351, 0, by norm_num, by norm_num⟩
  · exact ⟨5351, 1, by norm_num, by norm_num⟩
  · exact ⟨5347, 2, by norm_num, by norm_num⟩
  · exact ⟨3557, 30, by norm_num, by norm_num⟩
  · exact ⟨5351, 2, by norm_num, by norm_num⟩
  · exact ⟨5233, 8, by norm_num, by norm_num⟩
  · exact ⟨4481, 21, by norm_num, by norm_num⟩
  · exact ⟨5347, 3, by norm_num, by norm_num⟩
  · exact ⟨5167, 10, by norm_num, by norm_num⟩
  · exact ⟨5351, 3, by norm_num, by norm_num⟩
  · exact ⟨5273, 7, by norm_num, by norm_num⟩
  · exact ⟨5323, 5, by norm_num, by norm_num⟩
  · exact ⟨5303, 6, by norm_num, by norm_num⟩
  · exact ⟨5279, 7, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2689To2713 (k : ℕ) (hl : 2689 ≤ k) (hr : k < 2713) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨5347, 4, by norm_num, by norm_num⟩
  · exact ⟨5381, 0, by norm_num, by norm_num⟩
  · exact ⟨5381, 1, by norm_num, by norm_num⟩
  · exact ⟨4993, 14, by norm_num, by norm_num⟩
  · exact ⟨5387, 0, by norm_num, by norm_num⟩
  · exact ⟨5387, 1, by norm_num, by norm_num⟩
  · exact ⟨4999, 14, by norm_num, by norm_num⟩
  · exact ⟨5393, 0, by norm_num, by norm_num⟩
  · exact ⟨5393, 1, by norm_num, by norm_num⟩
  · exact ⟨5347, 5, by norm_num, by norm_num⟩
  · exact ⟨5399, 0, by norm_num, by norm_num⟩
  · exact ⟨5399, 1, by norm_num, by norm_num⟩
  · exact ⟨5011, 14, by norm_num, by norm_num⟩
  · exact ⟨5387, 3, by norm_num, by norm_num⟩
  · exact ⟨5407, 0, by norm_num, by norm_num⟩
  · exact ⟨5407, 1, by norm_num, by norm_num⟩
  · exact ⟨5393, 3, by norm_num, by norm_num⟩
  · exact ⟨5413, 0, by norm_num, by norm_num⟩
  · exact ⟨5413, 1, by norm_num, by norm_num⟩
  · exact ⟨5417, 0, by norm_num, by norm_num⟩
  · exact ⟨5419, 0, by norm_num, by norm_num⟩
  · exact ⟨5419, 1, by norm_num, by norm_num⟩
  · exact ⟨5351, 6, by norm_num, by norm_num⟩
  · exact ⟨5417, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2665To2713 (k : ℕ) (hl : 2665 ≤ k) (hr : k < 2713) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2689
  · exact statementRange2665To2689 k hl h
  · exact statementRange2689To2713 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2617To2713 (k : ℕ) (hl : 2617 ≤ k) (hr : k < 2713) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2665
  · exact statementRange2617To2665 k hl h
  · exact statementRange2665To2713 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2521To2713 (k : ℕ) (hl : 2521 ≤ k) (hr : k < 2713) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2617
  · exact statementRange2521To2617 k hl h
  · exact statementRange2617To2713 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2713To2737 (k : ℕ) (hl : 2713 ≤ k) (hr : k < 2737) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨5419, 2, by norm_num, by norm_num⟩
  · exact ⟨4547, 21, by norm_num, by norm_num⟩
  · exact ⟨5431, 0, by norm_num, by norm_num⟩
  · exact ⟨5431, 1, by norm_num, by norm_num⟩
  · exact ⟨5417, 3, by norm_num, by norm_num⟩
  · exact ⟨5437, 0, by norm_num, by norm_num⟩
  · exact ⟨5437, 1, by norm_num, by norm_num⟩
  · exact ⟨5441, 0, by norm_num, by norm_num⟩
  · exact ⟨5443, 0, by norm_num, by norm_num⟩
  · exact ⟨5443, 1, by norm_num, by norm_num⟩
  · exact ⟨4799, 18, by norm_num, by norm_num⟩
  · exact ⟨5449, 0, by norm_num, by norm_num⟩
  · exact ⟨5449, 1, by norm_num, by norm_num⟩
  · exact ⟨5381, 6, by norm_num, by norm_num⟩
  · exact ⟨5437, 3, by norm_num, by norm_num⟩
  · exact ⟨5449, 2, by norm_num, by norm_num⟩
  · exact ⟨5441, 3, by norm_num, by norm_num⟩
  · exact ⟨5443, 3, by norm_num, by norm_num⟩
  · exact ⟨5431, 4, by norm_num, by norm_num⟩
  · exact ⟨5393, 6, by norm_num, by norm_num⟩
  · exact ⟨5449, 3, by norm_num, by norm_num⟩
  · exact ⟨5437, 4, by norm_num, by norm_num⟩
  · exact ⟨5471, 0, by norm_num, by norm_num⟩
  · exact ⟨5471, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2737To2761 (k : ℕ) (hl : 2737 ≤ k) (hr : k < 2761) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨5443, 4, by norm_num, by norm_num⟩
  · exact ⟨5477, 0, by norm_num, by norm_num⟩
  · exact ⟨5479, 0, by norm_num, by norm_num⟩
  · exact ⟨5479, 1, by norm_num, by norm_num⟩
  · exact ⟨5483, 0, by norm_num, by norm_num⟩
  · exact ⟨5483, 1, by norm_num, by norm_num⟩
  · exact ⟨5479, 2, by norm_num, by norm_num⟩
  · exact ⟨5471, 3, by norm_num, by norm_num⟩
  · exact ⟨5483, 2, by norm_num, by norm_num⟩
  · exact ⟨5443, 5, by norm_num, by norm_num⟩
  · exact ⟨5477, 3, by norm_num, by norm_num⟩
  · exact ⟨5479, 3, by norm_num, by norm_num⟩
  · exact ⟨5449, 5, by norm_num, by norm_num⟩
  · exact ⟨5501, 0, by norm_num, by norm_num⟩
  · exact ⟨5503, 0, by norm_num, by norm_num⟩
  · exact ⟨5503, 1, by norm_num, by norm_num⟩
  · exact ⟨5507, 0, by norm_num, by norm_num⟩
  · exact ⟨5507, 1, by norm_num, by norm_num⟩
  · exact ⟨5503, 2, by norm_num, by norm_num⟩
  · exact ⟨5441, 6, by norm_num, by norm_num⟩
  · exact ⟨5507, 2, by norm_num, by norm_num⟩
  · exact ⟨5419, 7, by norm_num, by norm_num⟩
  · exact ⟨5519, 0, by norm_num, by norm_num⟩
  · exact ⟨5521, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2713To2761 (k : ℕ) (hl : 2713 ≤ k) (hr : k < 2761) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2737
  · exact statementRange2713To2737 k hl h
  · exact statementRange2737To2761 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2761To2785 (k : ℕ) (hl : 2761 ≤ k) (hr : k < 2785) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨5521, 1, by norm_num, by norm_num⟩
  · exact ⟨5507, 3, by norm_num, by norm_num⟩
  · exact ⟨5527, 0, by norm_num, by norm_num⟩
  · exact ⟨5527, 1, by norm_num, by norm_num⟩
  · exact ⟨5531, 0, by norm_num, by norm_num⟩
  · exact ⟨5531, 1, by norm_num, by norm_num⟩
  · exact ⟨5527, 2, by norm_num, by norm_num⟩
  · exact ⟨5519, 3, by norm_num, by norm_num⟩
  · exact ⟨5531, 2, by norm_num, by norm_num⟩
  · exact ⟨5443, 7, by norm_num, by norm_num⟩
  · exact ⟨5471, 6, by norm_num, by norm_num⟩
  · exact ⟨5527, 3, by norm_num, by norm_num⟩
  · exact ⟨5449, 7, by norm_num, by norm_num⟩
  · exact ⟨5531, 3, by norm_num, by norm_num⟩
  · exact ⟨5519, 4, by norm_num, by norm_num⟩
  · exact ⟨5521, 4, by norm_num, by norm_num⟩
  · exact ⟨5483, 6, by norm_num, by norm_num⟩
  · exact ⟨5557, 0, by norm_num, by norm_num⟩
  · exact ⟨5557, 1, by norm_num, by norm_num⟩
  · exact ⟨5399, 9, by norm_num, by norm_num⟩
  · exact ⟨5563, 0, by norm_num, by norm_num⟩
  · exact ⟨5563, 1, by norm_num, by norm_num⟩
  · exact ⟨5279, 12, by norm_num, by norm_num⟩
  · exact ⟨5569, 0, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2785To2809 (k : ℕ) (hl : 2785 ≤ k) (hr : k < 2809) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨5569, 1, by norm_num, by norm_num⟩
  · exact ⟨5573, 0, by norm_num, by norm_num⟩
  · exact ⟨5573, 1, by norm_num, by norm_num⟩
  · exact ⟨5569, 2, by norm_num, by norm_num⟩
  · exact ⟨5507, 6, by norm_num, by norm_num⟩
  · exact ⟨5581, 0, by norm_num, by norm_num⟩
  · exact ⟨5581, 1, by norm_num, by norm_num⟩
  · exact ⟨5297, 12, by norm_num, by norm_num⟩
  · exact ⟨5569, 3, by norm_num, by norm_num⟩
  · exact ⟨5581, 2, by norm_num, by norm_num⟩
  · exact ⟨5591, 0, by norm_num, by norm_num⟩
  · exact ⟨5591, 1, by norm_num, by norm_num⟩
  · exact ⟨5563, 4, by norm_num, by norm_num⟩
  · exact ⟨5309, 12, by norm_num, by norm_num⟩
  · exact ⟨5591, 2, by norm_num, by norm_num⟩
  · exact ⟨5569, 4, by norm_num, by norm_num⟩
  · exact ⟨5531, 6, by norm_num, by norm_num⟩
  · exact ⟨5573, 4, by norm_num, by norm_num⟩
  · exact ⟨5557, 5, by norm_num, by norm_num⟩
  · exact ⟨5591, 3, by norm_num, by norm_num⟩
  · exact ⟨5483, 8, by norm_num, by norm_num⟩
  · exact ⟨5581, 4, by norm_num, by norm_num⟩
  · exact ⟨4967, 18, by norm_num, by norm_num⟩
  · exact ⟨5519, 7, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2761To2809 (k : ℕ) (hl : 2761 ≤ k) (hr : k < 2809) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2785
  · exact statementRange2761To2785 k hl h
  · exact statementRange2785To2809 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2713To2809 (k : ℕ) (hl : 2713 ≤ k) (hr : k < 2809) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2761
  · exact statementRange2713To2761 k hl h
  · exact statementRange2761To2809 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2809To2833 (k : ℕ) (hl : 2809 ≤ k) (hr : k < 2833) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨5569, 5, by norm_num, by norm_num⟩
  · exact ⟨5333, 12, by norm_num, by norm_num⟩
  · exact ⟨5623, 0, by norm_num, by norm_num⟩
  · exact ⟨5623, 1, by norm_num, by norm_num⟩
  · exact ⟨3449, 33, by norm_num, by norm_num⟩
  · exact ⟨5557, 6, by norm_num, by norm_num⟩
  · exact ⟨5623, 2, by norm_num, by norm_num⟩
  · exact ⟨5471, 9, by norm_num, by norm_num⟩
  · exact ⟨5563, 6, by norm_num, by norm_num⟩
  · exact ⟨5437, 10, by norm_num, by norm_num⟩
  · exact ⟨5639, 0, by norm_num, by norm_num⟩
  · exact ⟨5641, 0, by norm_num, by norm_num⟩
  · exact ⟨5641, 1, by norm_num, by norm_num⟩
  · exact ⟨5573, 6, by norm_num, by norm_num⟩
  · exact ⟨5647, 0, by norm_num, by norm_num⟩
  · exact ⟨5647, 1, by norm_num, by norm_num⟩
  · exact ⟨5651, 0, by norm_num, by norm_num⟩
  · exact ⟨5653, 0, by norm_num, by norm_num⟩
  · exact ⟨5653, 1, by norm_num, by norm_num⟩
  · exact ⟨5657, 0, by norm_num, by norm_num⟩
  · exact ⟨5659, 0, by norm_num, by norm_num⟩
  · exact ⟨5659, 1, by norm_num, by norm_num⟩
  · exact ⟨5591, 6, by norm_num, by norm_num⟩
  · exact ⟨5657, 2, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2833To2857 (k : ℕ) (hl : 2833 ≤ k) (hr : k < 2857) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨5659, 2, by norm_num, by norm_num⟩
  · exact ⟨5669, 0, by norm_num, by norm_num⟩
  · exact ⟨5669, 1, by norm_num, by norm_num⟩
  · exact ⟨5641, 4, by norm_num, by norm_num⟩
  · exact ⟨5657, 3, by norm_num, by norm_num⟩
  · exact ⟨5669, 2, by norm_num, by norm_num⟩
  · exact ⟨5647, 4, by norm_num, by norm_num⟩
  · exact ⟨5519, 9, by norm_num, by norm_num⟩
  · exact ⟨5683, 0, by norm_num, by norm_num⟩
  · exact ⟨5683, 1, by norm_num, by norm_num⟩
  · exact ⟨5669, 3, by norm_num, by norm_num⟩
  · exact ⟨5689, 0, by norm_num, by norm_num⟩
  · exact ⟨5689, 1, by norm_num, by norm_num⟩
  · exact ⟨5693, 0, by norm_num, by norm_num⟩
  · exact ⟨5693, 1, by norm_num, by norm_num⟩
  · exact ⟨5689, 2, by norm_num, by norm_num⟩
  · exact ⟨5051, 18, by norm_num, by norm_num⟩
  · exact ⟨5701, 0, by norm_num, by norm_num⟩
  · exact ⟨5701, 1, by norm_num, by norm_num⟩
  · exact ⟨5417, 12, by norm_num, by norm_num⟩
  · exact ⟨5689, 3, by norm_num, by norm_num⟩
  · exact ⟨5701, 2, by norm_num, by norm_num⟩
  · exact ⟨5711, 0, by norm_num, by norm_num⟩
  · exact ⟨5711, 1, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2809To2857 (k : ℕ) (hl : 2809 ≤ k) (hr : k < 2857) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2833
  · exact statementRange2809To2833 k hl h
  · exact statementRange2833To2857 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2857To2881 (k : ℕ) (hl : 2857 ≤ k) (hr : k < 2881) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨5683, 4, by norm_num, by norm_num⟩
  · exact ⟨5717, 0, by norm_num, by norm_num⟩
  · exact ⟨5717, 1, by norm_num, by norm_num⟩
  · exact ⟨5689, 4, by norm_num, by norm_num⟩
  · exact ⟨5651, 6, by norm_num, by norm_num⟩
  · exact ⟨5717, 2, by norm_num, by norm_num⟩
  · exact ⟨5527, 10, by norm_num, by norm_num⟩
  · exact ⟨5711, 3, by norm_num, by norm_num⟩
  · exact ⟨5659, 6, by norm_num, by norm_num⟩
  · exact ⟨5701, 4, by norm_num, by norm_num⟩
  · exact ⟨5717, 3, by norm_num, by norm_num⟩
  · exact ⟨5737, 0, by norm_num, by norm_num⟩
  · exact ⟨5737, 1, by norm_num, by norm_num⟩
  · exact ⟨5741, 0, by norm_num, by norm_num⟩
  · exact ⟨5743, 0, by norm_num, by norm_num⟩
  · exact ⟨5743, 1, by norm_num, by norm_num⟩
  · exact ⟨5297, 15, by norm_num, by norm_num⟩
  · exact ⟨5749, 0, by norm_num, by norm_num⟩
  · exact ⟨5749, 1, by norm_num, by norm_num⟩
  · exact ⟨5591, 9, by norm_num, by norm_num⟩
  · exact ⟨5737, 3, by norm_num, by norm_num⟩
  · exact ⟨5749, 2, by norm_num, by norm_num⟩
  · exact ⟨5741, 3, by norm_num, by norm_num⟩
  · exact ⟨5743, 3, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2881To2888 (k : ℕ) (hl : 2881 ≤ k) (hr : k < 2888) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  interval_cases k
  · exact ⟨5563, 10, by norm_num, by norm_num⟩
  · exact ⟨5693, 6, by norm_num, by norm_num⟩
  · exact ⟨5749, 3, by norm_num, by norm_num⟩
  · exact ⟨5737, 4, by norm_num, by norm_num⟩
  · exact ⟨5483, 12, by norm_num, by norm_num⟩
  · exact ⟨5741, 4, by norm_num, by norm_num⟩
  · exact ⟨5743, 4, by norm_num, by norm_num⟩

set_option maxHeartbeats 400000 in
private theorem statementRange2857To2888 (k : ℕ) (hl : 2857 ≤ k) (hr : k < 2888) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2881
  · exact statementRange2857To2881 k hl h
  · exact statementRange2881To2888 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2809To2888 (k : ℕ) (hl : 2809 ≤ k) (hr : k < 2888) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2857
  · exact statementRange2809To2857 k hl h
  · exact statementRange2857To2888 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2713To2888 (k : ℕ) (hl : 2713 ≤ k) (hr : k < 2888) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2809
  · exact statementRange2713To2809 k hl h
  · exact statementRange2809To2888 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2521To2888 (k : ℕ) (hl : 2521 ≤ k) (hr : k < 2888) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2713
  · exact statementRange2521To2713 k hl h
  · exact statementRange2713To2888 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange2161To2888 (k : ℕ) (hl : 2161 ≤ k) (hr : k < 2888) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2521
  · exact statementRange2161To2521 k hl h
  · exact statementRange2521To2888 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1441To2888 (k : ℕ) (hl : 1441 ≤ k) (hr : k < 2888) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 2161
  · exact statementRange1441To2161 k hl h
  · exact statementRange2161To2888 k (by omega) hr

set_option maxHeartbeats 400000 in
private theorem statementRange1To2888 (k : ℕ) (hl : 1 ≤ k) (hr : k < 2888) :
    ∃ p b : ℕ, p.Prime ∧ p + 2*b^2 = 2*k+1 := by
  by_cases h : k < 1441
  · exact statementRange1To1441 k hl h
  · exact statementRange1441To2888 k (by omega) hr

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b29-stern-small-odd-verified-100/ (exclude .lake/) -/


namespace SharpBounds

/-- Verified odd prefix `[3, C]` where every odd integer is `p + 2b²` (`p` prime, `b ≥ 0`; sharp ceiling `5775`). -/
def target_pred (C : ℝ) : Prop :=
  3 ≤ C ∧ ∀ n : ℕ, 3 ≤ n → (n : ℝ) ≤ C → Odd n →
    ∃ (p b : ℕ), Nat.Prime p ∧ p + 2 * b ^ 2 = n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (5775) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro m hlo hhi hmod
  have hmax : m ≤ 5775 := by exact_mod_cast hhi
  obtain ⟨k, hk⟩ := hmod
  have he : m = 2*k+1 := by omega
  subst m
  exact statementRange1To2888 k (by omega) (by omega)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
