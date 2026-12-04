import TwinJacobsthal.Pass102DPStart
import TwinJacobsthal.Pass102DPCuts
import TwinJacobsthal.Pass102DPLowerPrefix
import TwinJacobsthal.Pass102DPUpperPrefix
namespace TwinJacobsthal.Pass102.DPMesh
def D : Nat := 10^12
def H : Nat := 10^15
def eps : Nat := 8000000000
def upperWeight (i : Nat) := (i+1)^2*(D-lower (i-1024))
def lowerWeight (i : Nat) := if i<2048 then 0 else (i+1)^2*(upper (i-1024)-D)
def distance (a b : Nat) := (a-b)+(b-a)

def prefixStep (weight mass variation : Nat → Nat) (i : Nat) : Bool :=
  mass (i+1) == mass i + weight i * logStep i &&
  variation (i+1) == variation i + (if i+1<32768 then distance (weight (i+1)) (weight i) else 0)

def roundedCost (weight mass variation : Nat → Nat) (i j boundary : Nat) : Nat :=
  let total := mass j-mass i+j^2*boundary*H+
    eps*(weight i+weight (j-1)+(variation (j-1)-variation i))
  let den := 125000*i^2*H
  (125001*total+den-1)/den

def rowOK (i : Nat) : Bool := Id.run do
  if i < 32768 then
    if !prefixStep upperWeight upperMass upperVariation i then return false
    if !prefixStep lowerWeight lowerMass lowerVariation i then return false
  if i < 2048 || 32256 ≤ i then return true
  if upper i > initialUpper i then return false
  let u := upperCut i
  if u == 0 then
    if upper i != initialUpper i then return false
  else
    if !(i<u && u≤32256 && D+roundedCost upperWeight upperMass upperVariation i u (upper u-D) ≤ upper i) then return false
  let l := lowerCut i
  if l == 0 then return lower i == 0
  return i<l && l≤32256 && lower i+roundedCost lowerWeight lowerMass lowerVariation i l (D-lower l) ≤ D

def blockOK (b : Nat) := (List.range 16).all fun r => let i := 16*b+r; i>32768 || rowOK i

theorem prefix_origin : upperMass 0=0 ∧ upperVariation 0=0 ∧ lowerMass 0=0 ∧ lowerVariation 0=0 := by decide +kernel
end TwinJacobsthal.Pass102.DPMesh
