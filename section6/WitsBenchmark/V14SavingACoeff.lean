/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Init

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 200000000
set_option maxRecDepth 20000
set_option Elab.async false

def fac : Nat → Nat
 | 0 => 1
 | i+1 => (i+1)*fac i

def pnum (j i : Nat) := 10^19*(j*j)^i
def pden (m i : Nat) := 3825^i*fac (2*i+m)
def part (j m i : Nat) := (-1:Int)^i*(pnum j i/pden m i : Nat)
def wave (j m : Nat) : Nat → Int
 | 0 => 0
 | i+1 => wave j m i + part j m i

def waveOK (j a b : Nat) : Prop := j = 0 ∧ a = 0 ∧ b = 0 ∨
   (a:Int)*10000 + wave j 0 19 + 40 ≤ 10^19 ∧
   (b:Int)*1000000 + j*wave j 1 19 + 10000 ≤ (j:Int)*10^19
instance (j a b : Nat) : Decidable (waveOK j a b) := by unfold waveOK;infer_instance

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
