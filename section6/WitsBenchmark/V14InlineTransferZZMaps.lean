/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferCutSpeed_M
public import WitsBenchmark.V14InlineTransferZZCompose
public import WitsBenchmark.V14OuterE22Weights

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer Local13 Debit
namespace Rebase

def sign (b : Bool) : ℤ := if b then 1 else -1
def cell (i : Fin 7) (b : Bool) : Fin 13 :=
  if b then ⟨6+i.val,by omega⟩ else ⟨6-i.val,by omega⟩
def L (j : Fin 14) : ℤ := packed₀ (cuts j) * (X / (Outer.scale:ℤ))
def coeff (i : Fin 7) (b : Bool) := (cells (cell i b)).map
  (fun c => sign b*packed₀ c*(Y / (Outer.scale:ℤ)))
def pad : ℤ := 21*10^29
def start (i : Fin 7) (b : Bool) :=
  let c := cell i b
  if i = 0 then -pad
  else min (boundaries i.castSucc) (if b then L c.castSucc else -L c.succ)-pad
def stop (i : Fin 7) (b : Bool) :=
  let c := cell i b
  if i = 6 then 494021*10^29
  else max (boundaries i.succ) (if b then L c.succ else -L c.castSucc)+pad
def refMap (i : Fin 7) (b : Bool) : Map :=
  ⟨start i b+stop i b-boundaries i.castSucc-boundaries i.succ,
    stop i b-start i b,boundaries i.succ-boundaries i.castSucc⟩
def arcMap (i : Fin 7) (b : Bool) : Map :=
  let j := cell i b
  ⟨sign b*(start i b+stop i b)-L j.castSucc-L j.succ,
    sign b*(stop i b-start i b),L j.succ-L j.castSucc⟩
def cost (i : Fin 7) : ℤ := if i = 6 then 7*10^62 else 3*10^57
def gap (i : Fin 7) (b : Bool) :=
  mass (residual (arcMap i b) (coeff i b) (refMap i b) (digits i))
def validate (i : Fin 7) (b : Bool) :=
  decide ((gap i b:ℤ) < cost i * units (arcMap i b) (coeff i b) * units (refMap i b) (digits i))

theorem ranges : ∀ i b, 0 < (refMap i b).d ∧ 0 < (arcMap i b).d ∧
    start i b < stop i b ∧ 1 ≤ cost i ∧ cost i ≤ 7*10^62 := by decide +kernel
set_option maxHeartbeats 25000000 in
theorem first_map : validate 0 false = true := by decide +kernel

end Rebase
end Wits.Gaussian.V14.InlineTransfer
