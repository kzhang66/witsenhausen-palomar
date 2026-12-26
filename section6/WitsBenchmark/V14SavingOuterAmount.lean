/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterCharge
public import WitsBenchmark.V14SavingOuterPrice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

namespace Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {l A q L v t m n : ℕ}

theorem join_costs {a b d e f h : ℕ} {x y u z : ℝ} {cost : F}
    (hs : source a b d e f h cost)
    (hx : x ≤ (charge a b).val)
    (hy : y ≤ (common e).val - (reward d e).val)
    (hu : (common h).val - (payment f h).val - (charge f h).val ≤ u)
    (hz : z ≤ cost.val) :
    0.04*(x+y)+z < 0.04*u := by
  have hh := below_val hs
  simp only [val_plus,val_times,show (g 40).val=0.04 by rw [val_g];norm_num] at hh
  linarith only [hx,hy,hu,hz,hh]

theorem certified_cell (hp : p.σ=5) (hc : Checked l A q L v t m n)
    (hv : b0 (pt A) (pt q) 0=pt v) :
    bill p (pt l) (pt A) (pt q-0.025) (pt q) (pt L) 0 0.46 <
      0.04*leftEffort p (pt l+pt q) (pt t) := by
  have ht := table_val hp hc
  obtain ⟨_,_,⟨_,h₀,h₁,_,_,hl,ha,_⟩,hs⟩ := hc
  simp only [bill,hv]
  apply join_costs hs _ _ _ ht
  · rw [show pt l+(pt q-0.025)=pt (l+q-25) by
      rw [delta_val (by omega),sum_val,show pt 25=0.025 by norm_num [pt]];ring]
    apply charge_upper hp (by omega) (by omega)
    rw [delta_val (by omega),delta_val (by omega),sum_val,sum_val]
    ring
  · rw [←sum_val]
    apply left_upper hp (by omega) (by omega)
    · rw [sum_val,sum_val,sum_val,show pt 25=0.025 by norm_num [pt]]
      ring
    have hh : (q:ℝ) ≤ v := by exact_mod_cast h₀
    unfold pt;linarith
  rw [←sum_val]
  apply left_lower hp (by omega) (by omega)
  rw [sum_val (l+q)]

end Calc

end Wits.Gaussian.V14.Geo.OuterTrial
