/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterZone
public import WitsBenchmark.V14SavingOuterBell_M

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

theorem ticket_grid (hc : Checked l A q L v t m n) :
    pt (q/5) = 0.20*pt q ∧ 1 ≤ obs m-0.20*pt q ∧ 1 ≤ pt v-obs n := by
  obtain ⟨_,⟨he,_,_,hd,hv⟩,_,_⟩ := hc
  have hq : (q:ℝ) = 5*((q/5:ℕ):ℝ) := by
    exact_mod_cast (show q = 5*(q/5) by omega)
  have h₁ : (1000:ℝ)+((q/5:ℕ):ℝ) ≤ (tick m:ℝ) := by exact_mod_cast hd
  have h₂ : (1000:ℝ)+(tick n:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv
  rw [←tick_value,←tick_value]
  unfold pt
  refine ⟨?_,?_,?_⟩ <;> linarith only [h₁,h₂,hq]

theorem fee_val (hp : p.σ=5) (hc : Checked l A q L v t m n) :
    feeCap (firstMass p (pt A) (pt q) (pt L)) (secondMass p (pt A) (pt q)) (0.20*pt q) (pt v) m n ≤
    (triple (g 1001*ratio (A-L) (A+q)) (ratio A (A+q)) (q/5) v (tick m) (tick n)).val := by
  rw [←(ticket_grid hc).1]
  obtain ⟨⟨he,hf⟩,⟨_,hm,_,hd,hv⟩,⟨_,_,_,_,hl,_,ha,_⟩,_⟩ := hc
  apply triple_val _ _ (by omega) hm (by omega)
  · have hh := ratio_bound hp (show 0<A-L by omega) (show A-L ≤ A+q by omega) he
    rw [delta_val hl.le,sum_val] at hh
    rw [firstMass,mul_div_assoc,val_times,show (g 1001).val = 1.001 by rw [val_g];norm_num]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  have hh := ratio_bound hp ha (show A ≤ A+q by omega) hf
  rw [sum_val] at hh
  exact hh

theorem table_val (hp : p.σ=5) (hc : Checked l A q L v t m n) :
    obsTable 0.46 (pt v) (envelope p (pt A) (pt q) (pt L)) (coverB (pt v)) ≤
    (table A q L v (tick m) (tick n)).val := by
  have hh := fee_val hp hc
  obtain ⟨_,hd,hv⟩ := ticket_grid hc
  obtain ⟨_,⟨_,hm,hn,_,hv'⟩,⟨hu,_,_,hq,_,_,_,_⟩,_⟩ := hc
  have hg : pt q ∈ Icc (0:ℝ) 5.75 := by
    have hx : (q:ℝ) ≤ 5750 := by exact_mod_cast hq
    unfold pt
    exact ⟨by positivity,by linarith⟩
  have hk : 1500 < v := by unfold tick at hv';omega
  apply (sum_table p hg (show 0 ≤ pt L by unfold pt;positivity) hd hm hn hv).trans
  have hl := side_price (show 0<v-1500 by omega)
  have hr := side_price (show 0<18000-v by omega)
  rw [delta_val hk.le,show pt 1500=1.5 by norm_num [pt]] at hl
  rw [delta_val hu.le,show pt 18000=18 by norm_num [pt]] at hr
  have he : (g (v+460)).val=pt v+0.46 := by
    rw [val_g,Nat.cast_add,Nat.cast_ofNat,pt];ring
  unfold tableCap table
  rw [val_plus,val_plus,val_times,val_times,he,←sq]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hh (sq_nonneg _)) hl) hr

end Calc

end Wits.Gaussian.V14.Geo.OuterTrial
