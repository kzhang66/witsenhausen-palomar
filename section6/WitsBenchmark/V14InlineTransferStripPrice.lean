/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferExp
public import WitsBenchmark.PracFarGrid_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Reference Central InlineE6

def payPlus (n : ℕ) := lowerPow (InlineE6.scale+n) Geo.repeats

theorem payPlus_le (n : ℕ) : (payPlus n:ℝ)/InlineE6.scale ≤ exp ((n:ℝ)/1000000) := by
  apply le_trans (lowerPow_le ..)
  apply Geo.repeated_exp (by positivity)
  rw [Nat.cast_add,add_div,div_self InlineE6.scale_pos.ne']
  unfold InlineE6.scale Geo.repeats
  norm_num
  ring

theorem normalizer :
    (0.07978845:ℝ) ≤ unitFactor/5 ∧ unitFactor/5 ≤ 0.079788457 := by
  obtain ⟨h,g⟩ := TableBound.normal_box
  norm_num [TableBound.prec,TableBound.cLow,TableBound.cHigh] at h g
  constructor <;> linarith

theorem strip_floor {n m : ℕ} {x : ℝ}
    (hx : x^2/200 ≤ (n:ℝ)/10^6) (hm : InlineE6.scale*m ≤ pay n*10^13) :
    0.07978845*((m:ℝ)/10^13)^4 ≤ dens classical x := by
  have h : (m:ℝ)/10^13 ≤ exp (-(x^2/200)) := by
    have he := exp_floor (x:= -(x^2/200)) n m (10^13) (by decide)
      (by norm_num at hx;linarith only [hx]) hm
    norm_num at he ⊢
    exact he
  rw [Local.Numbers.source_density (p:=classical) rfl x,div_eq_mul_inv (unitFactor/5),
    ←exp_neg,show -(x^2/50) = ((4:ℕ):ℝ)*(-(x^2/200)) by norm_num;ring,exp_nat_mul]
  exact mul_le_mul normalizer.1 (pow_le_pow_left₀ (by positivity) h _) (by positivity)
    (by have := normalizer.1;linarith)

theorem strip_upper {n m : ℕ} {x z : ℝ} (hz : 0 ≤ z)
    (hx : (n:ℝ)/10^6 ≤ x^2/50) (hm : InlineE6.scale*m ≤ payPlus n*10^8)
    (hg : (0.079788457:ℝ) ≤ z*((m:ℝ)/10^8)) : dens classical x ≤ z := by
  have ht : (m:ℝ)/10^8 ≤ (payPlus n:ℝ)/InlineE6.scale := by
    rw [div_le_div_iff₀ (by positivity) InlineE6.scale_pos,mul_comm]
    exact_mod_cast hm
  rw [Local.Numbers.source_density (p:=classical) rfl x,div_le_iff₀ (exp_pos _)]
  apply normalizer.2.trans
  apply hg.trans
  exact mul_le_mul_of_nonneg_left (ht.trans ((payPlus_le n).trans
    (exp_le_exp.mpr (by norm_num at hx;exact hx)))) hz

theorem strip_radial {x y : ℝ} (h : |x| ≤ |y|) : dens classical y ≤ dens classical x := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,sq_abs] at hh
  rw [Local.Numbers.source_density (p:=classical) rfl x,
    Local.Numbers.source_density (p:=classical) rfl y]
  apply div_le_div_of_nonneg_left (by linarith only [normalizer.1]) (exp_pos _)
  exact exp_le_exp.mpr (by linarith only [hh])

end Wits.Gaussian.V14.InlineTransfer
