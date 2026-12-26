/- Toolchain port of an existing v14 module; statements unchanged. -/
module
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

variable {i j : ℕ} {c : ℝ}

theorem right_positive (hp : p.σ=5) (hc : 0 ≤ c) :
    0 ≤ rightEffort p r c := by
  unfold rightEffort
  simp only
  rw [← trial_right hp r hc]
  exact integral_nonneg fun _ => sq_nonneg _

theorem common_value (j : ℕ) : (common j).val = 25+(pt j)^2 := by
  rw [common,val_plus,val_times,val_k,Nat.cast_ofNat,val_g,pow_two]
  rfl

theorem charge_identity (hp : p.σ=5) (hw : pt i+c=pt j) :
    rightEffort p (pt i) c =
    ((25+(pt j)^2)*mass p (pt j)-25*pt j)*rate p (pt i)*exp (-difference i j)*(1/25) := by
  simp only [rightEffort,hw,rate,mass]
  have hj := density_pos p (pt j)
  have ht := tpos p (pt i)
  have hh := source_change hp i j
  rw [mul_assoc (_-_) (25*dens p (pt i)/tail p (pt i))]
  rw [div_mul_eq_mul_div,mul_assoc (25:ℝ) (dens p (pt i)),←hh]
  field_simp

theorem charge_upper (hp : p.σ=5) (hi : 0 < i) (h : i ≤ j) (hw : pt i+c=pt j) :
    rightEffort p (pt i) c ≤ (charge i j).val := by
  rw [charge_identity hp hw,charge,val_times,val_times,val_times,
    val_frac _ (by decide),Nat.cast_one,Nat.cast_ofNat]
  have hh : (25+(pt j)^2)*mass p (pt j)-25*pt j ≤
      (common j*hiM j-k 25*g j).val := by
    apply le_trans _ (val_minus _ _)
    rw [val_times,val_times,common_value,val_k,Nat.cast_ofNat,val_g]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (high_mass hp (hi.trans_le h)) (by positivity)) le_rfl
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul hh (high_rate hp hi) (positive_rate p _).le (nonneg _))
      (fall_upper h) (exp_pos _).le (mul_nonneg (nonneg _) (nonneg _))) (by norm_num)

theorem left_identity (p : Parameters) (hw : pt i+c=pt j) :
    leftEffort p (pt i) c = (common j).val - rate p (pt i)*(2*pt j-pt i) -
      rightEffort p (pt i) c := by
  simp only [leftEffort,hw,common_value,rate]
  ring

theorem twice_sub (h : i ≤ j) : (g (2*j-i)).val=2*pt j-pt i := by
  rw [val_g,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  unfold pt; ring

theorem left_upper (hp : p.σ=5) (hi : 0 < i) (h : i ≤ j) (hw : pt i+c=pt j) (hc : 0 ≤ c) :
    leftEffort p (pt i) c ≤ (common j).val - (reward i j).val := by
  rw [left_identity p hw,reward,val_times,←twice_sub h]
  exact (sub_le_self _ (right_positive hp hc)).trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (low_rate hp hi) (nonneg _)) _)

theorem left_lower (hp : p.σ=5) (hi : 0 < i) (h : i ≤ j) (hw : pt i+c=pt j) :
    (common j).val - (payment i j).val - (charge i j).val ≤ leftEffort p (pt i) c := by
  rw [left_identity p hw,payment,val_times,←twice_sub h]
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_right (high_rate hp hi)
    (nonneg _)) _) (charge_upper hp hi h hw)

end Calc

end Wits.Gaussian.V14.Geo.OuterTrial
