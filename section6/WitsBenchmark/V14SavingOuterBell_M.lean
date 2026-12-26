/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14SavingOuterMills

@[expose] public section

/-! ### V14SavingOuterBell -/
section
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

variable {i m n : ℕ}

theorem small_normal : unitFactor ≤ 0.399 := by
  have hu := TableBound.normal_box.2
  norm_num only [TableBound.prec,TableBound.cHigh] at hu
  linarith

theorem tick_value (m : ℕ) : pt (tick m) = obs m := by
  simp only [pt,tick,obs,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem delta_val {i j : ℕ} (h : j ≤ i) : pt (i-j) = pt i-pt j := by
  rw [pt,Nat.cast_sub h,sub_div];rfl

theorem sum_val (i j : ℕ) : pt (i+j) = pt i+pt j := by
  rw [pt,Nat.cast_add,add_div];rfl

theorem bell_val (i : ℕ) : bell (pt i) ≤ (density i).val := by
  rw [density,val_times,val_g,val_frac _ (by decide),
    bell,normalize,W,zero_sub,neg_sq]
  have hh := (exp_bounds (i*i)).2
  refine mul_le_mul ?_ ?_ (exp_pos _).le (by positivity)
  · norm_num at *
    linarith only [small_normal]
  rw [Nat.cast_mul,show -((i:ℝ)*i)/2000000 = -(pt i)^2/2 by unfold pt;ring] at hh
  exact hh

theorem tail_price (hi : 0 < i) : capTail (pt i) ≤ (tailPrice i).val := by
  rw [tailPrice,val_times,val_plus,val_g,val_frac _ hi,capTail]
  have he : 0.01+1/pt i = ((10:ℕ):ℝ)/1000+((1000:ℕ):ℝ)/i := by
    unfold pt
    norm_num
  rw [he]
  exact mul_le_mul_of_nonneg_left (bell_val i) (by positivity)

theorem side_price (hi : 0 < i) : debit (pt i) ≤ (side i).val := by
  rw [side,val_times,val_plus,val_plus,
    val_frac _ hi,val_frac _ (Nat.mul_pos hi hi),val_frac _ (Nat.mul_pos (Nat.mul_pos hi hi) hi),
    debit]
  apply mul_le_mul (bell_val i) _ _ (nonneg _)
  · apply le_of_eq
    simp only [pt,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  unfold pt
  positivity

end Calc

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/-! ### V14SavingOuterExponents -/
section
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

variable {i j : ℕ}

def difference (i j : ℕ) := ((pt j)^2 - (pt i)^2)/50

theorem jump_grid (h : i ≤ j) :
    (jump i j:ℝ)/2000000 ≤ difference i j ∧
    difference i j ≤ ((jump i j:ℝ)+1)/2000000 := by
  have hm := Nat.mul_le_mul h h
  have hl : (jump i j:ℝ)*25 ≤ ((j*j-i*i:ℕ):ℝ) := by
    exact_mod_cast (Nat.div_mul_le_self (j*j-i*i) 25)
  have hh : ((j*j-i*i:ℕ):ℝ) ≤ 25*((jump i j:ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ (j*j-i*i) (by decide : 0<25)).le
  rw [Nat.cast_sub hm,Nat.cast_mul,Nat.cast_mul] at hl hh
  unfold difference pt
  constructor <;> linarith only [hl,hh]

theorem fall_upper (h : i ≤ j) : exp (-difference i j) ≤ (fall i j).val := by
  rw [fall,val_frac _ (by decide)]
  apply le_trans _ (exp_bounds _).2
  exact exp_le_exp.mpr (by linarith only [(jump_grid h).1])

theorem rise_upper (h : i ≤ j) (he : 0 < loE (jump i j+1)) :
    exp (difference i j) ≤ (rise i j).val := by
  have hh : (loE (jump i j+1):ℝ)/Acc.Q ≤ exp (-difference i j) := by
    apply (exp_bounds _).1.trans
    apply exp_le_exp.mpr
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [(jump_grid h).2]
  rw [exp_neg,← one_div,div_le_div_iff₀ qpos (exp_pos _),one_mul] at hh
  rw [rise,val_frac _ he,le_div_iff₀ (by exact_mod_cast he),mul_comm]
  exact hh

theorem source_change (hp : p.σ=5) (i j : ℕ) :
    dens p (pt j) = dens p (pt i)*exp (-difference i j) := by
  rw [Numbers.source_density hp,Numbers.source_density hp,
    show -difference i j=(pt i)^2/50-(pt j)^2/50 by unfold difference;ring,
    exp_sub]
  field_simp

theorem ratio_eq (hp : p.σ=5) (i j : ℕ) :
    tail p (pt i)/tail p (pt j) =
    mass p (pt i)*rate p (pt j)*exp (difference i j)*(1/25) := by
  rw [rate,mass,source_change hp i j,exp_neg]
  have hd := density_pos p (pt i)
  have ht := tpos p (pt j)
  field_simp

theorem ratio_bound (hp : p.σ=5) (hi : 0 < i) (h : i ≤ j) (he : 0 < loE (jump i j+1)) :
    tail p (pt i)/tail p (pt j) ≤ (ratio i j).val := by
  rw [ratio_eq hp,ratio,val_times,val_times,val_times,val_frac _ (by decide),Nat.cast_one,
    Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul (high_mass hp hi) (high_rate hp (hi.trans_le h))
      (positive_rate p _).le (nonneg _)) (rise_upper h he) (exp_pos _).le
      (mul_nonneg (nonneg _) (nonneg _))) (by norm_num)

end Calc

end Wits.Gaussian.V14.Geo.OuterTrial
end
end
