/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterSelection
public import WitsBenchmark.V14SavingOuterFee
public import WitsBenchmark.V14SavingOuterCut
public import WitsBenchmark.V14SavingMillsExact
public import WitsBenchmark.V14SavingExpFull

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

def F.val (a : F) := (a.top:ℝ)/a.bot

theorem bottom_pos (a : F) : 0 < (a.bot:ℝ) := by exact_mod_cast a.pos
theorem nonneg (a : F) : 0 ≤ a.val := by unfold F.val;positivity

theorem val_frac {d : ℕ} (n : ℕ) (hd : 0 < d) :
    (frac n d).val = (n:ℝ)/d := by simp only [F.val,frac,max_eq_right (show 1 ≤ d from hd)]

theorem val_k (x : ℕ) : (k x).val = (x:ℝ) := by simp [F.val,k]
theorem val_g (x : ℕ) : (g x).val = (x:ℝ)/1000 := by
  rw [g,val_frac _ (by decide),Nat.cast_ofNat]

theorem val_plus (u v : F) : (u+v).val = u.val+v.val := by
  change (plus u v).val = _
  simp only [F.val,plus,Nat.cast_add,Nat.cast_mul]
  rw [div_add_div _ _ (bottom_pos u).ne' (bottom_pos v).ne']
  ring

theorem val_times (u v : F) : (u*v).val = u.val*v.val := by
  change (times u v).val = _
  simp only [F.val,times,Nat.cast_mul,div_mul_div_comm]

theorem val_minus (u v : F) : u.val-v.val ≤ (u-v).val := by
  change _ ≤ (minus u v).val
  unfold F.val
  rw [div_sub_div _ _ (bottom_pos u).ne' (bottom_pos v).ne']
  simp only [minus,Nat.cast_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases h : v.top*u.bot ≤ u.top*v.bot
  · rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_mul,mul_comm (v.top:ℝ)]
  have he : (u.top:ℝ)*v.bot ≤ v.top*(u.bot:ℝ) := by
    exact_mod_cast le_of_not_ge h
  exact le_trans (sub_nonpos.mpr (by linarith only [he])) (Nat.cast_nonneg _)

theorem below_val {u v : F} (h : below u v) : u.val < v.val := by
  rw [F.val,F.val,div_lt_div_iff₀ (bottom_pos u) (bottom_pos v)]
  exact_mod_cast (show u.top*v.bot < v.top*u.bot from h)

end Calc

end Wits.Gaussian.V14.Geo.OuterTrial
