/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreDyadic
public import Wits.Certificates
public import Wits.TracePosterior

@[expose] public section

open Set MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Grid
open Packet
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000
variable {L U j m : ℕ} {v z : ℝ}

def side (j : ℕ) := -(j:ℝ)/20
def slab (j : ℕ) := Ioc (side (j+1)) (side j)
def level (L U m j : ℕ) : ℝ := (amp L U m j:ℝ)/10000
def span (U : ℕ) := (U:ℝ)/100-44.49

theorem edges (hz : z ∈ slab j) : -((j:ℝ)+1)/20 ≤ z ∧ z ≤ -(j:ℝ)/20 := by
  simpa only [slab,mem_Ioc,side,Nat.cast_add,Nat.cast_one] using And.intro hz.1.le hz.2

theorem likelihood (hu : 5150 ≤ U) (hj : j ≤ 69) (hz : z ∈ slab j) :
    (odds U m j:ℝ)/unit ≤ Real.exp (-span U*(span U/2+z))*m := by
  rw [odds,Nat.cast_mul,mul_div_assoc,mul_comm (m:ℝ)]
  refine mul_le_mul_of_nonneg_right ((exp_floor _).trans (Real.exp_le_exp.mpr ?_)) (by positivity)
  rw [Nat.cast_mul,Nat.cast_sub (show 10*j ≤ U-4449 by omega),
    Nat.cast_sub (show 4449 ≤ U by omega)]
  push_cast
  have hh : (5150:ℝ) ≤ U := by exact_mod_cast hu
  unfold span
  linarith only [mul_nonneg (show 0 ≤ (U:ℝ)-4449 by linarith only [hh])
    (sub_nonneg.mpr (edges hz).2)]

theorem density (hz : z ∈ slab j) :
    0.3989*((down 16 (25*(j+1)^2):ℝ)/unit) ≤ φ 0 z := by
  rw [φ,normalize,W,zero_sub,neg_sq]
  have hc : (0.3989:ℝ) ≤ unitFactor := by
    simpa only [unitFactor,one_div] using Cert.normalizer.le
  refine mul_le_mul hc ((exp_floor _).trans (Real.exp_le_exp.mpr ?_)) (by positivity)
    ((by norm_num : (0:ℝ) ≤ 0.3989).trans hc)
  push_cast
  have hp : 0 ≤ (j:ℝ) := by positivity
  linarith only [mul_nonneg (sub_nonneg.mpr (edges hz).1)
    (show 0 ≤ ((j:ℝ)+1)/20-z by linarith only [(edges hz).2,hp])]

theorem level_bounds (hl : 4516 ≤ L) (hv : (L:ℝ) ≤ 100*v) (hu : 5150 ≤ U)
    (hj : j ≤ 69) (hz : z ∈ slab j) (ha : 200000 ≤ j*amp L U m j) :
    1 ≤ -z*level L U m j ∧ level L U m j ≤ v-45.16 ∧
    level L U m j ≤ (v-45.16-level L U m j)*Real.exp (-span U*(span U/2+z))*m := by
  have hb : (200000:ℝ) ≤ (j:ℝ)*amp L U m j := by exact_mod_cast ha
  have h₀ : 1 ≤ -z*level L U m j := by
    unfold level
    linarith only [hb,mul_le_mul_of_nonneg_right (edges hz).2
      (Nat.cast_nonneg (α:=ℝ) (amp L U m j))]
  have hw : 0 < level L U m j := by
    have hp : 0 < amp L U m j := Nat.pos_of_ne_zero (fun hh => by rw [hh,mul_zero] at ha;omega)
    unfold level; positivity
  have h := floor_le ((L-4516)*100*odds U m j) (unit+odds U m j)
  change (amp L U m j:ℝ) * ((unit+odds U m j:ℕ):ℝ) ≤ (((L-4516)*100*odds U m j:ℕ):ℝ) at h
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hl] at h
  push_cast at h
  have h₁ : level L U m j*unit ≤ (v-45.16-level L U m j)*odds U m j := by
    unfold level
    linarith only [h,mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) (odds U m j))]
  have h₂ : 0 ≤ v-45.16-level L U m j := by
    by_contra! hh
    exact (not_le_of_gt (mul_pos hw unit_pos)) (h₁.trans
      (mul_nonpos_of_nonpos_of_nonneg hh.le (by positivity)))
  refine ⟨h₀,sub_nonneg.mp h₂,?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (likelihood (m:=m) hu hj hz) h₂)
  rwa [←mul_div_assoc,le_div_iff₀ unit_pos]

end Wits.Gaussian.V14.Inward.Reach.Grid
