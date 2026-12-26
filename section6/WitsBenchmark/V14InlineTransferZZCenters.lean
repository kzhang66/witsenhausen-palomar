/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferZZPackets

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer Local13 Debit Rows.Thirteen Rebase
namespace LiftCost

def lo (k : Fin 4) : ℤ := if k = 0 ∨ k = 3 then 44700 else 36005
def hi (k : Fin 4) : ℤ := if k = 0 ∨ k = 3 then 44750 else 36007
def oriented (k : Fin 4) (v : ℝ) := (sign (face k):ℝ)*v
def center (θ : ℝ) (k : Fin 4) := value (row k) (argument θ)
def α (k : Fin 4) : ℝ := if k = 0 ∨ k = 3 then 44.609 else 35.9
def l (k : Fin 4) : ℝ := if k = 0 ∨ k = 3 then -0.119 else -0.6
def u (k : Fin 4) : ℝ := if k = 0 ∨ k = 3 then 0.591 else 0.6
def offset (k : Fin 4) (t : ℝ → ℝ) (x : ℝ) := oriented k (t x)-α k

theorem check_centers : ∀ k,
    (100*lo k + 1)*Outer.scale ≤ 100000*sign (face k)*packed₀ (constant (row k)) ∧
    100000*sign (face k)*packed₀ (constant (row k)) ≤ (100*hi k-1)*Outer.scale := by
  decide +kernel

theorem distance (k : Fin 4) (v w : ℝ) : |oriented k v-oriented k w| = |v-w| := by
  rw [oriented,oriented,←mul_sub,abs_mul,show |(sign (face k):ℝ)| = 1 by
    cases face k <;> norm_num [sign],one_mul]

variable {c : Fin 14 → ℝ} {θ b : ℝ} {T : ℝ → ℝ}

theorem center_range (hθ : |θ-phase| ≤ 3.45e-8) (k : Fin 4) :
    oriented k (center θ k) ∈ Ioo ((lo k:ℝ)/1000) ((hi k:ℝ)/1000) := by
  have hm : |center θ k-center phase k| ≤ 1.39*|θ-phase| :=
    (Align.movement (hθ.trans (by norm_num)) 0 (row k)).2.1
  rw [←distance k] at hm
  have he : center phase k = ordinate (packed₀ (constant (row k))) := by
    unfold center value curve
    rw [show argument phase = 0 by norm_num [argument,phase],packed_value]
    simp [Outer.cheb]
  rw [he,oriented,oriented,ordinate] at hm
  unfold oriented
  have h₁ := (Int.cast_le (R:=ℝ)).mpr (check_centers k).1
  have h₂ := (Int.cast_le (R:=ℝ)).mpr (check_centers k).2
  norm_num [Outer.scale] at hm h₁ h₂
  constructor <;> linarith only [hθ,(abs_le.mp hm).1,(abs_le.mp hm).2,h₁,h₂]

theorem expanded (hθ : |θ-phase| ≤ 3.45e-8) (hc : Moved c (refcut θ))
    (hd : ∀ j, |c j-refcut θ j| ≤ 0.002) (k : Fin 4) :
    ∀ᵐ x ∂law c k, |continued θ c x-center θ k| < 0.17 := by
  have he := Local13.family (small_argument (hθ.trans (by norm_num)))
  filter_upwards [ae_cond_mem (show MeasurableSet (region c k) from measurableSet_Ioc)] with x hx
  rw [continued_eq (he.cuts _ hc) (i:=row k) hx]
  apply he.deviation
  have hl := he.lengths (row k)
  change 6.58 < refcut θ (row k).succ-refcut θ (row k).castSucc at hl
  apply le_trans _ (show 1.001 ≤ cellB.value by norm_num [cellB,Axis.value])
  apply Speed.chart_bound hl
  · exact (show refcut θ (row k).castSucc - 0.0022 ≤ c (row k).castSucc by
      linarith only [(abs_le.mp (hd (row k).castSucc)).1]).trans hx.1.le
  exact hx.2.trans (by linarith only [(abs_le.mp (hd (row k).succ)).2])

theorem range_reference (hθ : |θ-phase| ≤ 3.45e-8) (hc : Moved c (refcut θ))
    (hd : ∀ j, |c j-refcut θ j| ≤ 0.002) (k : Fin 4) :
    ∀ᵐ x ∂law c k, offset k (continuationAt k) x ∈ Icc (l k) (u k) := by
  have hm := center_range hθ k
  filter_upwards [uniform_cell hθ hc hd k,expanded hθ hc hd k] with x hx hh
  have he : |oriented k (continuationAt k x)-oriented k (center θ k)| ≤ 0.170001 := by
    rw [distance]
    linarith only [hx,hh,abs_sub_le (continuationAt k x) (continued θ c x) (center θ k),
      abs_sub_comm (continuationAt k x) (continued θ c x)]
  unfold offset
  by_cases h : k = 0 ∨ k = 3 <;>
    norm_num [mem_Ioo,mem_Icc,lo,hi,l,u,α,h] at hm ⊢ <;>
    constructor <;> linarith only [hm.1,hm.2,(abs_le.mp he).1,(abs_le.mp he).2]
end LiftCost
end Wits.Gaussian.V14.InlineTransfer
