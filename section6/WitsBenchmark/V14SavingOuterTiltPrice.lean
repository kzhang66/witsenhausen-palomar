/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterTilt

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


open Saving.Near

variable {c L β : ℝ}

def WeightBand (a L β : ℝ) : Prop :=
  ((a < 20) ∧ ((L=1.9 ∧ β=0.125) ∨ (L=2.7 ∧ β=0.175) ∨ (L=3.65 ∧ β=0.25))) ∨
  (20 ≤ a ∧ a < 25 ∧ L=1.9 ∧ β=0.15) ∨ (25 ≤ a ∧ L=2.5 ∧ β=0.20)

theorem tilt_test (hl : 0 ≤ L) (h₀ : 0 ≤ c+1.25-L)
    (h₁ : c+1.25 ≤ (c+1.25-L)*(1+0.8*L/32)^32) :
    c+1.25 ≤ (c+1.25-L)*exp (0.8*L) := by
  have he : (1+0.8*L/32)^32 ≤ exp (0.8*L/32)^32 :=
    pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
  rw [← exp_nat_mul,show ((32:ℕ):ℝ)*(0.8*L/32)=0.8*L by norm_num; ring] at he
  exact h₁.trans (mul_le_mul_of_nonneg_left he h₀)

theorem band_data (hw : WeightBand a L β) :
    0 < L ∧ 0 < β ∧ 0 < boundSlope a ∧
      ((a ≤ 20 ∧ β/boundSlope a+1.25 ≤
        (β/boundSlope a+1.25-L)*exp (0.8*L)) ∨ boundSlope a*L ≤ β) := by
  rcases hw with ⟨ha,h⟩|⟨ha,_,rfl,rfl⟩|⟨ha,rfl,rfl⟩
  · rw [boundSlope,if_pos ha]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      refine ⟨by norm_num,by norm_num,by norm_num,Or.inl ⟨ha.le,?_⟩⟩ <;>
        apply tilt_test <;> norm_num
  · rw [boundSlope,if_neg (not_lt.mpr ha)]
    exact ⟨by norm_num,by norm_num,by norm_num,Or.inr (by norm_num)⟩
  rw [boundSlope,if_neg (by linarith)]
  exact ⟨by norm_num,by norm_num,by norm_num,Or.inr (by norm_num)⟩

theorem band_integral (hp : p.σ=5) (hw : WeightBand a L β) :
    (∫ x in Ioc (a-L) a, (a-x-β/boundSlope a) ∂p.source) ≤ 0 := by
  obtain ⟨hl,hb,hs,hc⟩ := band_data hw
  rcases hc with ⟨ha,he⟩|hu
  · apply le_trans _ (tilt_mean hp ha (div_pos hb hs).le hl.le he)
    apply le_of_eq
    rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc,
      source,integral_gaussianReal_eq_integral_smul p.Vpos]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Ioc (a-L) a <;> simp [hx,dens,mul_comm]
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hh : L ≤ β/boundSlope a := (le_div_iff₀ hs).mpr (by linarith only [hu])
  change a-x-β/boundSlope a ≤ 0
  linarith only [hx.1,hh]


end Wits.Gaussian.V14.Geo.OuterTrial
