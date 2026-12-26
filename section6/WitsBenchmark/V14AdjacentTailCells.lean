/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14AdjacentTailData
public import WitsBenchmark.V14OuterExcess
public import WitsBenchmark.V14AdjacentTrace_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Geo

def ratio (p : Parameters) (a L q : ℝ) := tail p (a+q)/tail p (a-L)

theorem ratio_weakens (hp : p.σ=5) (ha : b ≤ a) (hL : ℓ ≤ L) (hq : s ≤ q)
    (hs : 0 ≤ ℓ+s) :
    ratio p a L q ≤ ratio p b ℓ s := by
  have h1 : tail p (a+q) ≤ tail p (a+s) :=
    measureReal_mono (Ioi_subset_Ioi (by linarith))
  have h2 : tail p (a-ℓ) ≤ tail p (a-L) :=
    measureReal_mono (Ioi_subset_Ioi (by linarith))
  have h3 := excess_order hp (show b-ℓ ≤ a-ℓ by linarith) hs
  rw [show b-ℓ+(ℓ+s)=b+s by ring,show a-ℓ+(ℓ+s)=a+s by ring] at h3
  exact (div_le_div₀ (tpos p _).le h1 (tpos p _) h2).trans h3

theorem fractions (hp : p.σ=5) (hL : 1.9 ≤ L) (hq : 2.3 ≤ q) :
    (10 ≤ a → 0.865 ≤ 1-ratio p a L q) ∧ (13 ≤ a → 0.914 ≤ 1-ratio p a L q) ∧
    (20 ≤ a → 0.971 ≤ 1-ratio p a L q) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have hh := ratio_weakens hp h hL hq (by norm_num)
    have he : ratio p 10 1.9 2.3 < 0.135 := by
      unfold ratio
      convert ratio_data0 hp using 1;norm_num
    linarith
  · have hh := ratio_weakens hp h hL hq (by norm_num)
    have he : ratio p 13 1.9 2.3 < 0.086 := by
      unfold ratio
      convert ratio_data1 hp using 1;norm_num
    linarith
  have hh := ratio_weakens hp h hL hq (by norm_num)
  have he : ratio p 20 1.9 2.3 < 0.029 := by
      unfold ratio
      convert ratio_data2 hp using 1;norm_num
  linarith

theorem later_ratios (hp : p.σ=5) (hq : 2.3 ≤ q) :
    (10 ≤ a → 1.9 ≤ L → ratio p a L q < 0.135) ∧
    (10 ≤ a → 2.8 ≤ L → ratio p a L q < 0.098) ∧
    (10 ≤ a → 3.5 ≤ L → ratio p a L q < 0.075) ∧
    (10 ≤ a → 4 ≤ L → ratio p a L q < 0.065) ∧
    (20 ≤ a → 1.9 ≤ L → ratio p a L q < 0.029) ∧
    (20 ≤ a → 4.8 ≤ L → ratio p a L q < 0.004) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro h hl <;>
    refine (ratio_weakens hp h hl hq (by norm_num)).trans_lt ?_ <;>
    unfold ratio
  · convert ratio_data0 hp using 1;norm_num
  · convert ratio_data4 hp using 1;norm_num
  · convert ratio_data5 hp using 1;norm_num
  · convert ratio_data6 hp using 1;norm_num
  · convert ratio_data2 hp using 1;norm_num
  convert ratio_data7 hp using 1;norm_num

theorem first_ratio (hp : p.σ=5) (ha : 4 ≤ a) (hL : 2.5 ≤ L) (hq : 2.15 ≤ q) :
    tail p (a+q)/p.source.real (Ioc (a-L) (a+q)) < 0.405 := by
  have hh := ratio_weakens hp ha hL hq (by norm_num)
  have h : ratio p 4 2.5 2.15 < 405/1405 := by
    convert ratio_data3 hp using 1
    unfold ratio
    norm_num
  have h1 := hh.trans_lt h
  have hn := Outer.interval_mass_pos p (show a-L < a+q by linarith)
  rw [ratio,div_lt_iff₀ (tpos p _)] at h1
  rw [div_lt_iff₀ hn,span p (by linarith)]
  linarith only [h1]

theorem first_mass (hp : p.σ=5) (ha : a ∈ Icc 4 11.4) (hL : 2.5 ≤ L) (hq : 2.15 ≤ q) :
    0.034 < p.source.real (Ioc (a-L) (a+q)) := by
  have h : tail p 8.9-tail p 13.55 ≤ tail p (a-2.5)-tail p (a+2.15) := by
    rw [← span p (by norm_num : (8.9:ℝ) ≤ 13.55),← span p (by linarith : a-2.5 ≤ a+2.15),
      show (8.9:ℝ) = 11.4+ -2.5 by norm_num,show (13.55:ℝ)=11.4+2.15 by norm_num,
      sub_eq_add_neg a,Geo.bslide,Geo.bslide]
    apply setIntegral_mono_on (density_int p _).integrableOn (density_int p _).integrableOn
      measurableSet_Ioc
    intro x hx
    exact Geo.decreasing hp (by linarith [ha.1,hx.1]) (by linarith [ha.2])
  rw [span p (by linarith)]
  exact ((mass_data hp).trans_le h).trans_le (sub_le_sub
    (measureReal_mono (Ioi_subset_Ioi (by linarith)))
    (measureReal_mono (Ioi_subset_Ioi (by linarith))))
end Wits.Gaussian.V14.Adjacent
