/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracLocationData_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Location
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

open Marked
variable {C : ℝ → ℝ} {S : Finset ℝ}

def CompleteCenters (S : Finset ℝ) (f : ℝ → ℝ) :=
  ∀ x, x ∈ S ↔ Center f x ∧ |x| ≤ 24

def Neighbors (f : ℝ → ℝ) (a z : ℝ) := Center f a ∧ Center f z ∧
  a < z ∧ ∀ x, Center f x → a < x → z ≤ x

theorem pair_retained (hS : CompleteCenters S f) (hp : Neighbors f a z)
    (ha : |a| ≤ 24) (hz : |z| ≤ 24) : Consecutive S a z :=
  ⟨(hS _).mpr ⟨hp.1,ha⟩,(hS _).mpr ⟨hp.2.1,hz⟩,hp.2.2.1,
    fun x hx => hp.2.2.2 x ((hS _).mp hx).1⟩

theorem crossing_retained (hd : PriceData S f C) (hS : CompleteCenters S f)
    (hp : Neighbors f a z) (hm : Meets a z 5.2) : Consecutive S a z := by
  obtain ⟨⟨l,hl,h1⟩,⟨r,hr,h2⟩⟩ := brackets hd
  obtain ⟨h3,h4⟩ := (hS l).mp hl
  obtain ⟨h5,h6⟩ := (hS r).mp hr
  have ha : l ≤ a := by
    by_contra! h
    linarith only [hp.2.2.2 _ h3 h,h1,hm.2]
  have hz := hp.2.2.2 _ h5 (hm.1.trans_lt h2)
  exact pair_retained hS hp
    (abs_le.mpr ⟨(abs_le.mp h4).1.trans ha,by linarith only [hm.1]⟩)
    (abs_le.mpr ⟨by linarith only [hm.2],hz.trans (abs_le.mp h6).2⟩)

theorem actual_four (hd : PriceData S f C) (hS : CompleteCenters S f)
    (hp : Neighbors f a z) (hm : Meets a z 4) :
    f a < 0.16 ∧ f z < 0.16 ∧ 6.193 < z-a ∧ z-a < 7.222 := by
  have hh : Meets a z 5.2 := ⟨by linarith only [hm.1],by linarith only [hm.2]⟩
  exact crosses_four hd.budget hm (hd.inner _ _ (crossing_retained hd hS hp hh))

theorem actual_wide (hd : PriceData S f C) (hS : CompleteCenters S f)
    (hp : Neighbors f a z) (hm : Meets a z 5.20) :
    f a < 0.16 ∧ f z < 0.16 ∧ 6.134 < z-a ∧ z-a < 7.460 :=
  crosses_extended hd.budget hm (hd.wider _ _ (crossing_retained hd hS hp (by simpa only [show (5.2:ℝ)=5.20 by norm_num] using hm)))

theorem actual_limits (hd : PriceData S f C) (hS : CompleteCenters S f)
    (ha : Center f a) : ThreeBounds f a := by
  by_cases h : |a| ≤ 24
  · exact vertex_exclusion hd.budget (hd.vertex _ ((hS _).mpr ⟨ha,h⟩))
  unfold ThreeBounds
  exact ⟨fun h1 => (h (by linarith)).elim,fun h1 => (h (by linarith)).elim,
    fun h1 => (h (by linarith)).elim⟩

end Wits.Gaussian.Local.Location
