/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracAcross_M
public import Wits.WideCell
public import Wits.RmsCalc

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

def uniform : Measure ℝ := volume.restrict (Ico 0 1)
instance uniform_one : IsProbabilityMeasure uniform :=
  ⟨by simp [uniform,Real.volume_Ico]⟩

def knot (x t : ℝ) := (⌊x+t⌋:ℝ)
def err (x t : ℝ) := knot x t - x
def wave (x t : ℝ) := 1/2-Int.fract (x+t)
def charge (x : ℝ) := Int.fract x*(1-Int.fract x)

theorem split_knot (x : ℝ) (f : ℝ → ℝ) :
    Integrable (fun t => f (knot x t)) uniform ∧
    (∫ t, f (knot x t) ∂uniform) =
      (1-Int.fract x)*f ⌊x⌋+Int.fract x*f (⌊x⌋+1) := by
  let b := 1-Int.fract x
  have hb : 0 ≤ b := sub_nonneg.mpr (Int.fract_lt_one x).le
  have hh : b ≤ 1 := sub_le_self _ (Int.fract_nonneg x)
  have hd : Disjoint (Ico 0 b) (Ico b 1) :=
    disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.1 h1.2
  have h1 : EqOn (fun t => f (knot x t)) (fun _ => f ⌊x⌋) (Ico 0 b) := by
    intro t ht
    have he : ⌊x+t⌋ = ⌊x⌋ := by
      apply Int.floor_eq_iff.mpr
      unfold b Int.fract at ht
      exact ⟨by linarith [ht.1,Int.floor_le x],by linarith [ht.2]⟩
    simp [knot,he]
  have h2 : EqOn (fun t => f (knot x t)) (fun _ => f (⌊x⌋+1)) (Ico b 1) := by
    intro t ht
    have he : ⌊x+t⌋ = ⌊x⌋+1 := by
      apply Int.floor_eq_iff.mpr
      unfold b Int.fract at ht
      push_cast
      exact ⟨by linarith [ht.1],by linarith [ht.2,Int.lt_floor_add_one x]⟩
    simp [knot,he]
  have hc1 : IntegrableOn (fun _ => f ⌊x⌋) (Ico 0 b) volume := integrableOn_const (ne_of_lt (measure_Ico_lt_top))
  have hc2 : IntegrableOn (fun _ => f (⌊x⌋+1)) (Ico b 1) volume := integrableOn_const (ne_of_lt (measure_Ico_lt_top))
  have h3 := hc1.congr_fun h1.symm measurableSet_Ico
  have h4 := hc2.congr_fun h2.symm measurableSet_Ico
  rw [uniform,← Ico_union_Ico_eq_Ico hb hh]
  refine ⟨h3.union h4,?_⟩
  rw [setIntegral_union hd measurableSet_Ico h3 h4,setIntegral_congr_fun measurableSet_Ico h1,
    setIntegral_congr_fun measurableSet_Ico h2,setIntegral_const,setIntegral_const,
    Real.volume_real_Ico_of_le hb,Real.volume_real_Ico_of_le hh,smul_eq_mul,smul_eq_mul]
  unfold b;ring

theorem err_mean (x : ℝ) :
    Integrable (err x) uniform ∧ (∫ t, err x t ∂uniform) = 0 := by
  obtain ⟨hi,he⟩ := split_knot x (fun z => z-x)
  refine ⟨hi,he.trans ?_⟩
  unfold Int.fract;ring

theorem err_variance (x : ℝ) :
    Integrable (fun t => err x t^2) uniform ∧
    (∫ t, err x t^2 ∂uniform) = charge x ∧ charge x ≤ 1/4 := by
  obtain ⟨hi,he⟩ := split_knot x (fun z => (z-x)^2)
  refine ⟨hi,he.trans ?_,?_⟩
  · unfold charge Int.fract;ring
  unfold charge;linarith [sq_nonneg (Int.fract x-1/2)]

theorem wave_err (x t : ℝ) : wave x t = err x t+1/2-t := by
  unfold wave err knot Int.fract;ring

end Wits.Gaussian.Local.Sites
