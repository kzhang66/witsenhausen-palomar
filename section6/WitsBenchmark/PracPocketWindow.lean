/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketSplit
public import WitsBenchmark.PracWayTransport
public import Wits.BoxActual
public import Wits.RemoteReflect

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

open Central
def right (p : Parameters) (x : ℝ) := p.source.real (Ioi x)
def share (p : Parameters) (x y : ℝ) := p.source.real (Ioo x y)

theorem share_eq (p : Parameters) (h : x ≤ y) :
    share p x y = right p x-right p y := by
  rw [share,measureReal_congr Ioo_ae_eq_Ioc,← Ioi_diff_Ioi,
    measureReal_diff (Ioi_subset_Ioi h) measurableSet_Ioi]
  rfl

theorem reflect_share (p : Parameters) (x y : ℝ) :
    share p (-y) (-x) = share p x y := by
  have he : p.source.map (fun z => -z) = p.source := Remote.reflect_map _
  have hs : (fun z : ℝ => -z) ⁻¹' Ioo (-y) (-x) = Ioo x y := by
    ext z;simp [and_comm]
  rw [share,Measure.real,← he,Measure.map_apply measurable_neg measurableSet_Ioo,hs]
  rfl

theorem reflect_right (p : Parameters) (x : ℝ) :
    p.source.real (Iio x) = right p (-x) := by
  have he : p.source.map (fun z => -z) = p.source := Remote.reflect_map _
  have hs : (fun z : ℝ => -z) ⁻¹' Iio x = Ioi (-x) := by
    ext z;simp [neg_lt]
  rw [Measure.real,← he,Measure.map_apply measurable_neg measurableSet_Iio,hs]
  rfl

theorem right_eq (hp : p.σ=5) (x : ℝ) : right p x = TableBound.Q (x/5) := by
  have hs : (fun z => p.σ*z) ⁻¹' Ioi x = Ioi (x/5) := by
    ext z
    simp only [mem_preimage,mem_Ioi,hp,div_lt_iff₀ (by norm_num : (0:ℝ) < 5),mul_comm z]
  rw [right,Measure.real,← rescaled p,Measure.map_apply
    (show Measurable (fun z : ℝ => p.σ*z) by fun_prop) measurableSet_Ioi,hs]
  letI : NullSingletonClass noise := ⟨fun z => gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton z)⟩
  exact measureReal_congr Ioi_ae_eq_Ici

theorem share_shift (hp : p.σ=5) (ht : 0 ≤ t) (hx : 0 ≤ 2*x+t) (y : ℝ) :
    share p (x+t) (y+t) ≤ share p x y := by
  let f := (Ioo (x+t) (y+t)).indicator (fun _ : ℝ => (1:ℝ))
  let g := (Ioo x y).indicator (fun _ : ℝ => (1:ℝ))
  obtain ⟨hf,he⟩ := source_integral (p:=p) (F:=f)
    ((integrable_const _).indicator measurableSet_Ioo)
  obtain ⟨hg,hg'⟩ := source_integral (p:=p) (F:=g)
    ((integrable_const _).indicator measurableSet_Ioo)
  have hi : Integrable (fun z => dens p (t+z)*f (t+z)) :=
    ((measurePreserving_add_left volume t).integrable_comp hf.aestronglyMeasurable).mpr hf
  have hh : (∫ z, f z ∂p.source) ≤ ∫ z, g z ∂p.source := by
    rw [he,hg',← integral_add_left_eq_self _ t]
    apply integral_mono hi hg
    intro z
    dsimp only
    have he' : t+z ∈ Ioo (x+t) (y+t) ↔ z ∈ Ioo x y := by
      rw [add_comm t z,mem_Ioo,mem_Ioo,add_lt_add_iff_right,add_lt_add_iff_right]
    by_cases hz : z ∈ Ioo x y
    · rw [show f (t+z)=1 from indicator_of_mem (he'.mpr hz) _,
        show g z=1 from indicator_of_mem hz _,mul_one,mul_one,source_slide hp]
      exact mul_le_of_le_one_left (gaussianPDFReal_nonneg ..)
        (Real.exp_le_one_iff.mpr (by linarith only [mul_nonneg ht (show 0 ≤ 2*z+t by linarith only [hx,hz.1])]))
    rw [show f (t+z)=0 from indicator_of_notMem (mt he'.mp hz) _,
      show g z=0 from indicator_of_notMem hz _,mul_zero,mul_zero]
  unfold f g at hh
  rw [integral_indicator measurableSet_Ioo,integral_indicator measurableSet_Ioo,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hh
  exact hh

theorem slide_window (hp : p.σ=5) (ht : 0 ≤ t) (hx : 0 ≤ 2*x+t) (hy : x ≤ y) :
    share p y (y+t) ≤ share p x (x+t) := by
  have hh := share_shift hp ht hx y
  rw [share_eq _ (add_le_add hy (le_refl t)),share_eq _ hy] at hh
  rw [share_eq _ (le_add_of_nonneg_right ht),share_eq _ (le_add_of_nonneg_right ht)]
  linarith only [hh]

end Wits.Gaussian.Local.Scatter.Narrow
