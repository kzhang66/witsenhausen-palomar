/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Real

@[expose] public section

/-! Claim E.18. The arc and the wide tables satisfy the finite certificate. Hence
their complex posterior, force and omitted observations are controlled on boxes of
complex phases which contain the panel ellipses. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 20000
open Bernstein.Tables

def arcTrial : Trial 11 :=
  ⟨Outer.Arc.cuts,Outer.Arc.cells,2/pin,1317849849407312664000,1317849849407312664000⟩
def wideTrial : Trial 12 :=
  ⟨Outer.Wide13.cuts,Outer.Wide13.cells,6.25,0,128000000000000000000⟩

theorem arc_family (x : ℝ) : arcTrial.family x = arcFamily x := by
  have h : Outer.ordinate 1317849849407312664000 = pin/2 := by
    norm_num [Outer.ordinate,Outer.scale,pin]
  change (⟨x,2/pin,Outer.ordinate 1317849849407312664000+x*Outer.ordinate 1317849849407312664000,
    Outer.Arc.cuts,Outer.Arc.cells⟩ : Family 12) = _
  rw [h,arcFamily]
  congr 1
  ring

theorem wide_family (x : ℝ) : wideTrial.family x = wideFamily x := by
  have h : Outer.ordinate 128000000000000000000 = 0.16 := by
    norm_num [Outer.ordinate,Outer.scale]
  change (⟨x,6.25,Outer.ordinate 0+x*Outer.ordinate 128000000000000000000,
    Outer.Wide13.cuts,Outer.Wide13.cells⟩ : Family 13) = _
  rw [h,ordinate_zero,wideFamily]
  congr 1
  ring

theorem arc_check : arcTrial.check 107 (3328*10^25) (536*10^24) (24*10^26) (1792*10^24) = true := by
  decide +kernel
theorem wide_check : wideTrial.check 122 (3648*10^25) (552*10^23) (24*10^25) (184*10^24) = true := by
  decide +kernel

theorem grain_value : (grain:ℝ) = 8*10^26 := by norm_num [grain,Outer.scale]

theorem arc_scale : Scale arcTrial 107 (3328*10^25) (536*10^24) (24*10^26) (1792*10^24)
    1.06 0.0445 56 where
  size := by norm_num
  phase := by norm_num
  high := by norm_num
  low := le_rfl
  edge := by rw [grain_value]; norm_num
  imag := by rw [grain_value]; norm_num
  near := by rw [grain_value]; norm_num
  cut := by rw [grain_value]; norm_num
  along := by
    rw [grain_value]
    change |2/pin| * _ ≤ _
    norm_num [pin,abs_of_pos]
  speed := by
    rw [grain_value]
    change |2/pin| * _ ≤ _
    norm_num [pin,abs_of_pos]
  shift := by
    change |Outer.ordinate 1317849849407312664000|+_*|Outer.ordinate 1317849849407312664000| ≤ _
    norm_num [Outer.ordinate,Outer.scale,abs_of_pos]

theorem wide_scale : Scale wideTrial 122 (3648*10^25) (552*10^23) (24*10^25) (184*10^24)
    1.134 0.43 60 where
  size := by norm_num
  phase := by norm_num
  high := le_rfl
  low := by norm_num
  edge := by rw [grain_value]; norm_num
  imag := by rw [grain_value]; norm_num
  near := by rw [grain_value]; norm_num
  cut := by rw [grain_value]; norm_num
  along := by
    rw [grain_value]
    change |(6.25:ℝ)| * _ ≤ _
    norm_num [abs_of_pos]
  speed := by
    rw [grain_value]
    change |(6.25:ℝ)| * _ ≤ _
    norm_num [abs_of_pos]
  shift := by
    change |Outer.ordinate 0|+_*|Outer.ordinate 128000000000000000000| ≤ _
    norm_num [Outer.ordinate,Outer.scale,abs_of_pos]

/-- One cell retains every observation near its signal. -/
theorem Trial.cover_cell {m : ℕ} {t : Trial m} {A E K L V : ℕ} {p q B : ℝ}
    (h : t.check A E K L V = true) (hs : Scale t A E K L V p q B) (i : Fin (m+1)) (c : ℤ) (e : ℕ)
    (hc : centre t.a (t.cells i) = c)
    (he : wide Mark.t₀ A (fun _ => 1) 0 (centered t.b (t.cells i)) ≤ e) {y : ℝ}
    (hy : |y-(c:ℝ)/(8*10^20)|+(e:ℝ)/(8*10^26) ≤ 17) :
    ∃ i, ∀ x ∈ box p q, ∀ z ∈ Icc (-1:ℝ) 1, |y-(t.shape.signal i x z).re| ≤ 17 := by
  refine ⟨i,fun x hx z hz => ?_⟩
  have h₁ := Trial.signal_near h hs i hx hz he
  rw [hc,grain_value] at h₁
  have h₂ : Outer.ordinate c = (c:ℝ)/(8*10^20) := by
    rw [Outer.ordinate]; norm_num [Outer.scale]
  rw [h₂] at h₁
  rw [abs_sub_comm] at h₁
  exact (abs_sub_le y ((c:ℝ)/(8*10^20)) _).trans ((add_le_add le_rfl h₁).trans hy)

theorem arc_cover (y : ℝ) (hy : |y| ≤ 56+1/20) : ∃ i, ∀ x ∈ box 1.06 0.0445,
    ∀ z ∈ Icc (-1:ℝ) 1, |y-(arcTrial.shape.signal i x z).re| ≤ 17 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  rcases le_or_gt y (-25) with h₁|h₁
  · refine Trial.cover_cell arc_check arc_scale 0 (-31842485678046014391200) (577018*10^21)
      (by decide +kernel) (by decide +kernel) ?_
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> norm_num <;> linarith only [hl,h₁]
  rcases le_or_gt y 5 with h₂|h₂
  · refine Trial.cover_cell arc_check arc_scale 4 (-7905086479674484227200) (125000*10^21)
      (by decide +kernel) (by decide +kernel) ?_
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> norm_num <;> linarith only [h₁,h₂]
  rcases le_or_gt y 30 with h₃|h₃
  · refine Trial.cover_cell arc_check arc_scale 8 (13552260684002591711200) (239000*10^21)
      (by decide +kernel) (by decide +kernel) ?_
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> norm_num <;> linarith only [h₂,h₃]
  refine Trial.cover_cell arc_check arc_scale 11 (32639211545907532872800) (590000*10^21)
    (by decide +kernel) (by decide +kernel) ?_
  rw [←le_sub_iff_add_le,abs_le]
  constructor <;> norm_num <;> linarith only [h₃,hu]

theorem wide_cover (y : ℝ) (hy : |y| ≤ 60+1/20) : ∃ i, ∀ x ∈ box 1.134 0.43,
    ∀ z ∈ Icc (-1:ℝ) 1, |y-(wideTrial.shape.signal i x z).re| ≤ 17 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  rcases le_or_gt y (-29) with h₁|h₁
  · refine Trial.cover_cell wide_check wide_scale 0 (-35780230797076202822400) (170000*10^21)
      (by decide +kernel) (by decide +kernel) ?_
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> norm_num <;> linarith only [hl,h₁]
  rcases le_or_gt y 0 with h₂|h₂
  · refine Trial.cover_cell wide_check wide_scale 4 (-10649989170003351249600) (102000*10^21)
      (by decide +kernel) (by decide +kernel) ?_
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> norm_num <;> linarith only [h₁,h₂]
  rcases le_or_gt y 29 with h₃|h₃
  · refine Trial.cover_cell wide_check wide_scale 8 (10649969728927133676000) (102000*10^21)
      (by decide +kernel) (by decide +kernel) ?_
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> norm_num <;> linarith only [h₂,h₃]
  refine Trial.cover_cell wide_check wide_scale 12 (35780205632840495464000) (170000*10^21)
    (by decide +kernel) (by decide +kernel) ?_
  rw [←le_sub_iff_add_le,abs_le]
  constructor <;> norm_num <;> linarith only [h₃,hu]

theorem arc_good : arcTrial.shape.Good (box 1.06 0.0445) 56 :=
  Trial.good arc_check arc_scale arc_cover
theorem wide_good : wideTrial.shape.Good (box 1.134 0.43) 60 :=
  Trial.good wide_check wide_scale wide_cover
theorem arc_inner : arc_good.Inner {x | |x| < 1.05} :=
  Trial.inner arc_check arc_scale arc_good (by norm_num) (by norm_num)
theorem wide_inner : wide_good.Inner {x | |x| < 1.13} :=
  Trial.inner wide_check wide_scale wide_good (by norm_num) (by norm_num)

/-- Full and truncated real force on the arc: size and derivative of the difference. -/
theorem arc_omitted {x : ℝ} (hx : |x| < 1.05) :
    ‖((arcFamily x).continuousForce:ℂ)-arcTrial.shape.force 56 x‖ ≤ 1e-32 ∧
      ∃ e : ℂ, ‖e‖ ≤ 1e-32 ∧ HasDerivAt
        (fun t : ℝ => ((arcFamily t).continuousForce:ℂ)-arcTrial.shape.force 56 t) e x := by
  have hf {t : ℝ} (ht : |t| < 1.05) : arcTrial.shape.full t = ((arcFamily t).continuousForce:ℂ) := by
    rw [←arc_family]; exact arcTrial.full_real arc_inner ht
  obtain ⟨h₁,e,he,hd⟩ := arc_inner.omitted (x := x) hx
  rw [hf hx] at h₁
  refine ⟨h₁,e,he,hd.congr_of_eventuallyEq ?_⟩
  exact eventually_of_mem (arc_inner.isOpen.mem_nhds hx) fun t ht => by
    simp only; rw [hf ht]

theorem wide_omitted {x : ℝ} (hx : |x| < 1.13) :
    ‖((wideFamily x).continuousForce:ℂ)-wideTrial.shape.force 60 x‖ ≤ 1e-32 ∧
      ∃ e : ℂ, ‖e‖ ≤ 1e-32 ∧ HasDerivAt
        (fun t : ℝ => ((wideFamily t).continuousForce:ℂ)-wideTrial.shape.force 60 t) e x := by
  have hf {t : ℝ} (ht : |t| < 1.13) :
      wideTrial.shape.full t = ((wideFamily t).continuousForce:ℂ) := by
    rw [←wide_family]; exact wideTrial.full_real wide_inner ht
  obtain ⟨h₁,e,he,hd⟩ := wide_inner.omitted (x := x) hx
  rw [hf hx] at h₁
  refine ⟨h₁,e,he,hd.congr_of_eventuallyEq ?_⟩
  exact eventually_of_mem (wide_inner.isOpen.mem_nhds hx) fun t ht => by
    simp only; rw [hf ht]

end Wits.Gaussian.V14.Interpolation.Extension
