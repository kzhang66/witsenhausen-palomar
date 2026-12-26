/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketFrame
public import WitsBenchmark.PracPocketCost520
public import WitsBenchmark.PracPocketCost500
public import WitsBenchmark.PracPocketCost450
public import WitsBenchmark.PracPocketCost360
public import WitsBenchmark.PracPocketCost250
public import WitsBenchmark.PracPocketCost200
public import WitsBenchmark.PracPocketCost180
public import WitsBenchmark.PracPocketCost173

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

variable {S : Set ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem constrain (hf : Frame μ S a) (h : ∀ e d, Run μ S a e d → w < d → False) :
    Radius S a w := by
  intro v hv
  obtain ⟨e,he⟩ := orient hf hv
  exact le_of_not_gt (h e _ he)

theorem uniform (hf : Frame μ S a) (hw : Radius S a w) (hg : Estimate w w k)
    (hy : 0 < y) (hp : 0 < k+0.04) (hc : 0.04*4.15 ≤ (k+0.04)*y) :
    Radius S a y := by
  refine constrain hf (fun e d h hd => ?_)
  have hd' : 0 < d := hy.trans hd
  have hu : d ≤ w := by
    have hm := hw _ (h.inside d (right_mem_Icc.mpr hd'.le))
    rw [add_sub_cancel_left,abs_mul,h.dir,one_mul,abs_of_pos hd'] at hm
    exact hm
  have hh := h.improve hw hg (le_refl 0) (le_refl d) hd' hu
  linarith only [hh,h.start,h.stop,mul_lt_mul_of_pos_left hd hp,hc]

theorem first (hf : Frame μ S a) : Radius S a 0.500 := by
  have hw : Radius S a 0.520 := fun _ hv => by linarith only [(hf.points _ hv).1]
  refine constrain hf (fun e d h hd => ?_)
  have h1 := h.improve hw estimate520_130 (le_refl 0) (r:=0.130)
    (by linarith only [hd]) (by norm_num) le_rfl
  have h2 := h.improve hw estimate520_260 (l:=0.130) (r:=0.260)
    (by norm_num) (by linarith only [hd]) (by norm_num) le_rfl
  have h3 := h.basic (l:=0.260) (by norm_num) (by linarith only [hd])
  linarith only [h1,h2,h3,h.start,h.stop,hd]

theorem second (hf : Frame μ S a) : Radius S a 0.450 := by
  have hw := first hf
  refine constrain hf (fun e d h hd => ?_)
  have h1 := h.improve hw estimate500_125 (le_refl 0) (r:=0.125)
    (by linarith only [hd]) (by norm_num) le_rfl
  have h2 := h.improve hw estimate500_250 (l:=0.125) (r:=0.250)
    (by norm_num) (by linarith only [hd]) (by norm_num) le_rfl
  have h3 := h.improve hw estimate500_375 (l:=0.250) (r:=0.375)
    (by norm_num) (by linarith only [hd]) (by norm_num) le_rfl
  have h4 := h.basic (l:=0.375) (by norm_num) (by linarith only [hd])
  linarith only [h1,h2,h3,h4,h.start,h.stop,hd]

theorem third (hf : Frame μ S a) : Radius S a 0.360 := by
  have hw := second hf
  refine constrain hf (fun e d h hd => ?_)
  have hu : d ≤ 0.450 := by
    have hm := hw _ (h.inside d (right_mem_Icc.mpr (by linarith only [hd])))
    rw [add_sub_cancel_left,abs_mul,h.dir,one_mul,abs_of_pos (by linarith only [hd] : 0 < d)] at hm
    exact hm
  have h1 := h.improve hw estimate450_225 (le_refl 0) (r:=0.225)
    (by linarith only [hd]) (by norm_num) le_rfl
  have h2 := h.improve hw estimate450_450 (l:=0.225) (r:=d)
    (by norm_num) le_rfl (by linarith only [hd]) hu
  linarith only [h1,h2,h.start,h.stop,hd]

theorem refined (hf : Frame μ S a) (hv : v ∈ S) :
    |v-a| ≤ 0.173 ∧ 0.930112 ≤ deriv (deriv (R (post μ))) v/2 := by
  have h1 : Radius S a 0.250 := uniform hf (third hf) estimate360_360 (by norm_num)
    (by norm_num) (by norm_num)
  have h2 : Radius S a 0.200 := uniform hf h1 estimate250_250 (by norm_num)
    (by norm_num) (by norm_num)
  have h3 : Radius S a 0.180 := uniform hf h2 estimate200_200 (by norm_num)
    (by norm_num) (by norm_num)
  have h4 : Radius S a 0.173 := uniform hf h3 estimate180_180 (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨h4 v hv,sharpen hf.cloud h4 estimate173_173 hv (h4 v hv)⟩

end Wits.Gaussian.Local.Scatter.Narrow
