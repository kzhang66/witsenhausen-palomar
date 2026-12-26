/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Binary
public import WitsBenchmark.V14NewRapidRows60Gain

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Support
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price.Acc Saving.Hard.Price.Acc.Rows60Binary
set_option maxHeartbeats 35000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {i j l r w g : ℕ} {V W d a x : ℝ}

def Credit (V : ℝ) (j : ℕ) : Prop :=
  ∃ t > 0, 0.245 - 0.046 * step j - 0.0000001 ≤
    ((step j)^2 * shortSum (step (j+1)) t - V) / t

theorem window (hl : l ≤ j) (hr : j ≤ r) (hv : V ≤ W)
    (hw : 0 < w)
    (hg : blockTotal (termRange (5*(l+1)) (5*(r+1)) w 850 12) 185 = g)
    (hx : (0.245-0.046*step l) * payment w + W ≤
       (step l)^2 * (12 * readQ g / 250)) : Credit V j := by
  have hw' : 0 < payment w := by unfold payment; positivity
  have h₁ : ((5*(l+1):ℕ):ℝ)/500 ≤ step (j+1) := by
    unfold step
    push_cast
    linarith only [show (l:ℝ) ≤ j by exact_mod_cast hl]
  have h₂ : step (j+1) ≤ ((5*(r+1):ℕ):ℝ)/500 := by
    unfold step
    push_cast
    linarith only [show (j:ℝ) ≤ r by exact_mod_cast hr]
  have ha : step l ≤ step j := by unfold step; gcongr
  have hh := mul_le_mul (pow_le_pow_left₀ (by unfold step; positivity) ha 2)
    (range_price h₁ h₂ (by decide) hg) (by unfold readQ; positivity) (sq_nonneg _)
  refine ⟨payment w,hw',?_⟩
  rw [le_div_iff₀ hw',le_sub_iff_add_le]
  exact (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [ha]) hw'.le) hv).trans
    (hx.trans hh)

private theorem part194 (hl : 194 ≤ j) (hr : j ≤ 273) (hv : V ≤ 0.31) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=346954727308159119953376540682991) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part274 (hl : 274 ≤ j) (hr : j ≤ 356) (hv : V ≤ 0.31) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=153602075097872959032730710450898) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part357 (hl : 357 ≤ j) (hr : j ≤ 418) (hv : V ≤ 0.31) :
    Credit V j := by
  exact window (w:=3000000000000000000) (g:=90874257148527550778953159932477) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part419 (hl : 419 ≤ j) (hr : j ≤ 459) (hv : V ≤ 0.31) :
    Credit V j := by
  exact window (w:=5000000000000000000) (g:=68201585881539399981909358796083) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part460 (hl : 460 ≤ j) (hr : j ≤ 488) (hv : V ≤ 0.31) :
    Credit V j := by
  exact window (w:=8000000000000000000) (g:=56937240241236120678696101647968) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part489 (hl : 489 ≤ j) (hr : j ≤ 512) (hv : V ≤ 0.31) :
    Credit V j := by
  exact window (w:=12000000000000000000) (g:=48583348546568556598330030877330) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part513 (hl : 513 ≤ j) (hr : j ≤ 532) (hv : V ≤ 0.31) :
    Credit V j := by
  exact window (w:=30000000000000000000) (g:=53550294859345849625473323908703) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

theorem harmonics (hv : V ≤ 0.31) (hj : 194 ≤ j) : Credit V j := by
  by_cases hj273 : j ≤ 273
  · exact part194 (by omega) hj273 hv
  by_cases hj356 : j ≤ 356
  · exact part274 (by omega) hj356 hv
  by_cases hj418 : j ≤ 418
  · exact part357 (by omega) hj418 hv
  by_cases hj459 : j ≤ 459
  · exact part419 (by omega) hj459 hv
  by_cases hj488 : j ≤ 488
  · exact part460 (by omega) hj488 hv
  by_cases hj512 : j ≤ 512
  · exact part489 (by omega) hj512 hv
  by_cases hj532 : j ≤ 532
  · exact part513 (by omega) hj532 hv
  have hs : 5.33 ≤ step j := by
    have h : (533:ℝ) ≤ j := by exact_mod_cast (show 533 ≤ j by omega)
    unfold step
    linarith only [h]
  refine ⟨1000000000,by norm_num,?_⟩
  have hp := (short_lower (show (0:ℝ)<1000000000 by norm_num) (step (j+1))).1
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<1000000000)]
  linarith only [mul_nonneg (sq_nonneg (step j)) hp,hs,hv]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Support
