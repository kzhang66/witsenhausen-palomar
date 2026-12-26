/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Binary
public import WitsBenchmark.V14NewRapidRows60Gain

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Harm
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price.Acc Saving.Hard.Price.Acc.Rows60Binary
set_option maxHeartbeats 35000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {i j l r w g : ℕ} {V W d a x : ℝ}

def Safe (V : ℝ) (j : ℕ) : Prop :=
  140 ≤ j ∨ 130 ≤ j ∧ V ≤ 0.50 ∨ 120 ≤ j ∧ V ≤ 0.40

def Credit (V : ℝ) (j : ℕ) : Prop :=
  ∃ t > 0, 0.1664 - 0.032 * step j - 0.0000001 ≤
    ((step j)^2 * shortSum (step (j+1)) t - V) / t

theorem window (hl : l ≤ j) (hr : j ≤ r) (hv : V ≤ W)
    (hw : 0 < w)
    (hg : blockTotal (termRange (5*(l+1)) (5*(r+1)) w 850 12) 185 = g)
    (hx : (0.1664-0.032*step l) * payment w + W ≤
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

private theorem part120 (hl : 120 ≤ j) (hr : j ≤ 129) (hv : V ≤ 0.40) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=955945546565183454051746010739591) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part130 (hl : 130 ≤ j) (hr : j ≤ 135) (hv : V ≤ 0.50) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=927144553763348781558352714405523) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part136 (hl : 136 ≤ j) (hr : j ≤ 139) (hv : V ≤ 0.50) :
    Credit V j := by
  exact window (w:=3000000000000000000) (g:=1058088155461798861147140116680990) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part140 (hl : 140 ≤ j) (hr : j ≤ 141) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=3000000000000000000) (g:=1047337989118170482762568751797731) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part142 (hl : 142 ≤ j) (hr : j ≤ 146) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=3000000000000000000) (g:=1020125080111251821409648808707832) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part147 (hl : 147 ≤ j) (hr : j ≤ 160) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=3000000000000000000) (g:=943855859164241421843533058172130) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part161 (hl : 161 ≤ j) (hr : j ≤ 191) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=3000000000000000000) (g:=778911147859822845131151827446526) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part192 (hl : 192 ≤ j) (hr : j ≤ 245) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=4000000000000000000) (g:=588222926518598612271823350219778) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part246 (hl : 246 ≤ j) (hr : j ≤ 310) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=5000000000000000000) (g:=365584919036322705231892738336946) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part311 (hl : 311 ≤ j) (hr : j ≤ 367) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=6000000000000000000) (g:=221212065278852875936853007454046) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part368 (hl : 368 ≤ j) (hr : j ≤ 409) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=8000000000000000000) (g:=155322668017122825325651315051653) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part410 (hl : 410 ≤ j) (hr : j ≤ 438) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=12000000000000000000) (g:=129510402764901048694036493039162) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part439 (hl : 439 ≤ j) (hr : j ≤ 458) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=18000000000000000000) (g:=118834303401202133020990232964815) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part459 (hl : 459 ≤ j) (hr : j ≤ 474) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=20000000000000000000) (g:=100869231829468470620193838281414) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part475 (hl : 475 ≤ j) (hr : j ≤ 489) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=30000000000000000000) (g:=97282302097427475256967610289659) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part490 (hl : 490 ≤ j) (hr : j ≤ 505) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=40000000000000000000) (g:=87796923889497292163074135428180) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part506 (hl : 506 ≤ j) (hr : j ≤ 519) (hv : V ≤ 0.62) :
    Credit V j := by
  exact window (w:=60000000000000000000) (g:=84770365328243566177797093900381) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])


theorem harmonics (hv : V ≤ 0.62) (hj : Safe V j) : Credit V j := by
  unfold Safe at hj
  by_cases hj129 : j ≤ 129
  · exact part120 (by omega) hj129 (by rcases hj with h|⟨h,hv₁⟩|⟨h,hv₂⟩ <;> first | omega | linarith)
  by_cases hj135 : j ≤ 135
  · exact part130 (by omega) hj135 (by rcases hj with h|⟨h,hv₁⟩|⟨h,hv₂⟩ <;> first | omega | linarith)
  by_cases hj139 : j ≤ 139
  · exact part136 (by omega) hj139 (by rcases hj with h|⟨h,hv₁⟩|⟨h,hv₂⟩ <;> first | omega | linarith)
  by_cases hj141 : j ≤ 141
  · exact part140 (by omega) hj141 hv
  by_cases hj146 : j ≤ 146
  · exact part142 (by omega) hj146 hv
  by_cases hj160 : j ≤ 160
  · exact part147 (by omega) hj160 hv
  by_cases hj191 : j ≤ 191
  · exact part161 (by omega) hj191 hv
  by_cases hj245 : j ≤ 245
  · exact part192 (by omega) hj245 hv
  by_cases hj310 : j ≤ 310
  · exact part246 (by omega) hj310 hv
  by_cases hj367 : j ≤ 367
  · exact part311 (by omega) hj367 hv
  by_cases hj409 : j ≤ 409
  · exact part368 (by omega) hj409 hv
  by_cases hj438 : j ≤ 438
  · exact part410 (by omega) hj438 hv
  by_cases hj458 : j ≤ 458
  · exact part439 (by omega) hj458 hv
  by_cases hj474 : j ≤ 474
  · exact part459 (by omega) hj474 hv
  by_cases hj489 : j ≤ 489
  · exact part475 (by omega) hj489 hv
  by_cases hj505 : j ≤ 505
  · exact part490 (by omega) hj505 hv
  by_cases hj519 : j ≤ 519
  · exact part506 (by omega) hj519 hv

  have hs : 5.2 ≤ step j := by
    have h : (520:ℝ) ≤ j := by exact_mod_cast (show 520 ≤ j by omega)
    unfold step
    linarith only [h]
  refine ⟨1000000000,by norm_num,?_⟩
  have hp := (short_lower (show (0:ℝ)<1000000000 by norm_num) (step (j+1))).1
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<1000000000)]
  linarith only [mul_nonneg (sq_nonneg (step j)) hp,hs,hv]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows34Harm
