/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Binary
public import WitsBenchmark.V14NewRapidRows60Gain

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Harm
open Parameters Local Local.Low TableBound Trace Packet Central Saving
open Saving.Hard.Price.Acc Saving.Hard.Price.Acc.Rows60Binary
set_option maxHeartbeats 35000000
set_option maxRecDepth 54000
set_option Elab.async false
variable {p : Parameters} {i j l r w g : ℕ} {V W d a x : ℝ}

def Safe (V : ℝ) (j : ℕ) : Prop :=
  140 ≤ j ∨ 130 ≤ j ∧ V ≤ 0.43 ∨ 120 ≤ j ∧ V ≤ 0.39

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

private theorem part120 (hl : 120 ≤ j) (hr : j ≤ 129) (hv : V ≤ 0.39) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=955945546565183454051746010739591) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part130 (hl : 130 ≤ j) (hr : j ≤ 139) (hv : V ≤ 0.43) :
    Credit V j := by
  exact window (w:=2000000000000000000) (g:=907419122202701326777947799557941) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part140 (hl : 140 ≤ j) (hr : j ≤ 168) (hv : V ≤ 0.48) :
    Credit V j := by
  exact window (w:=3000000000000000000) (g:=900298431873318294588074128834556) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part169 (hl : 169 ≤ j) (hr : j ≤ 228) (hv : V ≤ 0.48) :
    Credit V j := by
  exact window (w:=3000000000000000000) (g:=598435064544202049559109638784967) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part229 (hl : 229 ≤ j) (hr : j ≤ 308) (hv : V ≤ 0.48) :
    Credit V j := by
  exact window (w:=4000000000000000000) (g:=339931221089588785443897163190942) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part309 (hl : 309 ≤ j) (hr : j ≤ 379) (hv : V ≤ 0.48) :
    Credit V j := by
  exact window (w:=5000000000000000000) (g:=179580443410995525944358299033572) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part380 (hl : 380 ≤ j) (hr : j ≤ 429) (hv : V ≤ 0.48) :
    Credit V j := by
  exact window (w:=8000000000000000000) (g:=122219980688071342021441444757194) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part430 (hl : 430 ≤ j) (hr : j ≤ 464) (hv : V ≤ 0.48) :
    Credit V j := by
  exact window (w:=12000000000000000000) (g:=93193324408807797428140442107742) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part465 (hl : 465 ≤ j) (hr : j ≤ 491) (hv : V ≤ 0.48) :
    Credit V j := by
  exact window (w:=20000000000000000000) (g:=80463758872821382616618531836094) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])

private theorem part492 (hl : 492 ≤ j) (hr : j ≤ 519) (hv : V ≤ 0.48) :
    Credit V j := by
  exact window (w:=40000000000000000000) (g:=72338759346808154271429855854256) hl hr hv (by decide)
    (by decide +kernel) (by norm_num [step,payment,readQ,Saving.Hard.Price.Acc.Q])


theorem harmonics (hv : V ≤ 0.48) (hj : Safe V j) : Credit V j := by
  unfold Safe at hj
  by_cases hj129 : j ≤ 129
  · exact part120 (by omega) hj129 (by rcases hj with h|⟨h,hv₁⟩|⟨h,hv₂⟩ <;> first | omega | linarith)
  by_cases hj139 : j ≤ 139
  · exact part130 (by omega) hj139 (by rcases hj with h|⟨h,hv₁⟩|⟨h,hv₂⟩ <;> first | omega | linarith)
  by_cases hj168 : j ≤ 168
  · exact part140 (by omega) hj168 hv
  by_cases hj228 : j ≤ 228
  · exact part169 (by omega) hj228 hv
  by_cases hj308 : j ≤ 308
  · exact part229 (by omega) hj308 hv
  by_cases hj379 : j ≤ 379
  · exact part309 (by omega) hj379 hv
  by_cases hj429 : j ≤ 429
  · exact part380 (by omega) hj429 hv
  by_cases hj464 : j ≤ 464
  · exact part430 (by omega) hj464 hv
  by_cases hj491 : j ≤ 491
  · exact part465 (by omega) hj491 hv
  by_cases hj519 : j ≤ 519
  · exact part492 (by omega) hj519 hv

  have hs : 5.2 ≤ step j := by
    have h : (520:ℝ) ≤ j := by exact_mod_cast (show 520 ≤ j by omega)
    unfold step
    linarith only [h]
  refine ⟨1000000000,by norm_num,?_⟩
  have hp := (short_lower (show (0:ℝ)<1000000000 by norm_num) (step (j+1))).1
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<1000000000)]
  linarith only [mul_nonneg (sq_nonneg (step j)) hp,hs,hv]

end Wits.Gaussian.V14.Geo.OuterTrial.Gain.Rows40Harm
