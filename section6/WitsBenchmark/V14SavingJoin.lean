/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingSlope
public import WitsBenchmark.V14SavingCenter

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

theorem after_join (hf : Forced f) (ht : ∀ x, Wits.Opt 0.04 f x (T x))
    (hj : Incoming.Joins T f r 0.087 0.096 0.444) (hu : T r = u)
    (hr : r < u) (hd : u-r < 5.85) :
    ∃ b, Center f b ∧ u < b ∧ b-u < 0.096*(u-r) ∧
      (∀ s ∈ Icc (0:ℝ) (u-r+(b-u)), A f T r u s ≤ 0.04*0.087*s^2) ∧
      f u+0.04*(b-u)^2-0.04*0.087*(u-r+(b-u))^2 ≤ f b ∧
      f u-0.00384*(u-r)^2 ≤ f b ∧
      ∀ e ∈ Icc (0:ℝ) 1.94, second (f u) (u-r) e ≤ f (u+e) := by
  obtain ⟨b,_,hp,he,_⟩ := hj
  rw [hu] at hp
  obtain ⟨hb,_,hub,_,h₀,h₁,_,hs,hβ⟩ := hp
  have hw := (div_lt_iff₀ (sub_pos.mpr hr)).mp hβ
  have ht' : ∀ x ∈ Icc r b, Wits.Opt 0.04 f x (inverseBranch f b x) := by
    intro x hx
    rw [←he hx]
    exact ht x
  have hg (x : ℝ) (hx : x ∈ Icc r b) := integral_estimate hf
    (fun y hy => ⟨(hs y hy).1.differentiableAt,(hs y hy).2.2⟩) ht' h₀ hx
  have hb' := hg b ⟨(hr.trans hub).le,le_rfl⟩
  unfold gain Wits.row at hb'
  rw [h₁] at hb'
  have hh : f u+0.04*(b-u)^2-0.04*0.087*(u-r+(b-u))^2 ≤ f b := by
    linarith only [hb']
  have hl := radius_loss hh
  refine ⟨b,hb,hub,hw,?_,hh,hl,?_⟩
  · intro s h
    have hx : r+s ∈ Icc r b := ⟨by linarith [h.1],by linarith only [h.2]⟩
    have ha := hg (r+s) hx
    unfold gain at ha
    rw [← he hx,add_sub_cancel_left] at ha
    unfold A
    linarith only [ha]
  intro e h
  have hh := second_price (u:=u) (w:=b-u) hf
    (by rw [add_sub_cancel];exact hb) (sub_nonneg.mpr hub.le) hw.le hd.le h.1 h.2
    (V:=f u) (by rw [add_sub_cancel];exact hl)
  exact hh

end Wits.Gaussian.V14.Saving
