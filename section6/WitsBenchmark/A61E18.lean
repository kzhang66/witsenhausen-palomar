/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.A61Pin
public import WitsBenchmark.PanJoin_T

@[expose] public section

/-! The statement used from Proposition E.18: the rows from the 15 panels (`PanPlan.layers`, `PanPlan.Static.panels`), without any premise. -/
set_option autoImplicit false
noncomputable section
namespace Wits.Gaussian.V14.Split
open Set InnerPaper.Near.TrialGrid Outer.Debit
open Interpolation (pin)
open Interpolation.Extension (arcX wideX arcX_rate)
open Interpolation.Extension.Assembly (arc_deriv)
open PanPlan (Layers Panels)
/-- the proof of `premises_of_panels` without the derivative at the pin, which the soft route does not use -/
theorem rows_of_panels (H : Layers) {Hs Hr : List ℕ} (h : Panels Hs Hr) : E18Rows := by
  have hc : cut = 3.177 := rfl
  have hq : phase = 3.29462462351828166 := rfl
  have hp : pin = 3.29462462351828166 := rfl
  refine ⟨⟨fun t ht => ?_,?_,?_,?_,?_⟩,fun t ht => ?_,fun t h₀ h₁ => ?_,⟨?_,fun t ht => ?_⟩⟩
  · obtain ⟨a,b⟩ := arcX_mem ht.1 ht.2
    have hd := (arc_deriv (θ:=t) ⟨ht.1,ht.2.trans (by rw [hc,hp]; norm_num)⟩).self_of_nhds
    have he := (abs_le.mp (PanPlan.early H h (x:=arcX t) (by simpa using a) (b.trans (by rw [hc,hp]; norm_num))).1).2
    rw [hd.deriv,←angle t]
    linarith
  · obtain ⟨G,C,sh,-,hs,ha⟩ := h.first
    have hD := PanPlan.first_good G C sh
    exact H.curve.first G ha.size (fun v hv => PanPlan.first_force H hD (H.panel (PanPlan.first_straight G C sh) hD ha) hv) hs
  · obtain ⟨G,C,sh,hs,ha⟩ := h.next
    have hD := PanPlan.next_good G C sh
    exact H.curve.next G ha.size (fun v hv => PanPlan.next_force H hD (H.panel (PanPlan.next_straight G C sh) hD ha) hv) hs
  · exact arc_pin.1
  · obtain ⟨w,hw,hm⟩ := arc_pin.2
    rw [hw.deriv]; exact hm
  · obtain ⟨a,b⟩ := arcX_mem ht.1 ht.2
    have hs := PanPlan.late H h (x:=arcX t) (le_trans (by rw [hp]; norm_num) a) (b.trans (by rw [hp]; norm_num))
    exact (H.score.arc t ⟨le_trans (by norm_num) ht.1,ht.2.trans (by rw [hp]; norm_num)⟩ _ _ _ (by norm_num) (by norm_num) (by norm_num) hs).mono
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · obtain ⟨a,b⟩ := arcX_mem h₀ h₁.le
    have hs := (PanPlan.early H h (x:=arcX t) (by simpa using a) (b.trans (by rw [hp]; norm_num))).2
    exact (H.score.arc t ⟨h₀,h₁.le.trans (by rw [hp]; norm_num)⟩ _ _ _ (by norm_num) (by norm_num) (by norm_num) hs).mono
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · obtain ⟨G,C,sh,hs,ha⟩ := h.near
    have hD := PanPlan.near_good G C sh
    exact H.curve.wide G ha.size (fun v hv => PanPlan.near_force H hD (H.panel (PanPlan.near_straight G C sh) hD ha) hv) hs
  · have hx : |wideX t| ≤ 0.2 := by
      rw [wideX,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
      exact (show |t-pin| ≤ 0.021 from ht).trans (by norm_num)
    have hs := H.score.wide t (ht.trans (by norm_num)) _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (PanPlan.near H h hx)
    exact ⟨hs.gradient.trans (by norm_num),hs.jumps.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) 2),hs.strip⟩
abbrev Open18 : Prop := True
theorem close18 (_ : Open18) : E18Rows := rows_of_panels PanPlan.layers PanPlan.Static.panels
end Wits.Gaussian.V14.Split
end
