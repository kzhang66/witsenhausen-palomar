/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterE22Active

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Remote Parameters Rows Rows.Thirteen
variable {p : Parameters} {T h : ℝ → ℝ} {x a s r A u z d U : ℝ} {c : Cut → ℝ}

theorem stop_kept (T : ℝ → ℝ) (hx : x ∈ Icc (-z) z) : stopped T z x = T x := by
  rw [stopped,if_neg (not_lt.mpr hx.2),if_neg (not_lt.mpr (by linarith only [hx.1]))]

theorem oriented_stop (T : ℝ → ℝ) (z : ℝ) (alt : Bool) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    orient alt (stopped T z) x =
    if z < x then Trace.leftSignal (orient alt T) z else orient alt T x := by
  cases alt
  · change -stopped T z (-x) = if z < x then Trace.leftSignal (flipLaw T) z else -T (-x)
    rw [stopped,if_neg (not_lt.mpr (by linarith only [hx,hz])),neg_neg]
    split <;> simp
  change stopped T z x = if z < x then Trace.leftSignal T z else T x
  rw [stopped,if_neg (show ¬z < -x by linarith only [hx,hz])]

theorem terminal_kept (T : ℝ → ℝ) (alt : Bool) (hr : 0 ≤ r) (hz : 0 ≤ z) :
    EqOn (orient alt (stopped T z)) (orient alt T) (Ioc r z) := by
  intro x hx
  rw [oriented_stop T z alt (hr.trans hx.1.le) hz,if_neg (not_lt.mpr hx.2)]

theorem stop_core {i : Cell} (hc : Cuts c) (hz : 47 ≤ z)
    (hl : 3 ≤ i.val) (hr : i.val ≤ 9) (h : Core (laws p c i) T A) :
    Core (laws p c i) (stopped T z) A := by
  have hm : Monotone c := Fin.monotone_iff_le_succ.mpr fun j => by linarith [cell_length hc j]
  have h₀ := second_coordinates hc
  have he : stopped T z =ᵐ[laws p c i] T := by
    filter_upwards [cell_ae p (c i.castSucc) (c i.succ)] with y hy
    have h₁ := hm (show (2:Cut) ≤ i.castSucc from show 2 ≤ i.val by omega)
    have h₂ := hm (show i.succ ≤ (11:Cut) from show i.val+1 ≤ 11 by omega)
    exact stop_kept _ ⟨by linarith only [h₁,h₀.1.2,hz,hy.1],
      by linarith only [h₂,h₀.2.2,hz,hy.2]⟩
  obtain ⟨hh,E,hd,hg⟩ := h
  refine ⟨?_,E,hd,?_⟩
  · filter_upwards [he,hh] with y hy hy' using hy.symm ▸ hy'
  filter_upwards [he,hg] with y hy hy' using hy.symm ▸ hy'

theorem select_active (alt : Bool) (b : Active p (orient alt T) h a s r A u)
    (ht : Policy p (orient alt T) h) (hp : p.σ = 5) (hk : p.k^2 = 0.04)
    (hz : 47 ≤ z) (hw : orient alt T z-u < 0.5) (U : ℝ) :
    ∃ q : Ray p (orient alt (stopped T z)) a s r A, q.Last13 U 49.4 := by
  have hi := (b.start ht hp hk).1
  apply b.selected ht
  · intro x hx
    rw [oriented_stop T z alt (by linarith only [b.length,b.second.1,hx.1])
      (by linarith only [hz]),if_neg (by linarith only [b.endcut.2,hx.2,hz])]
  intro x hx
  rw [oriented_stop T z alt (by linarith only [b.endcut.1,hx.1]) (by linarith only [hz])]
  have h₀ := (at_stop hi hk (by linarith only [b.endcut.2,hz]) hw).2.1
  split
  · exact ⟨by linarith only [h₀.1],by linarith only [h₀.2]⟩
  rename_i hn
  exact ⟨ordered p.Kpos hx.1 b.optimal (ht.opt x),
    (mono_choice p.Kpos ht.opt (not_lt.mp hn)).trans (by linarith only [hw])⟩
end Debit

end Wits.Gaussian.V14.Outer
