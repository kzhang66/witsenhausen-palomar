/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferZEnvPackets
public import WitsBenchmark.V14BridgeBoundSides

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Envelope
open Reference Outer Local13 Debit Rows.Thirteen Rebase LiftCost Remote
variable {θ b p q : ℝ} {c : Fin 14 → ℝ} {T : ℝ → ℝ}

structure Measured (w x p q : ℝ) : Prop where
  fifth : Row5 (group (Ioc w x)) arc5
  sixth : Row6 (group (Ioc x 49.4)) arc6
  terminal : classical.source.real (Ioc x 49.4) ∈ Icc p q

theorem positions (h : Control θ c T b) :
    (-49.4 < c 11 ∧ c 11 ≤ c 12 ∧ c 12 ≤ 49.4) ∧
    (-49.4 < -c 2 ∧ -c 2 ≤ -c 1 ∧ -c 1 ≤ 49.4) := by
  have hc := (Local13.family (small_argument (h.phase_near.trans (by norm_num)))).cuts _ h.moved
  have hm : Monotone c := Fin.monotone_iff_le_succ.mpr fun j => by linarith only [cell_length hc j]
  have hl : 3 < c 1-c 0 := cell_length hc 0
  have hu : 3 < c 13-c 12 := cell_length hc 12
  have h₁ : c 0 = -49.4 := h.moved.1
  have h₂ : c 13 = 49.4 := h.moved.2.1
  refine ⟨⟨?_,hm (by decide),?_⟩,?_,neg_le_neg (hm (by decide)),?_⟩ <;>
    linarith only [h₁,h₂,hl,hu,hm (show (1:Fin 14) ≤ 11 by decide),
      hm (show (2:Fin 14) ≤ 12 by decide)]

theorem control_right (h : Control θ c T b) (hd : Measured (c 11) (c 12) p q) :
    Inputs T b p q := by
  obtain ⟨ha,hb,hc⟩ := (positions h).1
  have hh := raw3 h
  have hj := raw2 h
  rw [show (0.6:ℝ) = 0.60 by norm_num] at hj
  rw [h.moved.2.1] at hh
  exact ⟨c 11,c 12,arc5,arc6,ha,hb,hc,hd.fifth,hd.sixth,hj,hh,
    lower_mass h.moved h.phase_near h.size h.pass 2,hd.terminal⟩

theorem control_left (h : Control θ c T b) (hd : Measured (-c 2) (-c 1) p q) :
    Inputs (flipLaw T) b p q := by
  obtain ⟨ha,hb,hc⟩ := (positions h).2
  have hh := reverse_packet (raw0 h)
  have hi := reverse_packet (raw1 h)
  rw [show (0.6:ℝ) = 0.60 by norm_num] at hi
  simp only [h.moved.1,neg_neg] at hh
  simp only [neg_neg] at hi
  have hm : 8.05e-11 ≤ classical.source.real (Ioc (c 1) (c 2)) :=
    lower_mass h.moved h.phase_near h.size h.pass 1
  rw [reflect_mass,←swap_mass] at hm
  exact ⟨-c 2,-c 1,arc5,arc6,ha,hb,hc,hd.fifth,hd.sixth,hi,hh,hm,hd.terminal⟩

end Envelope
end Wits.Gaussian.V14.InlineTransfer
