/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main84Window

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T f : ℝ → ℝ} {a b x y z : ℝ}

/-- A one-sided price comparison. Only the upper slope bound is needed. -/
theorem price_offset {L D : ℝ} (hl : 6.193 < L+D) (hr : L+D < 7.222)
    (hd : 0 ≤ D) (hp : 0.958*L^2-D^2 < 4) : L-D < 0.728 := by
  by_contra! h
  have t := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 0.979*(L+D)-0.0105*(L-D+0.728) by
      linarith only [hd,hl])
  nlinarith only [t,hp,hl,mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hr.le)]

theorem junction_offset (ht : T ∈ p.canonical) (hj : Junction (R (p.fit T)) a b y)
    (hl : Regular (R (p.fit T)) a x y) (hr : Regular (R (p.fit T)) b y z)
    (hx : x ≤ a) (hz : b ≤ z) : |y-(a+b)/2| < 0.364 := by
  have hL := (packet_bill ht hj.pair.1 (left_mem_Icc.mpr hj.cut.1)
    (right_mem_Icc.mpr hj.cut.1) (fun u hu =>
      ⟨hj.lower u hu,(hl u ⟨hx.trans hu.1,hu.2⟩).2.1,(hl u ⟨hx.trans hu.1,hu.2⟩).2.2.1⟩)).2
  have hR := (packet_bill ht hj.pair.2.1 (right_mem_Icc.mpr hj.cut.2)
    (left_mem_Icc.mpr hj.cut.2) (fun u hu =>
      ⟨hj.higher u hu,(hr u ⟨hu.1,hu.2.trans hz⟩).2.1,(hr u ⟨hu.1,hu.2.trans hz⟩).2.2.1⟩)).2
  have l := hL.trans ((hj.lower y ⟨hj.cut.1,le_rfl⟩).1 b)
  have r := hR.trans ((hj.higher y ⟨le_rfl,hj.cut.2⟩).1 a)
  unfold row at l r
  obtain ⟨ha,hb,hs,hu⟩ := hj.close
  refine abs_lt.mpr ⟨?_,?_⟩
  · have e := price_offset (L:=b-y) (D:=y-a) (by linarith only [hs])
      (by linarith only [hu]) (sub_nonneg.mpr hj.cut.1) (by linarith only [r,ha])
    linarith only [e]
  have e := price_offset (L:=y-a) (D:=b-y) (by linarith only [hs])
    (by linarith only [hu]) (sub_nonneg.mpr hj.cut.2) (by linarith only [l,hb])
  linarith only [e]

end Wits.Gaussian.V14.Staircase.Central77
