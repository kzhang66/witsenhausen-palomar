/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {V W : Ω → ℝ} {e b l u r s : ℝ}

structure Row6 (ν : Measure Ω) (W : Ω → ℝ) : Prop where
  mean : (∫ x, W x ∂ν) ∈ Icc (-0.000422:ℝ) (-0.000269)
  variance : (∫ x, W x^2 ∂ν) ≤ 0.01704^2
  n₁ : (∫ x, N (47-44.609) (W x) ∂ν) ≤ 0.00044
  n₂ : (∫ x, N (53-44.609) (W x) ∂ν) ≤ 0.002551
  d₁ : sqrt (∫ x, N₁ (47-44.609) (W x)^2 ∂ν) ≤ 1.008
  d₂ : sqrt (∫ x, N₁ (53-44.609) (W x)^2 ∂ν) ≤ 1.098

def row6Checks (b e l u r s : ℝ) :=
  packetError b 5.55e-16 3.378e-16 ≤ e ∧
  l ≤ 44.608578-e ∧ 44.608731+e ≤ u ∧
  ceiling₁ e ≤ r ∧ ceiling₂ e ≤ s

theorem passes :
    row6Checks 0 0.002748 44.6058 44.6115 44.6124 44.6431 ∧
    row6Checks 2.1503250588 0.000219 44.6083 44.6090 44.6097 44.6120 ∧
    row6Checks 2.1557988283 0.000161 44.6084 44.6089 44.6097 44.6119 := by
  obtain ⟨_,a,b,c⟩ := packet_rates
  obtain ⟨u,v,w,x,y,z⟩ := table_6
  exact ⟨⟨a,by norm_num,by norm_num,u,v⟩,⟨b,by norm_num,by norm_num,w,x⟩,
    ⟨c,by norm_num,by norm_num,y,z⟩⟩

theorem row_6 (hp : PacketData ν V W (-0.119) 0.591 (packetError b 5.55e-16 3.378e-16))
    (h : Row6 ν W) (hr : row6Checks b e l u r s) :
    44.609+(∫ x, V x ∂ν) ∈ Icc l u ∧ (∫ x, V x^2 ∂ν) ≤ (0.01704+e)^2 ∧
    posterior ν V 44.609 47 ≤ r ∧ posterior ν V 44.609 53 ≤ s := by
  obtain ⟨he,hl,hu,hr,hs⟩ := hr
  have hd : PacketData ν V W (-0.119) 0.591 e := ⟨hp.v,hp.w,hp.range,hp.err.trans he⟩
  have ht := mean_error hp.moments.1 hp.moments.2 hd.err
  have hm : sqrt (∫ x, W x^2 ∂ν) ≤ 0.01704 := Real.sqrt_le_iff.mpr ⟨by norm_num,h.variance⟩
  refine ⟨?_,(Real.sqrt_le_iff.mp (ht.2.trans (add_le_add hm le_rfl))).2,?_,?_⟩
  · constructor <;> linarith only [hl,hu,(abs_le.mp ht.1).1,(abs_le.mp ht.1).2,h.mean.1,h.mean.2]
  · exact le_trans (posterior_bound hd h.mean.1 hm h.n₁ h.d₁
      (fun _ hw => (N_bound6 hw).1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hr
  exact le_trans (posterior_bound hd h.mean.1 hm h.n₂ h.d₂
    (fun _ hw => (N_bound6 hw).2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hs

theorem row_5 (hp : PacketData ν V W (-0.60) 0.60 (packetError 0 1.05e-10 8.05e-11))
    (hm : (∫ x, W x ∂ν) ∈ Icc (-0.000265:ℝ) (-0.000229))
    (hv : (∫ x, W x^2 ∂ν) ≤ 0.000476)
    (hn : (∫ x, N (44.59-35.90) (W x) ∂ν) ≤ 0.00489)
    (hk : sqrt (∫ x, N₁ (44.59-35.90) (W x)^2 ∂ν) ≤ 1.20) :
    35.90+(∫ x, V x ∂ν) ∈ Icc (35.898:ℝ) 35.901 ∧
    (∫ x, V x^2 ∂ν) < 0.0006 ∧ posterior ν V 35.90 44.59 < 35.96 := by
  have hd : PacketData ν V W (-0.60) 0.60 6e-6 := ⟨hp.v,hp.w,hp.range,hp.err.trans packet_rates.1⟩
  have ht := mean_error hp.moments.1 hp.moments.2 hd.err
  have hs : sqrt (∫ x, W x^2 ∂ν) ≤ 0.022 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,hv.trans table_5.2.2⟩
  refine ⟨?_,(Real.sqrt_le_iff.mp (ht.2.trans (add_le_add hs le_rfl))).2.trans_lt table_5.2.1,?_⟩
  · constructor <;> linarith only [(abs_le.mp ht.1).1,(abs_le.mp ht.1).2,hm.1,hm.2]
  exact lt_of_le_of_lt (posterior_bound hd hm.1 hs hn hk (fun _ hw => N_bound5 hw)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)) table_5.1

end Wits.Gaussian.V14.InlineTransfer
