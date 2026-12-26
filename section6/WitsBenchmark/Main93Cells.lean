/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main93Step

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
set_option Elab.async false
set_option autoImplicit false

variable {Φ : Measure ℝ} {g r : ℝ}


theorem pilot_paid (hf : facingPacket Φ g r) (hg : gapBox.has g) (hr : 3.39 ≤ r) :
    0.3 < halfPaid Φ := by
  have h14 : 0 ≤ acc Φ 1.4 := integral_nonneg (fun _ => sq_nonneg _)
  have h15 : 381940/100000000 ≤ acc Φ (15/10) := by
    refine step hf hg hr _ (((52570:ℕ):ℝ)/1000000) (((324652:ℕ):ℝ)/1000000) h14
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (-1472801) 500000 52570 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-9) 8 324652 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h16 : 1047191/100000000 ≤ acc Φ (16/10) := by
    refine step hf hg hr _ (((80026:ℕ):ℝ)/1000000) (((278037:ℕ):ℝ)/1000000) h15
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (-1262701) 500000 80026 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-32) 25 278037 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h17 : 2131968/100000000 ≤ acc Φ (17/10) := by
    refine step hf hg hr _ (((121821:ℕ):ℝ)/1000000) (((235746:ℕ):ℝ)/1000000) h16
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (-1052601) 500000 121821 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-289) 200 235746 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h18 : 3765963/100000000 ≤ acc Φ (18/10) := by
    refine step hf hg hr _ (((185444:ℕ):ℝ)/1000000) (((197898:ℕ):ℝ)/1000000) h17
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (-842501) 500000 185444 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-81) 50 197898 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h19 : 6013636/100000000 ≤ acc Φ (19/10) := by
    refine step hf hg hr _ (((282295:ℕ):ℝ)/1000000) (((164474:ℕ):ℝ)/1000000) h18
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (-632401) 500000 282295 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-361) 200 164474 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h20 : 8818787/100000000 ≤ acc Φ (20/10) := by
    refine step hf hg hr _ (((429728:ℕ):ℝ)/1000000) (((135335:ℕ):ℝ)/1000000) h19
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (-422301) 500000 429728 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-2) 1 135335 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h21 : 11996728/100000000 ≤ acc Φ (21/10) := by
    refine step hf hg hr _ (((654160:ℕ):ℝ)/1000000) (((110250:ℕ):ℝ)/1000000) h20
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (-212201) 500000 654160 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-441) 200 110250 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h22 : 15289394/100000000 ≤ acc Φ (22/10) := by
    refine step hf hg hr _ (((995806:ℕ):ℝ)/1000000) (((88921:ℕ):ℝ)/1000000) h21
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (-2101) 500000 995806 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-121) 50 88921 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h23 : 18447861/100000000 ≤ acc Φ (23/10) := by
    refine step hf hg hr _ (((1515882:ℕ):ℝ)/1000000) (((71005:ℕ):ℝ)/1000000) h22
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (207999) 500000 1515882 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-529) 200 71005 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h24 : 21292321/100000000 ≤ acc Φ (24/10) := by
    refine step hf hg hr _ (((2307576:ℕ):ℝ)/1000000) (((56134:ℕ):ℝ)/1000000) h23
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (418099) 500000 2307576 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-72) 25 56134 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h25 : 23729428/100000000 ≤ acc Φ (25/10) := by
    refine step hf hg hr _ (((3512745:ℕ):ℝ)/1000000) (((43936:ℕ):ℝ)/1000000) h24
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (628199) 500000 3512745 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-25) 8 43936 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h26 : 25738226/100000000 ≤ acc Φ (26/10) := by
    refine step hf hg hr _ (((5347333:ℕ):ℝ)/1000000) (((34047:ℕ):ℝ)/1000000) h25
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (838299) 500000 5347333 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-169) 50 34047 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h27 : 27344852/100000000 ≤ acc Φ (27/10) := by
    refine step hf hg hr _ (((8140063:ℕ):ℝ)/1000000) (((26121:ℕ):ℝ)/1000000) h26
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (1048399) 500000 8140063 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-729) 200 26121 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h28 : 28599625/100000000 ≤ acc Φ (28/10) := by
    refine step hf hg hr _ (((12391341:ℕ):ℝ)/1000000) (((19841:ℕ):ℝ)/1000000) h27
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (1258499) 500000 12391341 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-98) 25 19841 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h29 : 29560785/100000000 ≤ acc Φ (29/10) := by
    refine step hf hg hr _ (((18862918:ℕ):ℝ)/1000000) (((14920:ℕ):ℝ)/1000000) h28
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (1468599) 500000 18862918 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-841) 200 14920 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h30 : 30285179/100000000 ≤ acc Φ (30/10) := by
    refine step hf hg hr _ (((28714378:ℕ):ℝ)/1000000) (((11108:ℕ):ℝ)/1000000) h29
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (1678699) 500000 28714378 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-9) 2 11108 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h31 : 30823479/100000000 ≤ acc Φ (31/10) := by
    refine step hf hg hr _ (((43710921:ℕ):ℝ)/1000000) (((8188:ℕ):ℝ)/1000000) h30
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (1888799) 500000 43710921 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-961) 200 8188 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h32 : 31218454/100000000 ≤ acc Φ (32/10) := by
    refine step hf hg hr _ (((66539649:ℕ):ℝ)/1000000) (((5976:ℕ):ℝ)/1000000) h31
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (2098899) 500000 66539649 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-128) 25 5976 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h33 : 31504781/100000000 ≤ acc Φ (33/10) := by
    refine step hf hg hr _ (((101291044:ℕ):ℝ)/1000000) (((4317:ℕ):ℝ)/1000000) h32
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (2308999) 500000 101291044 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-1089) 200 4317 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  have h34 : 31710067/100000000 ≤ acc Φ (34/10) := by
    refine step hf hg hr _ (((154191910:ℕ):ℝ)/1000000) (((3088:ℕ):ℝ)/1000000) h33
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
    · exact (lower_exp (2519099) 500000 154191910 (by decide) (by norm_num [logFloor,le_min_iff]) (by decide +kernel))
    · exact (lower_exp (-289) 50 3088 (by decide) (by norm_num ) (by decide +kernel))
    · norm_num [price, Adjacent.share]
    · norm_num [price, Adjacent.share]
  exact lt_of_lt_of_le (by norm_num) (h34.trans (capped hf _))
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
