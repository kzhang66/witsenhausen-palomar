/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracFitGrad

@[expose] public section

/-! ### PracFitGrad0 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

theorem probeGrad_avg0 :
    Avg (fun z => probeGradF0 z) (probeGradM0) := by
  refine (avg_poly
    ((-56972367853286988439/130000000000000000000))
    ((-4370348163196869051/13000000000000000000))
    ((352905497746922287/2031250000000000000))
    ((11350152406494209693/32500000000000000000))
    ((-12687377095597549/130000000000000000000))
    ((-2588209735931267739/32500000000000000000))
    ((-21612312132694807/130000000000000000000))
    ((138586865654219923/16250000000000000000))
    ((-428748139275209/1250000000000000000))
    ((-29268432320317539/65000000000000000000))
    ((4966543401984039/130000000000000000000))
    ((23501924675793/2500000000000000000))
    ((-37303889351481/32500000000000000000))).congr (fun z => ?_) ?_
  · unfold probeGradF0 val0 probeGrad
    ring
  unfold probeGradM0
  ring

end Wits.Gaussian.Local.Low
end
end

/-! ### PracFitGrad1 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

theorem probeGrad_avg1 :
    Avg (fun z => probeGradF1 (0.52+z)) (probeGradM1) := by
  refine (avg_poly
    ((903593903794823503/396728515625000000))
    ((123851140419045315980771612215589/387430191040039062500000000000000))
    ((-23818138423692717324017347521167/15497207641601562500000000000000))
    ((-39143860905003524826338503209/123977661132812500000000000000))
    ((1112112632793293666056028623/2479553222656250000000000000))
    ((47521587998099907696248561/793457031250000000000000000))
    ((-10380744073225796547389521/158691406250000000000000000))
    ((-2249688967687018362359/488281250000000000000000))
    ((254056333839202888613/50781250000000000000000))
    ((331012813380556863/2031250000000000000000))
    ((-15937681320077883/81250000000000000000))
    ((-4578290117127/2031250000000000000))
    ((511012182897/162500000000000000))).congr (fun z => ?_) ?_
  · unfold probeGradF1 val1 probeGrad
    ring
  unfold probeGradM1
  ring

end Wits.Gaussian.Local.Low
end
end

/-! ### PracFitGrad2 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

theorem probeGrad_avg2 :
    Avg (fun z => probeGradF2 (2*0.52+z)) (probeGradM2) := by
  refine (avg_poly
    ((575887766798493100016090933078889/774860382080078125000000000000000))
    ((-1594748744835969366754496800563/3874301910400390625000000000000))
    ((-354989552923763951429089794727/619888305664062500000000000000))
    ((1679737710484393522308818871/4959106445312500000000000000))
    ((61130891229940127203249121/396728515625000000000000000))
    ((-1914441844734612627883573/19836425781250000000000000))
    ((-60731286175557522113663/3173828125000000000000000))
    ((739226648535720760301/63476562500000000000000))
    ((813744543299019181/507812500000000000000))
    ((-1677626057854629/2539062500000000000))
    ((-716428406520831/8125000000000000000))
    ((1182447889929/81250000000000000))
    ((7000166889/3250000000000000))).congr (fun z => ?_) ?_
  · unfold probeGradF2 val2 probeGrad
    ring
  unfold probeGradM2
  ring

end Wits.Gaussian.Local.Low
end
end

/-! ### PracFitGradPos -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

set_option maxHeartbeats 18000000
set_option maxRecDepth 16000

theorem probeGrad_pos : 0.08*(4.15-0.52)+1.93*0.16+0.003 < probeGradM0+probeGradM1-expo (0.52^2)*probeGradM2 := by
  norm_num [probeGradM0,probeGradM1,probeGradM2,expo]

end Wits.Gaussian.Local.Low
end
end
