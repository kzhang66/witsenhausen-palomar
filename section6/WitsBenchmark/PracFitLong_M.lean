/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracBend_M
public import WitsBenchmark.PracBasis_M

@[expose] public section

/-! ### PracFitLong -/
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

def probeLong (z : ℝ) :=
  (0.15146341)*z^0 + (0.41324576)*z^1 + (0.08774672)*z^2 + (-0.02328153)*z^3 + (-0.00534174)*z^4

def probeLongF0 (d z : ℝ) := val0 1.72 (probeLong z) (rawA 0.55 z) (rawB 0.55 d z) (rawC 0.55 d z)
def probeLongM0 (d : ℝ) :=
  (-51464453945210443/400000000000000000) + (113680277851/172000000000)*d^1 + (-321/688)*d^2

def probeLongF1 (d z : ℝ) := val1 1.72 (probeLong z) (rawA 0.55 z) (rawB 0.55 d z) 2.73 0 0
def probeLongM1 (d : ℝ) :=
  (52612359106643419629/43000000000000000000) + (-907163840716869099/43000000000000000000)*d^1 + (-11576037711705930099/8600000000000000000)*d^2 + (121313119697440214271/86000000000000000000)*d^3 + (-888738437423765019/1720000000000000000)*d^4 + (-3251565530927649117/86000000000000000000)*d^5 + (651798053591127261/10750000000000000000)*d^6 + (-664719063181470297/86000000000000000000)*d^7 + (-74024990184263391/43000000000000000000)*d^8 + (1911787365952737/4300000000000000000)*d^9 + (-19474582100337/430000000000000000)*d^10

def probeLongF2 (z : ℝ) := val2 1.72 (probeLong z) 2.73 0
def probeLongM2 (d : ℝ) :=
  (16571245261642144983/21500000000000000000) + (-82055579438624249367/43000000000000000000)*d^1 + (16780924430056642401/8600000000000000000)*d^2 + (-2451686960905688961/10750000000000000000)*d^3 + (-1952605809136666593/2150000000000000000)*d^4 + (610648822235906181/1343750000000000000)*d^5 + (300759189861779649/2687500000000000000)*d^6 + (-46343578085778519/335937500000000000)*d^7 + (5316560913392001/167968750000000000)*d^8

end Wits.Gaussian.Local.Low
end
end

/-! ### PracFitMid -/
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

def probeMid (z : ℝ) :=
  (0.08199864)*z^0 + (0.41471758)*z^1 + (0.0994111)*z^2 + (-0.02316554)*z^3 + (-0.00584573)*z^4

def probeMidF0 (d z : ℝ) := val0 1.52 (probeMid z) (rawA 0.35 z) (rawB 0.35 d z) (rawC 0.35 d z)
def probeMidM0 (d : ℝ) :=
  (-2083749303612690093/30400000000000000000) + (60985978331/152000000000)*d^1 + (-249/608)*d^2

def probeMidF1 (d z : ℝ) := val1 1.52 (probeMid z) (rawA 0.35 z) (rawB 0.35 d z) 2.38 0 0
def probeMidM1 (d : ℝ) :=
  (10217967571559150781/9500000000000000000) + (-1245797733910513147/38000000000000000000)*d^1 + (-18073471100433712453/19000000000000000000)*d^2 + (2580072248639852743/2375000000000000000)*d^3 + (-4798914940785884163/9500000000000000000)*d^4 + (-69311780599054777/19000000000000000000)*d^5 + (132688489855306777/2375000000000000000)*d^6 + (-86413382083501249/9500000000000000000)*d^7 + (-7553665936914223/4750000000000000000)*d^8 + (184612701654843/400000000000000000)*d^9 + (-2140281341429/40000000000000000)*d^10

def probeMidF2 (z : ℝ) := val2 1.52 (probeMid z) 2.38 0
def probeMidM2 (d : ℝ) :=
  (22423964150997642961/38000000000000000000) + (-421735406227074807/296875000000000000)*d^1 + (1995831411521896907/1187500000000000000)*d^2 + (-444276352027235217/1187500000000000000)*d^3 + (-884954365867472229/1187500000000000000)*d^4 + (33339056036812589/74218750000000000)*d^5 + (11725768331867737/148437500000000000)*d^6 + (-504651428487899/3906250000000000)*d^7 + (254693479630051/7812500000000000)*d^8

end Wits.Gaussian.Local.Low
end
end

/-! ### PracFitNear -/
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

def probeNear (z : ℝ) :=
  (-0.04410797)*z^0 + (0.37045842)*z^1 + (0.08396763)*z^2 + (-0.02114581)*z^3 + (-0.00476838)*z^4

def probeNearF0 (d z : ℝ) := val0 1.32 (probeNear z) (rawA 0.05 z) (rawB 0.05 d z) (rawC 0.05 d z)
def probeNearM0 (d : ℝ) :=
  (-185326924393840051/5280000000000000000) + (4224562171/66000000000)*d^1 + (-67/176)*d^2

def probeNearF1 (d z : ℝ) := val1 1.32 (probeNear z) (rawA 0.05 z) (rawB 0.05 d z) 2.1 0 0
def probeNearM1 (d : ℝ) :=
  (1046861109899405437/1100000000000000000) + (400449748866293/440000000000000000)*d^1 + (-382423302140366291/1100000000000000000)*d^2 + (813889724982730123/2200000000000000000)*d^3 + (-439344685565769123/1100000000000000000)*d^4 + (38641044107434167/1100000000000000000)*d^5 + (208379098695859/5000000000000000)*d^6 + (-1595362112491007/200000000000000000)*d^7 + (-1114691672710441/1100000000000000000)*d^8 + (35688845457657/110000000000000000)*d^9 + (-397905336927/11000000000000000)*d^10

def probeNearF2 (z : ℝ) := val2 1.32 (probeNear z) 2.1 0
def probeNearM2 (d : ℝ) :=
  (153280375994601219/440000000000000000) + (-2736699365986929/5500000000000000)*d^1 + (109209095786712663/110000000000000000)*d^2 + (-10592813563414341/27500000000000000)*d^3 + (-3206702279105829/6875000000000000)*d^4 + (2094152685559767/6875000000000000)*d^5 + (83206317260787/1375000000000000)*d^6 + (-74110974253533/859375000000000)*d^7 + (8356012075467/429687500000000)*d^8

end Wits.Gaussian.Local.Low
end
end
