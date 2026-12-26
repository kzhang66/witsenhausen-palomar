/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracShape

@[expose] public section

/-! ### PracCostPos -/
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

def costPoly (x : ℝ) :=
    (5303777487658112066498282633/1280000000000000000000000000000)*x^0 +
    (21696986237921254628398472927/64000000000000000000000000000)*x^1 +
    (-4951952925033305770790674931/12800000000000000000000000000)*x^2 +
    (-26811845192402560801918407/80000000000000000000000000)*x^3 +
    (247071867469953773196889/6400000000000000000000000)*x^4 +
    (-243335430857936412180207/1600000000000000000000000)*x^5 +
    (-142946869032256266140627/320000000000000000000000)*x^6 +
    (-8246503556543287900953/8000000000000000000000)*x^7 +
    (-9265642718048789365953/6400000000000000000000)*x^8 +
    (-78685404724155564247/64000000000000000000)*x^9 +
    (-44590497107850917293/64000000000000000000)*x^10 +
    (-226766106305428833/800000000000000000)*x^11 +
    (-27547586628028207/320000000000000000)*x^12 +
    (-317043904562847/16000000000000000)*x^13 +
    (-2236200760011/640000000000000)*x^14 +
    (-38040037167/80000000000000)*x^15 +
    (-6154998591/128000000000000)*x^16 +
    (-21632193/6400000000000)*x^17 +
    (-218507/1280000000000)*x^18
theorem cost_positive (hx : 0 ≤ x) (hy : x ≤ 0.5) : 0 < costPoly x := by
  have hh (n : ℕ) : x^(n+1) ≤ x*0.5^n := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy n) hx
  unfold costPoly
  have h1 := hh 1
  have h2 := hh 2
  have h4 := hh 4
  have h5 := hh 5
  have h6 := hh 6
  have h7 := hh 7
  have h8 := hh 8
  have h9 := hh 9
  have h10 := hh 10
  have h11 := hh 11
  have h12 := hh 12
  have h13 := hh 13
  have h14 := hh 14
  have h15 := hh 15
  have h16 := hh 16
  have h17 := hh 17
  norm_num at *
  linarith [sq_nonneg (x^2)]

end Wits.Gaussian.Local.Low
end
end

/-! ### PracMoment -/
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

def expected (d : ℝ) :=
    (11363798767/10000000000)*d^0 +
    (293483073/400000000)*d^2 +
    (-133632427/800000000)*d^4 +
    (568120113/10000000000)*d^6 +
    (-806506717/80000000000)*d^8 +
    (-28405429/64000000000)*d^10 +
    (107514969/320000000000)*d^12 +
    (4219557/256000000000)*d^14 +
    (218507/1280000000000)*d^16

def factor1 (d : ℝ) :=
    (-5904246719/5000000000)*d^1 +
    (5323331/40000000)*d^3 +
    (45837347/10000000000)*d^5 +
    (-112611/6250000)*d^7 +
    (233626973/32000000000)*d^9 +
    (-62189511/80000000000)*d^11 +
    (-74266143/640000000000)*d^13 +
    (-218507/80000000000)*d^15

def factor2 (d : ℝ) :=
    (716415053/5000000000)*d^2 +
    (-7924269/39062500)*d^4 +
    (1481698083/20000000000)*d^6 +
    (-81386243/8000000000)*d^8 +
    (-12924423/16000000000)*d^10 +
    (112670901/320000000000)*d^12 +
    (1529549/80000000000)*d^14

def factor3 (d : ℝ) :=
    (345457857/2500000000)*d^3 +
    (-30954257/625000000)*d^5 +
    (-172821887/20000000000)*d^7 +
    (10940259/2000000000)*d^9 +
    (-77657307/160000000000)*d^11 +
    (-1529549/20000000000)*d^13

def factor4 (d : ℝ) :=
    (7355713/5000000000)*d^4 +
    (95837587/4000000000)*d^6 +
    (-32974593/4000000000)*d^8 +
    (847791/16000000000)*d^10 +
    (1529549/8000000000)*d^12

def factor5 (d : ℝ) :=
    (-23292263/2000000000)*d^5 +
    (25592793/5000000000)*d^7 +
    (5784327/8000000000)*d^9 +
    (-1529549/5000000000)*d^11

def factor6 (d : ℝ) :=
    (-1288983/1250000000)*d^6 +
    (-17506797/20000000000)*d^8 +
    (1529549/5000000000)*d^10

def factor7 (d : ℝ) :=
    (3374999/10000000000)*d^7 +
    (-218507/1250000000)*d^9

def factor8 (d : ℝ) :=
    (218507/5000000000)*d^8


def ZeroMean (v : ℝ → ℝ) := Integrable v noise ∧ (∫ z, v z ∂noise) = 0

theorem ZeroMean.add (hf : ZeroMean f) (hg : ZeroMean h) :
    ZeroMean (fun z => f z+h z) := by
  exact ⟨hf.1.add hg.1,by rw [integral_add hf.1 hg.1,hf.2,hg.2,add_zero]⟩

theorem ZeroMean.times (hf : ZeroMean f) (a : ℝ) :
    ZeroMean (fun z => a*f z) :=
  ⟨hf.1.const_mul _,by rw [integral_const_mul,hf.2,mul_zero]⟩

def centeredPower (n : ℕ) (z : ℝ) := z^(n+2)-(n+1:ℝ)*z^n

theorem zero_power (n : ℕ) : ZeroMean (centeredPower n) := by
  refine ⟨(Transfer.noise_int _).sub ((Transfer.noise_int _).const_mul _),?_⟩
  unfold centeredPower
  rw [integral_sub (Transfer.noise_int _) ((Transfer.noise_int _).const_mul _),
    integral_const_mul,Transfer.noise_rec,sub_self]

set_option maxRecDepth 14000 in
theorem margin_moment (d : ℝ) : Integrable (margin d) noise ∧
    (∫ z, margin d z ∂noise) = expected d := by
  have hz : ZeroMean (fun z => z) := Remote.centered_noise
  have he : (fun z => margin d z-expected d) =
      (fun z => factor1 d * z +
        factor2 d * centeredPower 0 z +
        factor3 d * centeredPower 1 z +
        factor4 d * centeredPower 2 z +
        factor5 d * centeredPower 3 z +
        factor6 d * centeredPower 4 z +
        factor7 d * centeredPower 5 z +
        factor8 d * centeredPower 6 z) := by
    funext z
    unfold margin upperPoly expected centeredPower factor1 factor2 factor3 factor4 factor5 factor6 factor7 factor8
    norm_num
    ring
  have hi : ZeroMean (fun z => margin d z-expected d) := by
    rw [he]
    exact ((((((((hz.times (factor1 d)).add ((zero_power 0).times (factor2 d))).add ((zero_power 1).times (factor3 d))).add ((zero_power 2).times (factor4 d))).add ((zero_power 3).times (factor5 d))).add ((zero_power 4).times (factor6 d))).add ((zero_power 5).times (factor7 d))).add ((zero_power 6).times (factor8 d)))
  have hj : Integrable (margin d) noise := by
    have ht := hi.1.add (integrable_const (expected d))
    simpa [Pi.add_def] using ht
  have hh := hi.2
  rw [integral_sub hj (integrable_const _),integral_const,probReal_univ,one_smul] at hh
  exact ⟨hj,sub_eq_zero.mp hh⟩

end Wits.Gaussian.Local.Low
end
end
