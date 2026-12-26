/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracFlux

@[expose] public section

/-! ### PracCost -/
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

def bill (k l r H x : ℝ) :=
  H*k*(exp (k/(2*k-1)*r^2*x)/l+exp (k/(2*k-1)*(1-r)^2*x))

def EdgeOK (k l r H D x : ℝ) := bill k l r H x < x*D

theorem trial (hc : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (hl : 0 < l) (hk : 0 < 2*k-1) (r : ℝ)
    (hedge : bill k l r H ((u-a)^2) < (u-a)^2*sqrt (2*k-1)) :
    H < l*R h a + R h u := by
  have hp : 0 < k := by linarith
  let b := a+r*(u-a)
  obtain ⟨hi,he⟩ := flux_mass hp b
  obtain ⟨h1,h1'⟩ := squared_mass hk a b
  obtain ⟨h2,h2'⟩ := squared_mass hk u b
  have ht := energy (B := (exp (exponent k a b)/l+exp (exponent k u b))*(sqrt (2*k-1))⁻¹)
    (A := (u-a)*(sqrt k)⁻¹) (C := l*R h a+R h u) (by positivity) (by
      intro s
      have hh := paired hc hb hg hl (by norm_num : (0:ℝ)<1) hi h1 h2 s
      rw [he,h1',h2',one_mul] at hh
      apply le_trans _ hh
      exact le_of_eq (by ring))
  rw [show exponent k a b = k/(2*k-1)*r^2*(u-a)^2 by unfold exponent b;ring,
      show exponent k u b = k/(2*k-1)*(1-r)^2*(u-a)^2 by unfold exponent b;ring,
      mul_pow,inv_pow,Real.sq_sqrt hp.le,← div_eq_mul_inv,← div_eq_mul_inv] at ht
  have hs := Real.sqrt_pos.mpr hk
  rw [← mul_div_assoc,div_le_div_iff₀ hp hs] at ht
  by_contra! bad
  unfold bill at hedge
  have hn : 0 ≤ exp (k/(2*k-1)*r^2*(u-a)^2)/l + exp (k/(2*k-1)*(1-r)^2*(u-a)^2) :=
    by positivity
  linarith only [ht,hedge,mul_le_mul_of_nonneg_right bad (mul_nonneg hp.le hn)]

theorem convex_bill (hk : 0 < k) (hl : 0 < l) (hH : 0 ≤ H)
    (h1 : 0 ≤ α) (h2 : 0 ≤ β) (h3 : α+β = 1) (r x y : ℝ) :
    bill k l r H (α*x+β*y) ≤ α*bill k l r H x+β*bill k l r H y := by
  have h4 := convex_exp h1 h2 h3 (k/(2*k-1)*r^2) x y
  have h5 := convex_exp h1 h2 h3 (k/(2*k-1)*(1-r)^2) x y
  unfold bill
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right h4 hl.le) h5)
    (mul_nonneg hH hk.le))
  exact le_of_eq (by ring)

theorem interval_bill (hk : 0 < k) (hl : 0 < l) (hH : 0 ≤ H)
    (h1 : EdgeOK k l r H D x) (h2 : EdgeOK k l r H D y)
    (h3 : x ≤ z) (h4 : z ≤ y) : EdgeOK k l r H D z := by
  rcases h3.eq_or_lt with he|hx
  · exact he ▸ h1
  rcases h4.eq_or_lt with he|hy
  · exact he.symm ▸ h2
  let a := (y-z)/(y-x)
  let b := (z-x)/(y-x)
  have hp := sub_pos.mpr (hx.trans hy)
  have ha : 0 < a := div_pos (sub_pos.mpr hy) hp
  have hb : 0 < b := div_pos (sub_pos.mpr hx) hp
  have hs : a+b=1 := by unfold a b;field_simp; ring
  have he : a*x+b*y=z := by unfold a b;field_simp;ring
  unfold EdgeOK at *
  rw [← he]
  apply lt_of_le_of_lt (convex_bill hk hl hH ha.le hb.le hs _ _ _)
  linarith only [mul_lt_mul_of_pos_left h1 ha,mul_lt_mul_of_pos_left h2 hb]

theorem by_edges (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hl : 0 < l) (hk : 0 < 2*k-1) (hH : 0 ≤ H) (hD : D ≤ sqrt (2*k-1))
    (h1 : EdgeOK k l r H D L) (h2 : EdgeOK k l r H D U)
    (ha : L ≤ (u-a)^2) (hu : (u-a)^2 ≤ U) : H < l*R h a + R h u := by
  apply trial hc hb hg hl hk r
  exact lt_of_lt_of_le (interval_bill (by linarith) hl hH h1 h2 ha hu)
    (mul_le_mul_of_nonneg_left hD (sq_nonneg _))

theorem edge_cert (hk : 0 < 2*k-1) (hl : 0 < l) (hH : 0 ≤ H) (hx : 0 ≤ x)
    (h1 : k/(2*k-1)*r^2*x ≤ 8) (h2 : k/(2*k-1)*(1-r)^2*x ≤ 8)
    (he : H*k*(ex (k/(2*k-1)*r^2*x)/l+ex (k/(2*k-1)*(1-r)^2*x)) < x*D) :
    EdgeOK k l r H D x := by
  have hp : 0 < k := by linarith
  refine lt_of_le_of_lt ?_ he
  exact mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right (ex_bound (by positivity) h1) hl.le)
    (ex_bound (by positivity) h2)) (by positivity)

end Wits.Gaussian.Local.Low
end
end

/-! ### PracPoly -/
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

def upperPoly (x : ℝ) :=
    (11363798767/10000000000)*x^0 +
    (-5904246719/5000000000)*x^1 +
    (716415053/5000000000)*x^2 +
    (345457857/2500000000)*x^3 +
    (7355713/5000000000)*x^4 +
    (-23292263/2000000000)*x^5 +
    (-1288983/1250000000)*x^6 +
    (3374999/10000000000)*x^7 +
    (218507/5000000000)*x^8
def numP (x : ℝ) :=
    (15120)*x^0 +
    (8400)*x^1 +
    (2100)*x^2 +
    (300)*x^3 +
    (25)*x^4 +
    (1)*x^5
def denP (x : ℝ) :=
    (15120)*x^0 +
    (-6720)*x^1 +
    (1260)*x^2 +
    (-120)*x^3 +
    (5)*x^4
def trend (x : ℝ) := 0.8-0.62*x
def detP (x : ℝ) := upperPoly x*(trend x*denP x+numP x)-denP x*(trend x+0.62)^2
set_option maxHeartbeats 9500000
set_option maxRecDepth 12000
theorem upper_pos (x : ℝ) : 0 < upperPoly x := by
  have he : upperPoly x =
      (218457/5000000000) *
      ((x-(-616421334868463/100000000000000))^2+(164107614839499/100000000000000)) *
      ((x-(-301386293006759/100000000000000))^2+(81109558295691/10000000000000)) *
      ((x-(161573893433081/100000000000000))^2+(3456260018489/20000000000000)) *
      ((x-(370002233506031/100000000000000))^2+(1002886773573/50000000000000)) +
      (323070005488522002756580533791580594041173532508029041491477963435624609524732223423857990929/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*(x^0+x^1)^2 +
      (1235340704261200055874956976093519980462132697177842015840476257/25000000000000000000000000000000000000000000000000000000000000000000000000000000)*(x^1-x^2)^2 +
      (9063688271347900913582180362316273/2500000000000000000000000000000000000000000000000000)*(x^2-x^3)^2 +
      (21773/50000000000000000000000)*(x^3+x^4)^2 +
      (499999733456695467144280926823536018457845322199496333162063783834302459512015342340677852749687218938653160880967/50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*(x^0)^2 +
      (2499999854886007940166623091569052396761756429725391986881428660481307042159504641094776576142009071/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*(x^1)^2 +
      (249999993739988377029788832682040193588791968373182138026657984159523743/25000000000000000000000000000000000000000000000000000000000000000000000000000000)*(x^2)^2 +
      (25000000010093781782880403476617819637683727/2500000000000000000000000000000000000000000000000000)*(x^3)^2 +
      (499999999978227/50000000000000000000000)*(x^4)^2 := by
    unfold upperPoly
    ring
  rw [he]
  positivity

theorem den_pos (x : ℝ) : 0 < denP x := by
  have he : denP x =
      (499999999/100000000) *
      ((x-(32524632705641/6250000000000))^2+(134831893848197/4000000000000)) *
      ((x-(42475367444359/6250000000000))^2+(44493066693837/12500000000000)) +
      (152079057243580497306772775143/488281250000000000000000000000000000000000)*(x^0+x^1)^2 +
      (3/12500000000000000)*(x^1-x^2)^2 +
      (1525002889180610077798726874657318494462628583116161/152587890625000000000000000000000000000000000000000000000000)*(x^0)^2 +
      (4882669316748478420859972977224857/488281250000000000000000000000000000000000)*(x^1)^2 +
      (124999997/12500000000000000)*(x^2)^2 := by
    unfold denP
    ring
  rw [he]
  positivity

end Wits.Gaussian.Local.Low
end
end

/-! ### PracProduct -/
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

def coef (k l r s j : ℝ) :=
  (k*(r-j)^2+l*(s-j)^2-k*l*(r-s)^2)/(2*(k+l-1))

def off (k l r s j x : ℝ) :=
  exp (coef k l r s j*x)*(sqrt (k+l-1))⁻¹

theorem flux_product (hp : 0 < k+l-1) (r s j d : ℝ) :
    Integrable (fun z => flux k (r*d) z*flux l (s*d) z/φ (j*d) z) ∧
    (∫ z, flux k (r*d) z*flux l (s*d) z/φ (j*d) z) = off k l r s j (d^2) := by
  let b := (k*r+l*s-j)*d/(k+l-1)
  have he (z : ℝ) :
      -(k*(r*d-z)^2)/2+ -(l*(s*d-z)^2)/2 - (-((j*d-z)^2)/2) =
        coef k l r s j*d^2+ -((k+l-1)*(b-z)^2)/2 := by
    unfold coef b
    field_simp
    ring
  have hx (z : ℝ) :
      flux k (r*d) z*flux l (s*d) z/φ (j*d) z =
      exp (coef k l r s j*d^2)*flux (k+l-1) b z := by
    have := norm_pos
    rw [flux,flux,φ,normalize,W,flux,div_mul_eq_div_div,
      show unitFactor * exp (-(k*(r*d-z)^2)/2) * (unitFactor*exp (-(l*(s*d-z)^2)/2)) / unitFactor =
       unitFactor * (exp (-(k*(r*d-z)^2)/2)*exp (-(l*(s*d-z)^2)/2)) by field_simp;try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply];ring,
       ← Real.exp_add,mul_div_assoc,← Real.exp_sub,he,Real.exp_add]
    ring
  obtain ⟨hi,hi'⟩ := flux_mass hp b
  simp_rw [hx]
  rw [integral_const_mul,hi']
  exact ⟨hi.const_mul _,rfl⟩

def mix (d z : ℝ) := flux 2.25 (0.53*d) z+1.6*flux 6.25 (0.546*d) z

theorem mix_mass (d : ℝ) : Integrable (mix d) ∧ (∫ z, mix d z) = 98/75 := by
  obtain ⟨hi,hi'⟩ := flux_mass (by norm_num : (0:ℝ)<2.25) (0.53*d)
  obtain ⟨hj,hj'⟩ := flux_mass (by norm_num : (0:ℝ)<6.25) (0.546*d)
  refine ⟨hi.add (hj.const_mul _),?_⟩
  have hs : sqrt 2.25 = 1.5 := (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  have hs' : sqrt 6.25 = 2.5 := (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold mix
  rw [integral_add hi (hj.const_mul _),integral_const_mul,hi',hj',hs,hs']
  norm_num

def side (j x : ℝ) :=
  off 2.25 2.25 0.53 0.53 j x + 3.2*off 2.25 6.25 0.53 0.546 j x +
  2.56*off 6.25 6.25 0.546 0.546 j x

theorem side_mass (j d : ℝ) :
    Integrable (fun z => mix d z ^ 2/φ (j*d) z) ∧
      (∫ z, mix d z ^ 2/φ (j*d) z) = side j (d^2) := by
  obtain ⟨h1,h1'⟩ := flux_product (by norm_num : (0:ℝ)<2.25+2.25-1) 0.53 0.53 j d
  obtain ⟨h2,h2'⟩ := flux_product (by norm_num : (0:ℝ)<2.25+6.25-1) 0.53 0.546 j d
  obtain ⟨h3,h3'⟩ := flux_product (by norm_num : (0:ℝ)<6.25+6.25-1) 0.546 0.546 j d
  have he (z : ℝ) : mix d z ^ 2/φ (j*d) z =
      flux 2.25 (0.53*d) z*flux 2.25 (0.53*d) z/φ (j*d) z+
      3.2*(flux 2.25 (0.53*d) z*flux 6.25 (0.546*d) z/φ (j*d) z)+
      2.56*(flux 6.25 (0.546*d) z*flux 6.25 (0.546*d) z/φ (j*d) z) := by
    unfold mix;ring
  simp_rw [he]
  refine ⟨(h1.add (h2.const_mul 3.2)).add (h3.const_mul 2.56),?_⟩
  erw [integral_add (h1.add (h2.const_mul 3.2)) (h3.const_mul 2.56),
    integral_add h1 (h2.const_mul 3.2), integral_const_mul,integral_const_mul,
    h1',h2',h3']
  rfl

end Wits.Gaussian.Local.Low
end
end
