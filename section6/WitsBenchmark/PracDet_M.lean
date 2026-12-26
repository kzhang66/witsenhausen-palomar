/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracCost_M

@[expose] public section

/-! ### PracDet -/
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

set_option maxHeartbeats 15000000
set_option maxRecDepth 18000

theorem det_nn (hx : x ≤ 5) : 0 ≤ detP x := by
  have ht : 0 ≤ (2239909728943647/50000000000000)-x := by linarith
  have he : detP x =
      (4588647/50000000000) *
      ((2239909728943647/50000000000000)-x) *
      ((x-(-261678883432427/50000000000000))^2+(111063566519/100000000000000)) *
      ((x-(-257883571046081/100000000000000))^2+(2789124911913/100000000000000)) *
      ((x-(-31063585225571/50000000000000))^2+(1658912812419/50000000000000)) *
      ((x-(30257388812003/25000000000000))^2+(1339197310813/100000000000000)) *
      ((x-(189122521663559/100000000000000))^2+(164250682079959/2500000000000)) *
      ((x-(369062894909543/100000000000000))^2+(71884988319/50000000000000)) +
      (202500189616115231829271650988443833301561883255110617088773500897089691738166966423990334490326384284099637038346777106247272419689332492206605059724363630855938239/195312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*(x^0-x^1)^2 +
      (1633891814812993786298686802910681914080983362184961372572306312732512667482966265612480339934626533774277414215453740242866593559190741057/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*(x^1-x^2)^2 +
      (116503018489258831723554724036784512938272425441897736883700441507903893958582729517932845863385904483038850041/125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*(x^2+x^3)^2 +
      (5829842757436329901408782861123817723790806969549107967021871811062437579684793901/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*(x^3-x^4)^2 +
      (4180766911361511117024812623884762583683537563930407/10000000000000000000000000000000000000000000000000000000000000000000)*(x^4-x^5)^2 +
      (5320085904491126156587/1000000000000000000000000000000000000000)*(x^5-x^6)^2 +
      (97643321115066646113075976486490469340351797194061817903307202141898540993035155014662653538160117704832167735327927352527778510437833423510014696563795166339695203110076861255161119/9765625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*(x^0)^2 +
      (1951648133720928504869724705048666527610181841405120282088962084511019313054343322047601938439985159326733587918148106664335693283837510630848444912712996573869144061761/195312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*(x^1)^2 +
      (6247403784810024589486941676043797996706218842481390641705080412695125075724475365966086839328423073190928815031751489610579640006440809258943/625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*(x^2)^2 +
      (1249920801846308221633136818012976081726125861314156876430208247366683338802423703518921011535603468845516961149959/125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*(x^3)^2 +
      (999992096557468068905262630164380215707594341905888474520939659318105765562420315206099/100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)*(x^4)^2 +
      (99999992365668418674634297283766831428319918316462436069593/10000000000000000000000000000000000000000000000000000000000000000000)*(x^5)^2 +
      (9999999995188494895508873843413/1000000000000000000000000000000000000000)*(x^6)^2 := by
    unfold detP upperPoly trend denP numP
    ring
  rw [he]
  positivity

theorem far_nn (hx : 5 ≤ x) : 0 ≤ upperPoly x*(trend x+(1+x))-(trend x+0.62)^2 := by
  have hs : 0 ≤ x-5 := sub_nonneg.mpr hx
  have he : upperPoly x*(trend x+(1+x))-(trend x+0.62)^2 =
    (2654877728399/100000000000)*(x-5)^0 +
    (37188795179133/500000000000)*(x-5)^1 +
    (39616261089903/500000000000)*(x-5)^2 +
    (5415530634931/125000000000)*(x-5)^3 +
    (6862070207197/500000000000)*(x-5)^4 +
    (332564190061/125000000000)*(x-5)^5 +
    (32047337249/100000000000)*(x-5)^6 +
    (5859506767/250000000000)*(x-5)^7 +
    (477103211/500000000000)*(x-5)^8 +
    (4151633/250000000000)*(x-5)^9 := by
    unfold upperPoly trend
    ring
  rw [he]
  positivity

end Wits.Gaussian.Local.Low
end
end

/-! ### PracPade -/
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

theorem numP_deriv (x : ℝ) : HasDerivAt numP ((0*15120:ℝ)*x^0+(1*8400:ℝ)*x^0+(2*2100:ℝ)*x^1+(3*300:ℝ)*x^2+(4*25:ℝ)*x^3+(5*1:ℝ)*x^4) x := by
  unfold numP
  convert ((((((((hasDerivAt_id' x).pow 0).const_mul (15120:ℝ)).add (((hasDerivAt_id' x).pow 1).const_mul (8400:ℝ))).add (((hasDerivAt_id' x).pow 2).const_mul (2100:ℝ))).add (((hasDerivAt_id' x).pow 3).const_mul (300:ℝ))).add (((hasDerivAt_id' x).pow 4).const_mul (25:ℝ))).add (((hasDerivAt_id' x).pow 5).const_mul (1:ℝ))) using 1
  norm_num;ring

theorem denP_deriv (x : ℝ) : HasDerivAt denP ((0*15120:ℝ)*x^0+(1*-6720:ℝ)*x^0+(2*1260:ℝ)*x^1+(3*-120:ℝ)*x^2+(4*5:ℝ)*x^3) x := by
  unfold denP
  convert (((((((hasDerivAt_id' x).pow 0).const_mul (15120:ℝ)).add (((hasDerivAt_id' x).pow 1).const_mul (-6720:ℝ))).add (((hasDerivAt_id' x).pow 2).const_mul (1260:ℝ))).add (((hasDerivAt_id' x).pow 3).const_mul (-120:ℝ))).add (((hasDerivAt_id' x).pow 4).const_mul (5:ℝ))) using 1
  norm_num;ring

def ratioP (x : ℝ) := exp (-x) * (numP x / denP x)

theorem ratio_deriv (x : ℝ) :
    HasDerivAt ratioP (exp (-x)*(-5*x^9)/(denP x)^2) x := by
  have hv := den_pos x
  unfold ratioP
  refine HasDerivAt.congr_deriv ((((hasDerivAt_id' x).fun_neg.exp).fun_mul ((numP_deriv x).fun_div (denP_deriv x) hv.ne'))) (Eq.symm ?_)
  field_simp
  unfold numP denP
  ring

theorem pade_bound (x : ℝ) : numP x ≤ exp x * denP x := by
  have hd : Differentiable ℝ ratioP := fun x => (ratio_deriv x).differentiableAt
  have h0 : ratioP 0 = 1 := by norm_num [ratioP,numP,denP]
  have hi : ratioP x ≤ 1 := by
    rw [← h0]
    rcases le_total x 0 with h|h
    · have hm : MonotoneOn ratioP (Iic 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Iic _) hd.continuous.continuousOn hd.differentiableOn
        intro y hy
        have hy' := mem_Iic.mp (interior_subset hy)
        rw [(ratio_deriv y).deriv,show -5*y^9=5*(-y)^9 by ring]
        have hn := neg_nonneg.mpr hy'
        positivity
      exact hm (mem_Iic.mpr h) (mem_Iic.mpr le_rfl) h
    have hm : AntitoneOn ratioP (Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _) hd.continuous.continuousOn hd.differentiableOn
      intro y hy
      have hy' := mem_Ici.mp (interior_subset hy)
      rw [(ratio_deriv y).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))) (sq_nonneg _)
    exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  rw [ratioP,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one,div_le_iff₀ (den_pos _)] at hi
  exact hi

end Wits.Gaussian.Local.Low
end
end
