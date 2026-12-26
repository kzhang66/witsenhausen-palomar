/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Rows
public import WitsBenchmark.E18Trial

@[expose] public section

/-! Claim E.18. At a real phase the complex force of a coefficient table is the
force of the corresponding real family. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000
open Bernstein.Tables

variable {m : ℕ} {x : ℝ}

theorem rootTwo_unit : rootTwo = Bernstein.Arithmetic.unit := by
  rw [rootTwo,Bernstein.Arithmetic.unit,one_div]

theorem bell_real (t : ℝ) : Shape.bell t = (V13.Flow.gauss t:ℂ) := by
  rw [Shape.bell,V13.Flow.gauss,unitFactor,rootTwo]
  push_cast
  rfl

theorem slope_real (e t : ℝ) :
    Shape.slopeK e t = ((e*(1+e*t/2)*V13.Flow.gauss t:ℝ):ℂ) := by
  rw [Shape.slopeK,bell_real]; push_cast; rfl
theorem cost_real (e t : ℝ) : Shape.costK e t = ((e^2*V13.Flow.gauss t:ℝ):ℂ) := by
  rw [Shape.costK,bell_real]; push_cast; rfl

/-- An interval integral of a real function, seen in the complex numbers. -/
theorem cast_interval (f : ℝ → ℂ) (g : ℝ → ℝ) (a b : ℝ) (h : ∀ z, f z = (g z:ℂ)) :
    ∫ z in a..b, f z = ((∫ z in a..b, g z:ℝ):ℂ) := by
  simp only [h]
  exact intervalIntegral.integral_ofReal
theorem cast_line (f : ℝ → ℂ) (g : ℝ → ℝ) (h : ∀ y, f y = (g y:ℂ)) :
    ∫ y, f y = ((∫ y, g y:ℝ):ℂ) := by
  simp only [h]
  exact integral_ofReal

namespace Trial
variable (t : Trial m)

/-- The real family at a real phase. -/
def family (x : ℝ) : Family (m+1) :=
  ⟨x,t.rate,Outer.ordinate t.a+x*Outer.ordinate t.b,t.cuts,t.cells⟩

theorem cut_real (l : List ℤ) : dotC (fun k => T k x) 0 l = (cutPos x l:ℂ) := dot_real x 0 l
theorem vel_real (l : List ℤ) :
    (t.rate:ℂ)*dotC (fun k => D k x) 0 l = (cutVel x t.rate l:ℂ) := dot_tangent x t.rate 0 l

theorem blend_cast (u v z : ℝ) :
    ((1-(z:ℂ))*u+(1+(z:ℂ))*v)/2 = (blend u v z:ℂ) := by
  rw [blend]; push_cast; rfl

theorem input_real (i : Fin (m+1)) (z : ℝ) :
    t.shape.input i x z = ((t.family x).input i z:ℂ) := by
  change ((1-(z:ℂ))*_+(1+(z:ℂ))*_)/2 = _
  rw [cut_real,cut_real,blend_cast]
  rfl

theorem shift_real : t.shape.shift x = ((t.family x).shift:ℂ) := by
  change (Outer.ordinate t.a:ℂ)+x*(Outer.ordinate t.b:ℂ) = ((Outer.ordinate t.a+x*Outer.ordinate t.b:ℝ):ℂ)
  push_cast; rfl

theorem signal_real (i : Fin (m+1)) (z : ℝ) :
    t.shape.signal i x z = ((t.family x).r i z:ℂ) := by
  change polyC (fun k => T k x) (fun k => T k z) 0 (t.cells i)-t.shape.shift x = _
  rw [poly_real,shift_real,Family.r,Complex.ofReal_sub]
  rfl

theorem length_real (i : Fin (m+1)) : t.shape.length i x =
    ((cutPos x (t.cuts i.succ)-cutPos x (t.cuts i.castSucc):ℝ):ℂ) := by
  change dotC _ 0 _-dotC _ 0 _ = _
  rw [cut_real,cut_real,Complex.ofReal_sub]

theorem ell_real (i : Fin (m+1)) (z : ℝ) : t.shape.ell i x z =
    (physicalEll x t.rate z (t.cuts i.castSucc) (t.cuts i.succ) (t.cells i):ℂ) := by
  change (t.rate:ℂ)*polyC (fun k => D k x) (fun k => T k z) 0 (t.cells i)-
    2*(((1-(z:ℂ))*((t.rate:ℂ)*dotC (fun k => D k x) 0 (t.cuts i.castSucc))+
      (1+(z:ℂ))*((t.rate:ℂ)*dotC (fun k => D k x) 0 (t.cuts i.succ)))/2)/
      (dotC (fun k => T k x) 0 (t.cuts i.succ)-dotC (fun k => T k x) 0 (t.cuts i.castSucc))*
      polyC (fun k => T k x) (fun k => D k z) 0 (t.cells i) = _
  rw [vel_real,vel_real,blend_cast,cut_real,cut_real,physicalEll,ell,←velocity_real]
  push_cast
  rfl

theorem dens_real (i : Fin (m+1)) (z : ℝ) : t.shape.dens i x z =
    (Bernstein.Tables.density (cutPos x (t.cuts i.castSucc)) (cutPos x (t.cuts i.succ)) z:ℂ) := by
  rw [Shape.dens,length_real,input_real,Bernstein.Tables.density,Bernstein.Arithmetic.normal,rootTwo_unit]
  change _ = ((_*(Bernstein.Arithmetic.unit*Real.exp (-((t.family x).input i z/5)*
    ((t.family x).input i z/5)/2)):ℝ):ℂ)
  push_cast
  congr 3
  ring

theorem speed_real (k : Fin m) : t.shape.speed k x = ((t.family x).cutSpeed k:ℂ) :=
  t.vel_real _

theorem mass_real (k : Fin m) : t.shape.cutMass k x = ((t.family x).cutWeight k:ℂ) := by
  have h : (t.family x).input k.castSucc 1 = cutPos x (t.cuts k.castSucc.succ) := by
    change blend _ _ 1 = _
    unfold blend
    change ((1-1)*_+(1+1)*cutPos x (t.cuts k.castSucc.succ))/2 = _
    ring
  rw [Shape.cutMass,input_real,h,Family.cutWeight,Bernstein.Arithmetic.normal,rootTwo_unit]
  change _ = ((Bernstein.Arithmetic.unit*Real.exp (-(cutPos x (t.cuts k.castSucc.succ)/5)*
    (cutPos x (t.cuts k.castSucc.succ)/5)/2)/5:ℝ):ℂ)
  push_cast
  rw [mul_div_right_comm]
  congr 2
  ring

theorem weight_real (i : Fin (m+1)) (y z : ℝ) :
    t.shape.weight i x y z = ((t.family x).joint y i z:ℂ) := by
  rw [Shape.weight,dens_real,signal_real,←Complex.ofReal_sub,bell_real,Family.joint,
    Complex.ofReal_mul]
  rfl

theorem total_real (y : ℝ) : t.shape.total x y = ((t.family x).total y:ℂ) := by
  rw [Shape.total,Family.total,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => cast_interval _ _ _ _ fun z => t.weight_real i y z

theorem moment_real (y : ℝ) : t.shape.moment x y = ((t.family x).moment y:ℂ) := by
  rw [Shape.moment,Family.moment,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => cast_interval _ _ _ _ fun z => ?_
  rw [weight_real,signal_real,Complex.ofReal_mul]

theorem fit_real (y : ℝ) : t.shape.fit x y = ((t.family x).fit y:ℂ) := by
  rw [Shape.fit,Family.fit,total_real,moment_real,Complex.ofReal_div]

theorem gap_real (i : Fin (m+1)) (z : ℝ) : t.shape.gapC i x z =
    (((t.family x).r i z-((t.family x).input i z-(t.family x).shift):ℝ):ℂ) := by
  rw [Shape.gapC,signal_real,input_real,shift_real]; push_cast; rfl

theorem slope_point (i : Fin (m+1)) (y z : ℝ) :
    Shape.slopeK (t.shape.signal i x z-t.shape.fit x y) (y-t.shape.signal i x z) =
      ((((t.family x).r i z-(t.family x).fit y)*(1+((t.family x).r i z-(t.family x).fit y)*
        (y-(t.family x).r i z)/2)*V13.Flow.gauss (y-(t.family x).r i z):ℝ):ℂ) := by
  rw [signal_real,fit_real,←Complex.ofReal_sub,←Complex.ofReal_sub,slope_real]

theorem cost_point (i : Fin (m+1)) (y z : ℝ) : t.shape.cutRow i x y z =
      ((((t.family x).r i z-(t.family x).fit y)^2*V13.Flow.gauss (y-(t.family x).r i z):ℝ):ℂ) := by
  rw [Shape.cutRow,signal_real,fit_real,←Complex.ofReal_sub,←Complex.ofReal_sub,cost_real]

theorem row_real (i : Fin (m+1)) (z : ℝ) : t.shape.rowC i x z =
    (givenRow true (t.family x).fit x (t.family x).shift (t.cuts i.castSucc) (t.cuts i.succ)
      (t.cells i) z:ℂ) := by
  rw [Shape.rowC,gap_real,cast_line _ _ fun y => t.slope_point i y z]
  change _ = ((0.04*((t.family x).r i z-((t.family x).input i z-(t.family x).shift))+
    ∫ y, _:ℝ):ℂ)
  push_cast
  norm_num
  rfl

theorem costRow_real (i : Fin (m+1)) (z : ℝ) : t.shape.costC i x z =
    ((t.family x).cutCost (t.family x).fit i z:ℂ) := by
  rw [Shape.costC,gap_real,cast_line _ _ fun y => t.cost_point i y z]
  change _ = ((0.04*((t.family x).r i z-((t.family x).input i z-(t.family x).shift))^2+
    ∫ y, _:ℝ):ℂ)
  push_cast
  norm_num

/-- The full complex force at a real phase is the force of the real family. -/
theorem full_real {U : Set ℂ} {B : ℝ} {I : Set ℝ} {h : t.shape.Good U B} (hi : h.Inner I)
    (hx : x ∈ I) : t.shape.full x = ((t.family x).continuousForce:ℂ) := by
  rw [hi.full_split hx,Family.continuousForce,Complex.ofReal_add,Family.exactMaterial,
    Family.boundary,Complex.ofReal_sum,Complex.ofReal_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => cast_interval _ _ _ _ fun z => ?_
    rw [dens_real,ell_real,row_real]
    change _ = ((Bernstein.Tables.density (cutPos x (t.cuts i.castSucc)) (cutPos x (t.cuts i.succ)) z*
      (2*givenRow true (t.family x).fit x (t.family x).shift (t.cuts i.castSucc)
      (t.cuts i.succ) (t.cells i) z*physicalEll x t.rate z (t.cuts i.castSucc) (t.cuts i.succ)
      (t.cells i)):ℝ):ℂ)
    push_cast
    ring
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mass_real,speed_real,costRow_real,costRow_real]
  change _ = (((t.family x).cutWeight k*((t.family x).cutSpeed k*
    ((t.family x).cutCost (t.family x).fit k.castSucc 1-
      (t.family x).cutCost (t.family x).fit k.succ (-1))):ℝ):ℂ)
  push_cast
  ring

/-- The truncated force is real at a real phase. -/
theorem force_real (B : ℝ) : (t.shape.force B x).im = 0 := by
  have hl (y : ℝ) : ∃ r : ℝ, t.shape.line x y = (r:ℂ) := by
    refine ⟨(∑ i, ∫ z in (-1:ℝ)..1,
      Bernstein.Tables.density (cutPos x (t.cuts i.castSucc)) (cutPos x (t.cuts i.succ)) z*
        (2*physicalEll x t.rate z (t.cuts i.castSucc) (t.cuts i.succ) (t.cells i))*
        (((t.family x).r i z-(t.family x).fit y)*(1+((t.family x).r i z-(t.family x).fit y)*
          (y-(t.family x).r i z)/2)*V13.Flow.gauss (y-(t.family x).r i z)))+
      ∑ k : Fin m, (t.family x).cutWeight k*(t.family x).cutSpeed k*
        (((t.family x).r k.castSucc 1-(t.family x).fit y)^2*
            V13.Flow.gauss (y-(t.family x).r k.castSucc 1)-
          ((t.family x).r k.succ (-1)-(t.family x).fit y)^2*
            V13.Flow.gauss (y-(t.family x).r k.succ (-1))),?_⟩
    rw [Shape.line,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => cast_interval _ _ _ _ fun z => ?_
      rw [Shape.cellRow,dens_real,ell_real,slope_point]
      push_cast
      ring
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc := t.cost_point (x := x) k.succ y (-1)
    rw [mass_real,speed_real,cost_point,hc]
    push_cast
    ring
  choose r hr using hl
  have he : ∃ e : ℝ, t.shape.effort x = (e:ℂ) := by
    refine ⟨(∑ i, ∫ z in (-1:ℝ)..1,
      Bernstein.Tables.density (cutPos x (t.cuts i.castSucc)) (cutPos x (t.cuts i.succ)) z*
        (2*physicalEll x t.rate z (t.cuts i.castSucc) (t.cuts i.succ) (t.cells i))*
        (0.04*((t.family x).r i z-((t.family x).input i z-(t.family x).shift))))+
      ∑ k : Fin m, (t.family x).cutWeight k*(t.family x).cutSpeed k*
        (0.04*((t.family x).r k.castSucc 1-((t.family x).input k.castSucc 1-(t.family x).shift))^2-
          0.04*((t.family x).r k.succ (-1)-((t.family x).input k.succ (-1)-(t.family x).shift))^2),?_⟩
    rw [Shape.effort,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => cast_interval _ _ _ _ fun z => ?_
      rw [dens_real,ell_real,gap_real]
      push_cast
      norm_num
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc := t.gap_real (x := x) k.succ (-1)
    rw [mass_real,speed_real,gap_real,hc]
    push_cast
    norm_num
  obtain ⟨e,he⟩ := he
  rw [Shape.force,he,cast_interval _ r _ _ hr,←Complex.ofReal_add,Complex.ofReal_im]

end Trial
end Wits.Gaussian.V14.Interpolation.Extension
