/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EZ
public import WitsBenchmark.EPa

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 50000
/-! Endpoint matrix, part 28: the raw columns in terms of the grid sums. -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
open V13.FixedPath V11 V13.Flow Phase Phase.Ellipse Phase.Hessian Phase.Hessian.Tight Inward.Reach.NodeBudget
variable {θ t x : ℝ} {v w : Fin 14 → ℝ}
theorem uf_pos : 0 < unitFactor := by unfold unitFactor; positivity
theorem gauss_gg (z : ℝ) : gauss z = unitFactor*gg z := rfl
theorem dens_eq (y : ℝ) : rDensity (moveM θ w) (moveU θ w) y = unitFactor*Dt (mR θ w) (uR θ w) y := by
  unfold rDensity rWeight Dt Wt mR uR
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [gauss_gg]; ring
theorem fit_eq (y : ℝ) : meshFitted θ w y = Mu (mR θ w) (uR θ w) y := by
  have h : meshMoment θ w y = unitFactor*∑ c, ∑ j, mR θ w c j*gg (y-uR θ w c j)*uR θ w c j := by
    unfold meshMoment meshFiltered mR uR; rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [gauss_gg]; simp only [id]; ring
  unfold meshFitted Mu; rw [h,dens_eq,mul_div_mul_left _ _ uf_pos.ne']
theorem bulk_eq (y : ℝ) (c : Fin 13) : meshBulk θ w y c = Jt (mR θ w) (uR θ w) y c := by
  have h : meshFiltered θ w c y (drow y (meshFitted θ w y)) = unitFactor*∑ j, mR θ w c j*(gg (y-uR θ w c j)*(1+(uR θ w c j-Mu (mR θ w) (uR θ w) y)*(y-uR θ w c j))) := by
    unfold meshFiltered; rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [fit_eq,gauss_gg]; unfold drow mR uR; ring
  unfold meshBulk Jt; rw [h,dens_eq,mul_div_mul_left _ _ uf_pos.ne']
theorem edge_eq' (y z : ℝ) (c : Fin 13) : meshEdge θ w y z c = sourcePdf z*((raised θ w c z-Mu (mR θ w) (uR θ w) y)*gg (y-raised θ w c z))/Dt (mR θ w) (uR θ w) y := by
  unfold meshEdge; rw [dens_eq,fit_eq]; unfold V13.Flow.E; rw [gauss_gg]
  rw [show sourcePdf z*((raised θ w c z-Mu (mR θ w) (uR θ w) y)*(unitFactor*gg (y-raised θ w c z))) = unitFactor*(sourcePdf z*((raised θ w c z-Mu (mR θ w) (uR θ w) y)*gg (y-raised θ w c z))) by ring,
    mul_div_mul_left _ _ uf_pos.ne']
def spd (θ : ℝ) (w : Fin 14 → ℝ) (l : Fin 11) : ℝ := sourcePdf (displaced θ w (freeIndex l))
def xr (θ : ℝ) (w : Fin 14 → ℝ) (i : Fin 13) (l : Fin 11) (c : Fin 13) : Fin 3 → ℝ :=
  ![qLift c l-qLift i l,if c = (adjacent l).succ then -(spd θ w l/Mr c) else 0,if c = (adjacent l).castSucc then spd θ w l/Mr c else 0]
theorem free_eq (l : Fin 11) : displaced θ w (freeIndex l) = seamPoint θ w (adjacent l) := by rw [← (free_cover l).2.2]; rfl
theorem end_L (j : Fin 12) : pointW (displaced θ w) j.succ (-1) = seamPoint θ w j := by norm_num [point_combo,seamPoint]
theorem end_R (j : Fin 12) : pointW (displaced θ w) j.castSucc 1 = seamPoint θ w j := by norm_num [point_combo,seamPoint]; (try rfl)
theorem cancel_M {s z D M : ℝ} (h : M ≠ 0) : s*z/D = s/M*(M*z/D) := by
  rw [div_mul_div_comm,mul_left_comm s M,mul_div_mul_left _ _ h]
theorem H_eq (hM : ∀ c, Mr c ≠ 0) (y : ℝ) (i : Fin 13) (l : Fin 11) : lam l*meshH θ w y i l = ∑ c, ∑ k, xr θ w i l c k*fnc (mR θ w) (uR θ w) Mr (UL θ w) (UR θ w) y c k := by
  have hl := (lam_pos l).ne'
  have e₁ : lam l*meshH θ w y i l = (∑ c, (qLift c l-qLift i l)*Jt (mR θ w) (uR θ w) y c)+
      (meshEdge θ w y (displaced θ w (freeIndex l)) (adjacent l).castSucc-meshEdge θ w y (displaced θ w (freeIndex l)) (adjacent l).succ) := by
    unfold meshH Ellipse.column
    simp only [bulk_eq]
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ hl,one_mul,mul_sum]
    congr 1
    exact sum_congr rfl fun c _ => by field_simp
  have e₂ : ∑ c, ∑ k, xr θ w i l c k*fnc (mR θ w) (uR θ w) Mr (UL θ w) (UR θ w) y c k = (∑ c, (qLift c l-qLift i l)*Jt (mR θ w) (uR θ w) y c)+
      ((∑ c, if c = (adjacent l).castSucc then spd θ w l/Mr c*fnc (mR θ w) (uR θ w) Mr (UL θ w) (UR θ w) y c 2 else 0)+
       (∑ c, if c = (adjacent l).succ then -(spd θ w l/Mr c)*fnc (mR θ w) (uR θ w) Mr (UL θ w) (UR θ w) y c 1 else 0)) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [Fin.sum_univ_three]
    have a₀ : xr θ w i l c 0 = qLift c l-qLift i l := rfl
    have a₁ : xr θ w i l c 1 = if c = (adjacent l).succ then -(spd θ w l/Mr c) else 0 := rfl
    have a₂ : xr θ w i l c 2 = if c = (adjacent l).castSucc then spd θ w l/Mr c else 0 := rfl
    have b₀ : fnc (mR θ w) (uR θ w) Mr (UL θ w) (UR θ w) y c 0 = Jt (mR θ w) (uR θ w) y c := rfl
    rw [a₀,a₁,a₂,b₀,ite_mul,ite_mul,zero_mul,zero_mul]; ring
  rw [e₁,e₂,sum_ite_eq' univ,sum_ite_eq' univ,if_pos (mem_univ _),if_pos (mem_univ _)]
  congr 1
  rw [sub_eq_add_neg]
  congr 1
  · have : fnc (mR θ w) (uR θ w) Mr (UL θ w) (UR θ w) y (adjacent l).castSucc 2 = Mr (adjacent l).castSucc*((UR θ w (adjacent l).castSucc-Mu (mR θ w) (uR θ w) y)*gg (y-UR θ w (adjacent l).castSucc))/Dt (mR θ w) (uR θ w) y := rfl
    rw [this,edge_eq',free_eq]; unfold UR spd; rw [end_R,free_eq]
    exact cancel_M (hM _)
  · have : fnc (mR θ w) (uR θ w) Mr (UL θ w) (UR θ w) y (adjacent l).succ 1 = Mr (adjacent l).succ*((UL θ w (adjacent l).succ-Mu (mR θ w) (uR θ w) y)*gg (y-UL θ w (adjacent l).succ))/Dt (mR θ w) (uR θ w) y := rfl
    rw [this,edge_eq',free_eq]; unfold UL spd; rw [end_L,free_eq]
    rw [neg_mul]; congr 1; exact cancel_M (hM _)
theorem obs_eq (f : ℝ → ℝ) : observe f = (∑ ν ∈ range 14251, f (yN ν))/125 := by
  unfold observe retained125
  congr 1
  refine sum_nbij' (fun k => (k+7125).toNat) (fun ν => (ν:ℤ)-7125) (fun k hk => ?_) (fun ν hν => ?_) (fun k hk => ?_) (fun ν hν => ?_) (fun k hk => ?_)
  · have := mem_Icc.mp hk; exact mem_range.mpr (by beta_reduce; omega)
  · have := mem_range.mp hν; exact mem_Icc.mpr (by beta_reduce; omega)
  · have := mem_Icc.mp hk; beta_reduce; omega
  · beta_reduce; omega
  · have := mem_Icc.mp hk
    have h : (((k+7125).toNat:ℕ):ℤ) = k+7125 := by omega
    have h : (((k+7125).toNat:ℕ):ℝ) = (k:ℝ)+7125 := by exact_mod_cast h
    congr 1; unfold grid125 yN; rw [h]; ring
/-- weighted combination of the grid sums -/
def WN (θ : ℝ) (w : Fin 14 → ℝ) (t : ℝ) (i : Fin 13) (l : Fin 11) : ℝ := ∑ c, ∑ k, xr θ w i l c k*SN (mR θ w) (uR θ w) (UL θ w) (UR θ w) t c k
def WE (θ : ℝ) (w : Fin 14 → ℝ) (t : ℝ) (i : Fin 13) (l : Fin 11) : ℝ := ∑ c, ∑ k, xr θ w i l c k*SE (mR θ w) (uR θ w) (UL θ w) (UR θ w) t c k
theorem swap_sum (x : Fin 13 → Fin 3 → ℝ) (g : ℕ → ℝ) (F : ℕ → Fin 13 → Fin 3 → ℝ) (R : Finset ℕ) :
    ∑ ν ∈ R, g ν*∑ c, ∑ k, x c k*F ν c k = ∑ c, ∑ k, x c k*∑ ν ∈ R, g ν*F ν c k := by
  simp only [mul_sum]
  rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]; exact sum_congr rfl fun k _ => sum_congr rfl fun ν _ => by ring
theorem node_rel (hM : ∀ c, Mr c ≠ 0) (i : Fin 13) (l : Fin 11) : lam l*rawG θ w i l t = 0.04*qLift i l-unitFactor/125*WN θ w t i l := by
  have hl := (lam_pos l).ne'
  have h : lam l*observe (meshTest θ w t i l true) = unitFactor/125*WN θ w t i l := by
    rw [obs_eq]; unfold WN SN
    rw [← swap_sum,mul_div_assoc',mul_sum,div_mul_eq_mul_div,mul_sum]
    congr 1; refine sum_congr rfl fun ν _ => ?_
    rw [← H_eq hM]
    have : meshTest θ w t i l true (yN ν) = unitFactor*ker (yN ν) (Mu (mR θ w) (uR θ w) (yN ν)) t*meshH θ w (yN ν) i l := by
      unfold meshTest kernelReal; rw [if_pos rfl,fit_eq]; unfold V13.Flow.D ker; rw [gauss_gg]; ring
    rw [this]; ring
  unfold rawG unitLift; rw [mul_sub,h]; congr 1; field_simp
theorem edge_rel (hM : ∀ c, Mr c ≠ 0) (i : Fin 13) (l : Fin 11) : lam l*rawB θ w i l x t = 0.04*(t-x)*qLift i l-unitFactor/125*WE θ w t i l := by
  have hl := (lam_pos l).ne'
  have h : lam l*observe (meshTest θ w t i l false) = unitFactor/125*WE θ w t i l := by
    rw [obs_eq]; unfold WE SE
    rw [← swap_sum,mul_div_assoc',mul_sum,div_mul_eq_mul_div,mul_sum]
    congr 1; refine sum_congr rfl fun ν _ => ?_
    rw [← H_eq hM]
    have : meshTest θ w t i l false (yN ν) = unitFactor*edg (yN ν) (Mu (mR θ w) (uR θ w) (yN ν)) t*meshH θ w (yN ν) i l := by
      unfold meshTest kernelReal; rw [if_neg (by decide),fit_eq]; unfold V13.Flow.E edg; rw [gauss_gg]; ring
    rw [this]; ring
  unfold rawB unitLift; rw [mul_sub,h]; congr 1; field_simp
theorem slope_rel : rawSlope θ w x t = 0.04*(t-x)+unitFactor/125*SS (mR θ w) (uR θ w) t := by
  unfold rawSlope; congr 1
  rw [obs_eq]; unfold SS; rw [div_mul_eq_mul_div,mul_sum]; congr 1
  refine sum_congr rfl fun ν _ => ?_
  unfold rowPart; rw [if_pos rfl,fit_eq]; unfold forceFactor slo; rw [gauss_gg]; ring
end Wits.Gaussian.V14.Red.EP
