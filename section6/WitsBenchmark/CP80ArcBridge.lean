/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP76ArcAnchor
public import WitsBenchmark.CP57Round_T_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial V13.FixedPath
set_option maxHeartbeats 24000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
set_option exponentiation.threshold 1200

def siteCap : Fin 12 → ℕ := ![25,16,15,14,27,27,27,14,15,16,17,8]
def siteCode : Fin 12 → ℤ := ![-36,-28,-20,-13,-7,0,7,13,20,28,36,44]

theorem bound_coeff : ∑ j, ruleCoeff j ≤ (2.01:ℝ) := by
  have hc : 100 * (∑ j, weightW j) ≤ 201 * meshScale := by decide +kernel
  have h := (Int.cast_le (R:=ℝ)).mpr hc
  push_cast at h
  unfold ruleCoeff
  rw [←Finset.sum_div,div_le_iff₀ ruleScale_pos]
  linarith only [h]

theorem cap_check (i : Fin 12) :
    4 * ((cuts i.succ).sum-(cuts i.castSucc).sum) ≤ (siteCap i:ℤ)*scale ∨
    (2 * ((cuts i.succ).sum-(cuts i.castSucc).sum) ≤ (siteCap i:ℤ)*scale ∧
      ((cuts i.succ).sum ≤ -9*(scale:ℤ) ∨ 9*(scale:ℤ) ≤ (cuts i.castSucc).sum)) := by
  revert i
  decide +kernel

theorem cap_real (i : Fin 12) :
    8*span i phase ≤ (siteCap i:ℝ) ∨
    (4*span i phase ≤ (siteCap i:ℝ) ∧
      (short phase i.succ ≤ -9 ∨ 9 ≤ short phase i.castSucc)) := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  unfold span short
  rw [edge,edge]
  unfold xs ordinate
  rcases cap_check i with h|⟨h,hr⟩
  · left
    have hh := (Int.cast_le (R:=ℝ)).mpr h
    push_cast at hh ⊢
    rw [←sub_div,div_div,←mul_div_assoc,div_le_iff₀ (mul_pos hs (by norm_num))]
    linarith only [hh]
  right
  constructor
  · have hh := (Int.cast_le (R:=ℝ)).mpr h
    push_cast at hh ⊢
    rw [←sub_div,div_div,←mul_div_assoc,div_le_iff₀ (mul_pos hs (by norm_num))]
    linarith only [hh]
  rcases hr with h|h
  · left
    rw [div_le_iff₀ hs]
    exact_mod_cast h
  right
  rw [le_div_iff₀ hs]
  exact_mod_cast h

theorem price_pdf (x : ℝ) :
    dens classical x ≤ 0.08 ∧ (9 ≤ |x| → dens classical x ≤ 0.04) := by
  rw [dens_eq rfl]
  change unitFactor/5 * Real.exp _ ≤ _ ∧ (_ → unitFactor/5 * Real.exp _ ≤ _)
  constructor
  · have he := Real.exp_le_one_iff.mpr (show -(x^2)/50 ≤ 0 by linarith only [sq_nonneg x])
    exact (mul_le_of_le_one_right (div_nonneg norm_pos.le (by norm_num)) he).trans
      (by linarith only [normal_hull.2])
  intro hx
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9) hx 2
  rw [sq_abs] at hh
  have ht : Real.exp (-(x^2)/50) ≤ 1/2 := by
    rw [neg_div, Real.exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [hh,Real.add_one_le_exp (x^2/50)])
  exact (mul_le_mul_of_nonneg_left ht (div_nonneg norm_pos.le (by norm_num))).trans
    (by linarith only [normal_hull.2])

theorem cap_row (i : Fin 12) (j : Fin 48) :
    mass (i,j) ≤ ruleCoeff j * ((siteCap i:ℝ)/100) := by
  have hz := z_size (i,j)
  have hs : 0 < span i phase := by unfold span;linarith only [pin_ok i]
  let x := X i phase (z (i,j))
  have h := price_pdf x
  refine mul_le_mul_of_nonneg_left ?_ (le_trans (by norm_num) (nodes_checked j).1.le)
  change span i phase * dens classical x ≤ _
  rcases cap_real i with h1|⟨h1,h2⟩
  · linarith only [h1,mul_le_mul_of_nonneg_left h.1 hs.le]
  have hv : 9 ≤ |x| := by
    have hw : |span i phase*z (i,j)| ≤ span i phase := by
      rw [abs_mul,abs_of_pos hs]
      exact mul_le_of_le_one_right hs.le hz
    have he : x = span i phase*z (i,j)+(short phase i.succ+short phase i.castSucc)/2 := rfl
    have hh : span i phase = (short phase i.succ-short phase i.castSucc)/2 := rfl
    rcases h2 with h2|h2
    · linarith only [he,hh,h2,(abs_le.mp hw).2,neg_le_abs x]
    · linarith only [he,hh,h2,(abs_le.mp hw).1,le_abs_self x]
  linarith only [h1,mul_le_mul_of_nonneg_left (h.2 hv) hs.le]

theorem site_total : ∑ k, mass k ≤ 5 := by
  rw [Fintype.sum_prod_type]
  apply le_trans (b:=∑ i : Fin 12, 2.01 * ((siteCap i:ℝ)/100))
  · apply Finset.sum_le_sum
    intro i _
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => cap_row i j)).trans
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right bound_coeff (by positivity)
  rw [←Finset.mul_sum,←Finset.sum_div,←Nat.cast_sum]
  rw [show (∑ i, siteCap i) = 221 by decide +kernel]
  norm_num

theorem site_near (i : Fin 12) (j : Fin 48) :
    |value (i,j)-(siteCode i:ℝ)| ≤ 1 := by
  have hn : ∀ i, |((cells i).headD []).sum-siteCode i*(scale:ℤ)|+
      (size List.sum (cells i).tail:ℤ) ≤ (scale:ℤ) := by decide +kernel
  have hp : 0 < (scale:ℝ) := by norm_num [scale]
  have h := (Int.cast_le (R:=ℝ)).mpr (hn i)
  push_cast at h
  have hbase (B : Polynomial) :
      evaluate (z (i,j)) (fun c : List ℤ => ordinate c.sum) 0 B =
      ordinate (B.headD []).sum + evaluate (z (i,j)) (fun c : List ℤ => ordinate c.sum) 1 B.tail := by
    cases B <;> simp [evaluate,ordinate,cheb]
  change |ys i (z (i,j)) - _| ≤ _
  rw [ys,hbase,add_sub_right_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add le_rfl (size_bound List.sum _ 1 (z_size (i,j)))).trans
  rw [ordinate,div_sub' hp.ne',abs_div,abs_of_pos hp,←add_div,div_le_iff₀ hp,one_mul]
  rw [mul_comm (scale:ℝ)]
  push_cast
  exact h

theorem site_cover {x : ℝ} (hx : |x| ≤ 44) :
    ∃ i : Fin 12, |x-value (i,47)| ≤ 5 ∨ (i = 0 ∧ |x-value (i,47)| ≤ 9) := by
  rcases le_or_gt x (-36) with h|h
  · have hw := abs_le.mp (site_near 0 47)
    rw [show siteCode 0 = -36 by decide] at hw
    push_cast at hw
    exact ⟨0,.inr ⟨rfl,abs_le.mpr ⟨by linarith only [hw.2,(abs_le.mp hx).1],
      by linarith only [hw.1,h]⟩⟩⟩
  have hr : ∀ i : Fin 11, siteCode i.succ-siteCode i.castSucc ≤ 8 := by decide +kernel
  obtain ⟨i,hl,hu⟩ := cross_nodes (n:=10) (x:=x) (fun i : Fin 12 => (siteCode i:ℝ))
    (by change ((-36:ℤ):ℝ) ≤ x;exact_mod_cast h.le)
    (by change ((44:ℤ):ℝ) ≥ x;exact_mod_cast (abs_le.mp hx).2)
  have hh := (Int.cast_le (R:=ℝ)).mpr (hr i)
  push_cast at hh
  rcases le_or_gt (x-siteCode i.castSucc) 4 with h1|h1
  · have hw := abs_le.mp (site_near i.castSucc 47)
    exact ⟨i.castSucc,.inl (abs_le.mpr ⟨by linarith only [hl,hw.2],by linarith only [h1,hw.1]⟩)⟩
  have hw := abs_le.mp (site_near i.succ 47)
  exact ⟨i.succ,.inl (abs_le.mpr ⟨by linarith only [h1,hw.2,hh],by linarith only [hu,hw.1]⟩)⟩


theorem first_source : |x0 (0,47)| ≤ 35 := by
  have h : -33 ≤ short phase 1 ∧ short phase 1 ≤ 0 := by
    unfold short
    rw [edge,xs,ordinate]
    have hs : 0 < (scale:ℝ) := by norm_num [scale]
    have hr : (-33:ℤ)*scale ≤ (cuts 1).sum ∧ (cuts 1).sum ≤ 0 := by decide +kernel
    rw [le_div_iff₀ hs,div_le_iff₀ hs,zero_mul]
    exact_mod_cast hr
  have hs : 0 ≤ span 0 phase := by unfold span;linarith only [pin_ok 0]
  have ht : span 0 phase ≤ 44 := by
    unfold span
    linarith only [(abs_le.mp (center_bound (0:Fin 12).succ)).2,
      (abs_le.mp (center_bound (0:Fin 12).castSucc)).1]
  have he : x0 (0,47) = short phase 1 - span 0 phase * (1-ruleNode 47) := by
    change span 0 phase * ruleNode 47 + (short phase 1+short phase 0)/2 = _
    change (short phase 1-short phase 0)/2*ruleNode 47 + _ =
      short phase 1 - (short phase 1-short phase 0)/2 * _
    ring
  have hu : 0 ≤ 1-ruleNode 47 := sub_nonneg.mpr (abs_le.mp (nodes_checked 47).2.le).2
  rw [he,abs_le]
  constructor
  · linarith only [h.1,mul_le_mul ht extreme_nodes.2.le hu (by norm_num)]
  · linarith only [h.2,mul_nonneg hs hu]

theorem covered_site {x : ℝ} (hx : |x| ≤ 44) :
    ∃ k : Site, Real.exp (-80) < mass k * V13.Flow.gauss (x-value k) := by
  obtain ⟨i,h⟩ := site_cover hx
  let k : Site := (i,47)
  refine ⟨k,?_⟩
  have hs : 0.5 < span i phase := by unfold span;linarith only [pin_ok i]
  have he : Real.exp (-11) < 0.001*(unitFactor/5)*unitFactor := by
    have hh : (2.718:ℝ)^11 ≤ Real.exp 11 := by simpa using exp_lower_nat 11
    rw [Real.exp_neg]
    refine (inv_anti₀ (by norm_num) hh).trans_lt ?_
    nlinarith only [normal_hull.1]
  have hw : 0.001 ≤ ruleCoeff 47*span i phase := by
    exact le_trans (by norm_num) (mul_le_mul (nodes_checked 47).1.le hs.le
      (by norm_num) (le_trans (by norm_num) (nodes_checked 47).1.le))
  have h1 := he.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw
    (div_nonneg norm_pos.le (by norm_num))) norm_pos.le)
  have hd : -80 ≤ -11+(-(x0 k)^2/50 - (x-value k)^2/2) := by
    rcases h with h|⟨hi,h⟩
    · have ha : |x0 k| ≤ 44 := (physical_bounds i (z_size k)).1
      have hh : |x-value k| ≤ 5 := h
      nlinarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hh).1,(abs_le.mp hh).2]
    · have ha : |x0 k| ≤ 35 := by unfold k;rw [hi];exact first_source
      have hh : |x-value k| ≤ 9 := h
      nlinarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hh).1,(abs_le.mp hh).2]
  refine (Real.exp_le_exp.mpr hd).trans_lt ?_
  rw [Real.exp_add,Real.exp_sub]
  refine (mul_lt_mul_of_pos_right h1 (by positivity)).trans_eq ?_
  rw [mass,dens_eq rfl,V13.Flow.gauss,Real.exp_neg]
  change _ = ruleCoeff 47 * (span i phase *
    (unitFactor/5 * Real.exp (-(x0 k)^2/50))) * _
  ring

theorem arc_strip : StripData mass value :=
  ⟨mass_pos,site_total,value_size,fun _ h => covered_site h⟩

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial V13.FixedPath V13.Discrete
set_option maxHeartbeats 21000000
set_option maxRecDepth 58000
set_option Elab.async false
set_option autoImplicit false

theorem receiver_line (y : ℝ) : cReceiver mass value y = (g y:ℂ) := by
  have hc (k : Site) : cWeight mass value y k = (joint k y:ℂ) := by
    rw [cWeight,←Complex.ofReal_sub,real_phi,joint,Complex.ofReal_mul]
  rw [cReceiver,cMoment,cDensity,g,first,prob,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_sum]
  simp only [hc,Complex.ofReal_mul]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

def meshPart (d : Bool) (k : Site) :=
  (∑ j ∈ retained135, rowPart d g (value k) (grid135 j))/135

theorem site_mesh (d : Bool) (k : Site) :
    |meshPart d k - ∫ y, rowPart d g (value k) y| ≤ 2.1e-30 := by
  let F := stripRow d mass value (value k)
  have h := PinAccuracy.strip_band arc_strip (value_size k) d
  have hf (y : ℝ) : F y = (rowPart d g (value k) y:ℂ) := by
    rw [show F y = stripRow d mass value (value k) y by rfl,stripRow,
      receiver_line,part_cast,integrandC]
  have he := (trapezoid h (by norm_num : (0:ℝ)<135) (by norm_num : (0:ℝ)<0.096)
    (by norm_num)).trans_lt PinAccuracy.mesh_135
  change ‖periodicSum F 135 0 - ∫ y : ℝ, F y‖ < _ at he
  simp_rw [hf] at he
  rw [integral_complex_ofReal] at he
  have hd : ‖periodicSum F 135 0 - (meshPart d k:ℂ)‖ < 1/10^42 := by
    rw [meshPart,←finite_real135 _ hf]
    refine omitted135 h (fun j hj => ?_)
    rw [hf,part_cast]
    exact row_decay (outside135 hj) (value_size k) (g_bound _) d
  rw [norm_sub_rev] at hd
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub]
  rw [←dist_eq_norm] at hd he ⊢
  exact (dist_triangle _ (periodicSum F 135 0) _).trans
    ((add_lt_add hd he).le.trans (by norm_num))

def combined (d : Bool) (k : Site) (a b : ℝ) :=
  if d then phaseQ k * a + 2 * phaseV k * b else a

theorem combined_row (d : Bool) (k : Site) (y : ℝ) :
    joint k y * chargeY d k (g y) y = mass k *
      combined d k (rowPart false g (value k) y) (rowPart true g (value k) y) := by
  cases d <;> simp only [joint,chargeY,factorY,combined,rowPart,forceFactor,
    lossFactor,Bool.false_eq_true,if_false,if_true] <;> ring

theorem combined_integral (d : Bool) (k : Site) :
    (∫ y, joint k y * chargeY d k (g y) y) = mass k *
      combined d k (∫ y, rowPart false g (value k) y)
        (∫ y, rowPart true g (value k) y) := by
  have hi (s : Bool) := V13.FixedPath.row_integrable g_cont.measurable g_bound (value_size k) s
  simp_rw [combined_row]
  rw [integral_const_mul]
  cases d
  · rfl
  simp only [combined,if_true]
  rw [integral_add ((hi false).const_mul _) ((hi true).const_mul _),
    integral_const_mul,integral_const_mul]

private theorem combined_no (k : Site) (a b : ℝ) : combined false k a b = a := rfl

theorem combined_error (d : Bool) (k : Site) :
    |combined d k (meshPart false k) (meshPart true k) -
      combined d k (∫ y, rowPart false g (value k) y)
        (∫ y, rowPart true g (value k) y)| ≤ 3e-29 := by
  cases d
  · rw [combined_no,combined_no]
    exact (site_mesh false k).trans (by norm_num)
  simp only [combined,if_true]
  rw [add_sub_add_comm,←mul_sub,←mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁ := mul_le_mul (phaseQ_size k) (site_mesh false k) (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left (phaseV_size k) (by norm_num : (0:ℝ) ≤ 2))
    (site_mesh true k) (abs_nonneg _) (by norm_num)
  exact (add_le_add h₁ h₂).trans (by norm_num)

def endMesh (d : Bool) :=
  totalFee d + ∑ k, mass k * combined d k (meshPart false k) (meshPart true k)

theorem endMesh_error (d : Bool) : |endMesh d-finite d| ≤ 1.5e-28 := by
  rw [endMesh,finite,add_sub_add_left_eq_sub]
  unfold observation
  rw [integral_finsetSum _ (fun k _ => row_integrable d k g_cont g_bound)]
  simp only [combined_integral]
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ k, mass k * 3e-29)
  · apply Finset.sum_le_sum
    intro k _
    rw [←mul_sub,abs_mul,abs_of_pos (mass_pos k)]
    exact mul_le_mul_of_nonneg_left (combined_error d k) (mass_pos k).le
  rw [←Finset.sum_mul]
  linarith only [site_total]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference Outer.Debit Outer.Debit.Moving.Trial Outer.Arc.Endpoint.Right
set_option maxHeartbeats 15000000
set_option maxRecDepth 42000
set_option Elab.async false
set_option autoImplicit false

theorem mesh_distance (d : Bool) {a : ℝ} (h : |a-endMesh d| ≤ 9e-25) :
    |a-end12 d| ≤ 1e-24 :=
  (abs_sub_le a (endMesh d) (end12 d)).trans
    ((add_le_add h (endMesh_error d)).trans (by norm_num))

theorem arc_from_mesh
    (first : ∀ t ∈ Icc (0:ℝ) phase, PhasePrices.Test arcCost t 1.7e-8)
    (next : ∀ t ∈ Icc phase (phase+0.070), PhasePrices.Test arcCost t 2.8e-8)
    (s : ∀ t ∈ Icc (0:ℝ) phase, full12 t 1e-12 1e-11)
    (r : ∀ t ∈ Icc phase (phase+0.070), full12 t 3e-12 3e-12)
    {a b : ℝ} (h₁ : |a-endMesh false| ≤ 9e-25) (h₂ : |b-endMesh true| ≤ 9e-25)
    (hp : 0.166922310095540764809620 ≤ a) (hv : b ∈ Icc (2.600001e-16:ℝ) 2.601999e-16) :
    ArcData :=
  arc_from_end12 first next s r (mesh_distance false h₁) (mesh_distance true h₂) hp hv
end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end
/-! The leftmost observation densities may be very small. The weighted
error below uses the normal equation for the posterior at each mesh point.
It does not require a lower bound for those densities. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial V13.FixedPath V13.Discrete
set_option maxHeartbeats 21000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
set_option exponentiation.threshold 1200
variable {i : Site} {k : ℤ} {f : ℤ → ℤ}

def roundedMass (i : Site) :=
  sf430 (ruleCoeff i.2 * span i.1 phase * val430 (source430 (x0 i)))
def roundedJoint (i : Site) (k : ℤ) :=
  val430 (roundedMass i) * val430 (mesh430 (sf430 (value i)) k)
def roundedSignal (i : Site) := val430 (sf430 (value i))

theorem rounded_mass_bound (i : Site) : |val430 (roundedMass i)-mass i| ≤ 1e-120 := by
  have hu : |x0 i| ≤ 44 := (physical_bounds i.1 (z_size i)).1
  have hp := phase_source (hu.trans (by norm_num : (44:ℝ) ≤ 50))
  have he : dens classical (x0 i) = sourcePdf (x0 i) := by
    rw [dens_eq rfl,sourcePdf,sourceShape,neg_div]
    rfl
  have hm : mass i = ruleCoeff i.2 * span i.1 phase * sourcePdf (x0 i) := by
    rw [←he,mul_assoc]
    rfl
  have hw : |ruleCoeff i.2| ≤ 2.01 :=
    (Finset.single_le_sum (f:=fun j => |ruleCoeff j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i.2)).trans weights_norm
  have hs : |span i.1 phase| ≤ 44 := by
    rw [span,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_sub (short phase i.1.succ) (short phase i.1.castSucc),
      center_bound i.1.succ, center_bound i.1.castSucc]
  rw [roundedMass,hm]
  refine (abs_sub_le _ (ruleCoeff i.2 * span i.1 phase * val430 (source430 (x0 i))) _).trans
    ((add_le_add (phase_width _) le_rfl).trans ?_)
  rw [←mul_sub,abs_mul,abs_mul]
  have hh := mul_le_mul (mul_le_mul hw hs (abs_nonneg _) (by norm_num))
    hp (abs_nonneg _) (by norm_num)
  linarith only [hh,eps430_tiny]

theorem xi_approx (i : Site) (hk : k ∈ retained135) :
    |val430 (mesh430 (sf430 (value i)) k) - V13.Flow.gauss (grid135 k - value i)| ≤ 1e-114 := by
  by_cases hn : distance135 (sf430 (value i)) k < 23*135
  · linarith only [kept_gaussian (mesh135_range hk) (value_size i) hn,eps430_tiny]
  rw [mesh430,if_neg hn,show val430 0 = 0 by simp [val430],zero_sub,
    abs_neg,abs_of_pos (gauss_pos _)]
  exact (removed_gaussian hn).le.trans (by norm_num)

theorem mass_upper (i : Site) : mass i ≤ 5 :=
  (Finset.single_le_sum (f:=mass) (fun k _ => (mass_pos k).le)
    (Finset.mem_univ i)).trans site_total

theorem rounded_joint_bound (i : Site) (hk : k ∈ retained135) :
    |roundedJoint i k-joint i (grid135 k)| ≤ 1e-113 := by
  let a := val430 (mesh430 (sf430 (value i)) k)
  rw [roundedJoint,joint]
  refine (abs_sub_le _ (mass i * a) _).trans ?_
  change |val430 (roundedMass i)*a-mass i*a|+|mass i*a-mass i*_| ≤ _
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul,abs_of_pos (mass_pos i),abs_of_nonneg
    (show 0 ≤ a from (kernel430_unit _ _).1)]
  have h₁ := mul_le_of_le_one_right (abs_nonneg (val430 (roundedMass i)-mass i)) (show a ≤ 1 from (kernel430_unit _ _).2)
  have h₂ := mul_le_mul (mass_upper i) (xi_approx i hk) (abs_nonneg _) (by norm_num)
  exact (add_le_add (h₁.trans (rounded_mass_bound i)) h₂).trans (by norm_num)

def siteResidual (f : ℤ → ℤ) (k : ℤ) : ℤ := ∑ i : Site,
  roundedMass i * mesh430 (sf430 (value i)) k * (sf430 (value i)-f k)

structure FitResidual (f : ℤ → ℤ) : Prop where
  size : ∀ k ∈ retained135, |val430 (f k)| ≤ 64
  moment : ∀ k ∈ retained135, |siteResidual f k| ≤ 5000*(d430:ℤ)^2

theorem residual_scaled (h : FitResidual f) (hk : k ∈ retained135) :
    |∑ i, roundedJoint i k * (roundedSignal i-val430 (f k))| ≤ 1e-120 := by
  have hh := (Int.cast_le (R:=ℝ)).mpr (h.moment k hk)
  have hp := d430_pos
  have he : ∑ i, roundedJoint i k * (roundedSignal i-val430 (f k)) =
      (siteResidual f k:ℝ)/(d430:ℝ)^3 := by
    rw [siteResidual,Int.cast_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold roundedJoint roundedSignal val430
    push_cast
    rw [←sub_div,div_mul_div_comm,div_mul_div_comm]
    ring
  rw [he,abs_div,abs_of_pos (by positivity : 0 < (d430:ℝ)^3),
    div_le_iff₀ (by positivity : 0 < (d430:ℝ)^3)]
  push_cast at hh
  exact hh.trans (by norm_num [d430])

theorem fit_delta_atom (h : FitResidual f) (hk : k ∈ retained135) (i : Site) :
    |joint i (grid135 k) * (value i-val430 (f k)) -
      roundedJoint i k * (roundedSignal i-val430 (f k))| ≤ 1e-110 := by
  let y := grid135 k
  let H := val430 (f k)
  have hu : |roundedSignal i-value i| ≤ 1e-120 :=
    (phase_width _).trans (eps430_tiny.le.trans (by norm_num))
  have hb : |roundedSignal i-H| ≤ 110 := by
    have ha : |roundedSignal i| ≤ 46 := by
      linarith only [hu,value_size i,abs_sub_abs_le_abs_sub (roundedSignal i) (value i)]
    exact (abs_sub _ _).trans ((add_le_add ha (h.size k hk)).trans (by norm_num))
  have hp : joint i y ≤ 6 := by
    have hw := rounded_joint_bound i hk
    have hr : val430 (roundedMass i) ≤ 5.1 := by
      linarith only [(abs_le.mp (rounded_mass_bound i)).2,mass_upper i]
    have he : roundedJoint i k ≤ 5.1 := by
      apply le_trans (mul_le_mul_of_nonneg_right hr (kernel430_unit _ _).1)
      exact mul_le_of_le_one_right (by norm_num) (kernel430_unit _ _).2
    unfold y
    linarith only [(abs_le.mp hw).1,he]
  refine (abs_sub_le _ (joint i y * (roundedSignal i-H)) _).trans ?_
  change |joint i y * (value i-H) - joint i y * (roundedSignal i-H)|+
    |joint i y * (roundedSignal i-H) - roundedJoint i k * (roundedSignal i-H)| ≤ _
  rw [←mul_sub,sub_sub_sub_cancel_right,←sub_mul,abs_mul,abs_mul,
    abs_of_pos (joint_pos i y),abs_sub_comm (value i),abs_sub_comm (joint i y)]
  exact (add_le_add (mul_le_mul hp hu (abs_nonneg _) (by norm_num))
    (mul_le_mul (rounded_joint_bound i hk) hb (abs_nonneg _) (by norm_num))).trans (by norm_num)

theorem weighted_fit (h : FitResidual f) (hk : k ∈ retained135) :
    prob (grid135 k) * |g (grid135 k)-val430 (f k)| ≤ 1e-106 := by
  let y := grid135 k
  let H := val430 (f k)
  have he : prob y * (g y-H) = ∑ i, joint i y*(value i-H) := by
    rw [g,mul_sub,mul_div_cancel₀ _ (prob_pos y).ne',prob,first,Finset.sum_mul,
      ←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [←abs_of_pos (prob_pos y),←abs_mul,he]
  have hh (a b : ℝ) : |a| ≤ |a-b|+|b| := by
    simpa only [sub_add_cancel] using abs_add_le (a-b) b
  refine (hh _ (∑ i, roundedJoint i k * (roundedSignal i-H))).trans ?_
  rw [←Finset.sum_sub_distrib]
  apply (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => fit_delta_atom h hk i)))
    (residual_scaled h hk)).trans
  norm_num [Site]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial V13.FixedPath V13.Discrete
set_option maxHeartbeats 19000000
set_option maxRecDepth 58000
set_option Elab.async false
set_option autoImplicit false
set_option exponentiation.threshold 1200
variable {k : ℤ} {f : ℤ → ℤ}

theorem atom_stability (s : Bool) {a b x y r : ℝ}
    (ha : |a| ≤ 110) (hb : |b| ≤ 90) (hx : |x| ≤ 106)
    (he : |a-b| ≤ r) (ht : |x-y| ≤ r) :
    |rowAtom s a x| ≤ 1e6 ∧ |rowAtom s a x-rowAtom s b y| ≤ 30000*r := by
  have hr := (abs_nonneg _).trans he
  have hq : |a^2-b^2| ≤ 200*r := by
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans ((add_le_add ha hb).trans (by norm_num)))
      he (abs_nonneg _) (by norm_num)
  have hA : |a^2| ≤ 12100 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans (by norm_num)
  cases s
  · simp only [rowAtom,Bool.false_eq_true,if_false]
    constructor <;> linarith only [hA,hr,hq]
  have hB : |b^2| ≤ 8100 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans (by norm_num)
  have hrw (d z : ℝ) : rowAtom true d z = d + d^2*z/2 := by rw [rowAtom,if_pos rfl];ring
  rw [hrw,hrw]
  constructor
  · apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul]
    linarith only [ha,mul_le_mul hA hx (abs_nonneg _) (by norm_num)]
  have hw : |a^2*x-b^2*y| ≤ 29300*r := by
    refine (abs_sub_le _ (b^2*x) _).trans ?_
    rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
    linarith only [mul_le_mul hq hx (abs_nonneg _) (by positivity),
      mul_le_mul hB ht (abs_nonneg _) (by norm_num)]
  rw [add_sub_add_comm,←sub_div]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [he,hw,hr]

def roundedAtom (s : Bool) (f : ℤ → ℤ) (i : Site) (k : ℤ) :=
  rowAtom s (roundedSignal i-val430 (f k)) (grid135 k-roundedSignal i) *
    val430 (mesh430 (sf430 (value i)) k)

def siteError (s : Bool) (f : ℤ → ℤ) (i : Site) (k : ℤ) :=
  val430 (roundedMass i) * roundedAtom s f i k -
    mass i * rowPart s g (value i) (grid135 k)

theorem atom_error (h : FitResidual f) (hk : k ∈ retained135) (s : Bool) (i : Site) :
    |siteError s f i k| ≤ 1e-107 + joint i (grid135 k) *
      (30000 * (|g (grid135 k)-val430 (f k)|+1e-120)) := by
  let u := value i
  let v := roundedSignal i
  let y := grid135 k
  let H := val430 (f k)
  have hu : |u| ≤ 45 := value_size i
  have hv : |v-u| ≤ 1e-120 := (phase_width _).trans
    (eps430_tiny.le.trans (by norm_num))
  have ha : |v| ≤ 46 := by
    linarith only [hu,hv,abs_sub_abs_le_abs_sub v u]
  have hb : |v-H| ≤ 110 := (abs_sub _ _).trans ((add_le_add ha (h.size k hk)).trans (by norm_num))
  have hc : |u-g y| ≤ 90 := (abs_sub _ _).trans ((add_le_add hu (g_bound y)).trans (by norm_num))
  have hx : |y-v| ≤ 106 := (abs_sub _ _).trans ((add_le_add (mesh135_range hk) ha).trans (by norm_num))
  have hd : |v-H-(u-g y)| ≤ |g y-H|+1e-120 := by
    rw [show v-H-(u-g y) = g y-H+(v-u) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hv)
  have ht : |y-v-(y-u)| ≤ |g y-H|+1e-120 := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact hv.trans (le_add_of_nonneg_left (abs_nonneg _))
  obtain ⟨he,hg⟩ := atom_stability s hb hc hx hd ht
  let a := rowAtom s (v-H) (y-v)
  let b := rowAtom s (u-g y) (y-u)
  have hh : siteError s f i k = roundedJoint i k*a - joint i y*b := by
    have hr : rowPart s g u y = b * V13.Flow.gauss (y-u) := by
      cases s <;> rfl
    unfold siteError roundedJoint roundedAtom joint
    change _ - mass i * rowPart s g u y = _
    rw [hr]
    unfold a H y v u
    ring
  rw [hh]
  refine (abs_sub_le _ (joint i y*a) _).trans ?_
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul,abs_of_pos (joint_pos i y)]
  exact add_le_add ((mul_le_mul (rounded_joint_bound i hk) he (abs_nonneg _)
    (by norm_num)).trans (by norm_num)) (mul_le_mul_of_nonneg_left hg (joint_pos i y).le)

theorem total_atom_error (h : FitResidual f) (hk : k ∈ retained135) (s : Bool) :
    ∑ i, |siteError s f i k| ≤ 1e-100 := by
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => atom_error h hk s i)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,←Finset.sum_mul,nsmul_eq_mul]
  have hu : prob (grid135 k) ≤ 4000 := by
    unfold prob
    apply le_trans (b:=∑ _ : Site,(5:ℝ))
    · apply Finset.sum_le_sum
      intro i _
      have hh : V13.Flow.gauss (grid135 k-value i) ≤ 1 :=
        (mul_le_of_le_one_right norm_pos.le
          (Real.exp_le_one_iff.mpr (by linarith only [sq_nonneg (grid135 k-value i)]))).trans
          (by linarith only [normal_hull.2])
      exact (mul_le_of_le_one_right (mass_pos _).le hh).trans (mass_upper i)
    norm_num [Site]
  rw [show (Finset.univ : Finset Site).card = 576 by norm_num [Site]]
  change (↑(576:ℕ) : ℝ)*1e-107 + prob (grid135 k) * _ ≤ _
  push_cast
  linarith only [hu,weighted_fit h hk]

def meshApprox (s : Bool) (f : ℤ → ℤ) (i : Site) :=
  (∑ k ∈ retained135, roundedAtom s f i k)/135

theorem mesh_collected (h : FitResidual f) (s : Bool) :
    ∑ i, |val430 (roundedMass i)*meshApprox s f i - mass i*meshPart s i| ≤ 1e-97 := by
  have he (i : Site) :
      |val430 (roundedMass i)*meshApprox s f i - mass i*meshPart s i| ≤
      (∑ k ∈ retained135, |siteError s f i k|)/135 := by
    rw [meshApprox,meshPart,←mul_div_assoc,←mul_div_assoc,←sub_div,abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<135),Finset.mul_sum,Finset.mul_sum,
      ←Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)).trans
  rw [←Finset.sum_div,Finset.sum_comm]
  apply (div_le_div_of_nonneg_right (Finset.sum_le_sum (s:=retained135)
    (fun _ hk => total_atom_error h hk s)) (by norm_num : (0:ℝ) ≤ 135)).trans
  rw [Finset.sum_const,mesh135_size,nsmul_eq_mul]
  norm_num
end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial V13.FixedPath V13.Discrete
open Reference.Rule (floor_divided)
open Phase
set_option maxHeartbeats 26000000
set_option maxRecDepth 58000
set_option Elab.async false
set_option autoImplicit false
set_option exponentiation.threshold 1200
variable {f : ℤ → ℤ}

def roundedRow (s : Bool) (f : ℤ → ℤ) (i : Site) :=
  row7 s f (sf430 (x0 i)) (sf430 (value i))
def chargeBase (s : Bool) (i : Site) :=
  0.04 * (if s then value i-x0 i else (value i-x0 i)^2)
def weightedRow (s : Bool) (f : ℤ → ℤ) (i : Site) :=
  val430 (roundedMass i) * val430 (roundedRow s f i)
def meshRow (s : Bool) (i : Site) :=
  mass i * (chargeBase s i + meshPart s i)

theorem ray_tally (s : Bool) (f : ℤ → ℤ) (i : Site) (k : ℤ) :
    ((mesh430 (sf430 (value i)) k * rowCoeff7 s f (sf430 (value i)) k : ℤ):ℝ)/
      (divisor430 s:ℝ) = roundedAtom s f i k / 135 * d430 := by
  have hp := d430_pos
  cases s <;> simp only [rowCoeff7,divisor430,roundedAtom,roundedSignal,rowAtom,grid135,
    val430,Bool.false_eq_true,if_false,if_true] <;> push_cast <;> field_simp <;> ring

theorem row_integer (s : Bool) (f : ℤ → ℤ) (i : Site) :
    roundedRow s f i =
      effort430 s (x0 i) (value i) + sf430 (meshApprox s f i) := by
  have hr : sf430 (meshApprox s f i) = ⌊meshApprox s f i * d430⌋ := rfl
  rw [roundedRow,row7,double7_eq,←floor_divided (divisor_pos s),hr,meshApprox,Int.cast_sum,
    Finset.sum_div,Finset.sum_div,Finset.sum_mul]
  simp only [ray_tally,effort430]

theorem row_integer_error (s : Bool) (f : ℤ → ℤ) (i : Site) :
    |val430 (roundedRow s f i) - (chargeBase s i + meshApprox s f i)| ≤ 1e-125 := by
  have hx : |x0 i| ≤ 50 := (physical_bounds i.1 (z_size i)).1.trans (by norm_num)
  rw [row_integer,phase_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (effort_budget s hx (value_size i))
    (phase_width _)).trans (by linarith only [eps430_tiny]))

theorem exact_difference (i : Site) : |value i-x0 i| ≤ 89 :=
  (abs_sub _ _).trans ((add_le_add (value_size i) (physical_bounds i.1 (z_size i)).1).trans
    (by norm_num))

theorem weighted_integer_error (h : FitResidual f) (s : Bool) (i : Site) :
    |weightedRow s f i-meshRow s i| ≤ 1e-96 := by
  have hc : |chargeBase s i| ≤ 400 := by
    cases s <;> simp only [chargeBase,Bool.false_eq_true,if_false,if_true,
      abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<0.04)]
    · linarith only [pow_le_pow_left₀ (abs_nonneg _) (exact_difference i) 2]
    · linarith only [exact_difference i]
  have hm : |val430 (roundedMass i)| ≤ 6 := by
    have hp := abs_sub_abs_le_abs_sub (val430 (roundedMass i)) (mass i)
    rw [abs_of_pos (mass_pos i)] at hp
    linarith only [hp,rounded_mass_bound i,mass_upper i]
  have hi : |val430 (roundedMass i)*meshApprox s f i - mass i*meshPart s i| ≤ 1e-97 :=
    (Finset.single_le_sum
      (f:=fun j => |val430 (roundedMass j)*meshApprox s f j - mass j*meshPart s j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (mesh_collected h s)
  rw [weightedRow,meshRow]
  refine (abs_sub_le _ (val430 (roundedMass i) * (chargeBase s i+meshApprox s f i)) _).trans ?_
  rw [←mul_sub,abs_mul,mul_add (val430 (roundedMass i)) (chargeBase s i),
    mul_add (mass i), add_sub_add_comm,←sub_mul]
  refine (add_le_add (mul_le_mul hm (row_integer_error s f i) (abs_nonneg _) (by norm_num))
    ((abs_add_le _ _).trans (add_le_add ?_ hi))).trans (by norm_num :
      (6:ℝ)*1e-125+(1e-120*400+1e-97) ≤ 1e-96)
  rw [abs_mul]
  exact mul_le_mul (rounded_mass_bound i) hc (abs_nonneg _) (by norm_num)

def endRationalRow (f : ℤ → ℤ) (d : Bool) (i : Site) :=
  if d then phaseQ i * weightedRow false f i + 2*phaseV i * weightedRow true f i -
    0.08*tx i*(value i-x0 i)*val430 (roundedMass i)
  else weightedRow false f i
def endRational (f : ℤ → ℤ) (d : Bool) := ∑ i, endRationalRow f d i

theorem rational_row_error (h : FitResidual f) (d : Bool) (i : Site) :
    |endRationalRow f d i - (mass i * fee d i + mass i *
      combined d i (meshPart false i) (meshPart true i))| ≤ 1e-94 := by
  cases d
  · have he : mass i * fee false i + mass i *
        combined false i (meshPart false i) (meshPart true i) = meshRow false i := by
      simp only [meshRow,chargeBase,fee,combined,Bool.false_eq_true,if_false,mul_add]
    rw [he]
    exact (weighted_integer_error h false i).trans (by norm_num)
  have he : endRationalRow f true i - (mass i * fee true i + mass i *
      combined true i (meshPart false i) (meshPart true i)) =
      phaseQ i * (weightedRow false f i-meshRow false i) +
      2*phaseV i * (weightedRow true f i-meshRow true i) -
      0.08*tx i*(value i-x0 i)*(val430 (roundedMass i)-mass i) := by
    simp only [endRationalRow,fee,combined,meshRow,chargeBase,Bool.false_eq_true,if_false,if_true]
    ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by norm_num : (0:ℝ)<0.08)]
  have hc := mul_le_mul (phaseQ_size i) (weighted_integer_error h false i)
    (abs_nonneg _) (by norm_num)
  have hv := mul_le_mul (mul_le_mul_of_nonneg_left (phaseV_size i) (by norm_num : (0:ℝ) ≤ 2))
    (weighted_integer_error h true i) (abs_nonneg _) (by norm_num)
  have hx : |tx i| ≤ 1.34 := (physical_bounds i.1 (z_size i)).2.1
  have hd := mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 0.08))
    (exact_difference i) (abs_nonneg _) (by norm_num))
    (rounded_mass_bound i) (abs_nonneg _) (by norm_num)
  exact (add_le_add (add_le_add hc hv) hd).trans (by norm_num)

theorem rational_error (h : FitResidual f) (d : Bool) :
    |endRational f d - endMesh d| ≤ 1e-90 := by
  rw [endRational,endMesh,totalFee,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => rational_row_error h d i)).trans
    (by norm_num [Site])

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference Outer.Debit Outer.Debit.Moving.Trial Outer.Arc.Endpoint.Right
set_option maxHeartbeats 15000000
set_option maxRecDepth 42000
set_option Elab.async false
set_option autoImplicit false

theorem arc_from_rational
    (first : ∀ t ∈ Icc (0:ℝ) phase, PhasePrices.Test arcCost t 1.7e-8)
    (next : ∀ t ∈ Icc phase (phase+0.070), PhasePrices.Test arcCost t 2.8e-8)
    (s : ∀ t ∈ Icc (0:ℝ) phase, full12 t 1e-12 1e-11)
    (r : ∀ t ∈ Icc phase (phase+0.070), full12 t 3e-12 3e-12)
    {f : ℤ → ℤ} (h : FitResidual f)
    (hp : 0.166922310095540764809620 ≤ endRational f false)
    (hv : endRational f true ∈ Icc (2.600001e-16:ℝ) 2.601999e-16) :
    ArcData :=
  arc_from_mesh first next s r ((rational_error h false).trans (by norm_num))
    ((rational_error h true).trans (by norm_num)) hp hv

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end
/-! The additional left row has one unit of mass at precision 2^430.
Only the receiver check uses it. Its entire contribution to the fitted
normal equation is included in the residual estimate. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial V13.FixedPath V13.Discrete
open Phase
set_option maxHeartbeats 26000000
set_option maxRecDepth 58000
set_option Elab.async false
set_option autoImplicit false
set_option exponentiation.threshold 3000

abbrev EndTargets := Bool → Site → ℤ
def headRow (a : ℤ) : Fields7 := ⟨0,-45*(d430:ℤ),1,false,a⟩
def siteRow (s : Bool) (v : EndTargets) (i : Site) : Fields7 :=
  ⟨sf430 (x0 i),sf430 (value i),if s then roundedMass i else 0,s,v s i⟩
def siteBoard (s : Bool) (v : EndTargets) :=
  (List.ofFn (fun i => List.ofFn (fun j => siteRow s v (i,j)))).flatten

theorem site_mem (s : Bool) (v : EndTargets) (i : Site) : siteRow s v i ∈ siteBoard s v :=
  List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i.1,rfl⟩,List.mem_ofFn.mpr ⟨i.2,rfl⟩⟩

theorem board_total (v : EndTargets) (a : ℤ) (F : Fields7 → ℤ) :
    ((headRow a :: siteBoard true v).map F).sum =
      F (headRow a) + ∑ i, F (siteRow true v i) := by
  simp only [siteBoard,List.map_cons,List.sum_cons,List.map_flatten,List.sum_flatten,
    List.map_map,List.map_ofFn,Fintype.sum_prod_type,List.sum_ofFn,Function.comp_def]

variable {rows : List RayRow} {v : EndTargets} {a : ℤ} {d H K : ℕ}

theorem sums_residual (hh : rows.map fields7 = headRow a :: siteBoard true v)
    (f : ℤ → ℤ) (k : ℤ) :
    (rows.map (weightedS7 (rowMesh7 k))).sum -
      f k * (rows.map (measured7 (rowMesh7 k))).sum =
    mesh7 (-45*(d430:ℤ)) k * (-45*d430-f k) + siteResidual f k := by
  let G (p : Fields7) := mesh7 p.u k * p.m
  let T (p : Fields7) := G p * p.u
  have h₁ := board_total v a G
  have h₂ := board_total v a T
  rw [←hh,List.map_map] at h₁ h₂
  change (rows.map (measured7 (rowMesh7 k))).sum = _ at h₁
  change (rows.map (weightedS7 (rowMesh7 k))).sum = _ at h₂
  rw [h₁,h₂,mul_add,add_sub_add_comm,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply congrArg₂ (· + ·)
  · simp only [G,T,headRow];ring
  unfold siteResidual
  apply Finset.sum_congr rfl
  intro i _
  simp only [T,G,siteRow,if_true,mesh7_eq]
  ring

theorem sum_ceiling (f : RayRow → ℤ) (b : ℤ) (hf : ∀ p ∈ rows, f p ≤ b) :
    (rows.map f).sum ≤ rows.length*b := by
  induction rows with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact add_le_add (ih (fun q h => hf q (List.mem_cons_of_mem _ h))) (hf p (by simp))

theorem sum_density_cap (hc : ledger7 attenuation.toNat H K rows d)
    (hs : rows.length ≤ 648) (k : ℤ) :
    (rows.map (measured7 (rowMesh7 k))).sum ≤ 648*(d430:ℤ)^2 := by
  apply (sum_ceiling _ ((d430:ℤ)^2) ?_).trans
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (sq_nonneg _)
  intro p hp
  have h := (domain7 (hc.2 p hp).1).2.2.2.2
  rw [measured7,rowMesh7,pow_two]
  exact mul_le_mul_of_nonneg_right (mesh_le7 p.u k (weights7_bound _)) (Int.natCast_nonneg _)
    |>.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (Int.natCast_nonneg _))

theorem abs_restored (hr : receiverCheck7 d = (H,K,true)) (k : ℤ) :
    |restored7 (recovered7 d) k| ≤ 64*(d430:ℤ) := by
  have hk := (receiver7_ok hr).2.2.1 k
  have h : (recovered7 d k:ℤ) ≤ 128*(d430:ℤ) := Int.ofNat_le.mpr hk
  rw [restored7,abs_le]
  change -(64*(d430:ℤ)) ≤ _-64*d430 ∧ _-64*d430 ≤ 64*(d430:ℤ)
  constructor <;> linarith only [h,Int.natCast_nonneg (recovered7 d k)]

theorem dummy_cap (hr : receiverCheck7 d = (H,K,true)) (k : ℤ) :
    |mesh7 (-45*(d430:ℤ)) k * (-45*d430-restored7 (recovered7 d) k)| ≤
      109*(d430:ℤ)^2 := by
  have hp : 0 ≤ (d430:ℤ) := Int.natCast_nonneg _
  have hm : 0 ≤ mesh7 (-45*(d430:ℤ)) k := by
    have hw := (kernel430_unit (-45*(d430:ℤ)) k).1
    rw [mesh7_eq,val430,le_div_iff₀ d430_pos,zero_mul] at hw
    exact_mod_cast hw
  rw [abs_mul,abs_of_nonneg hm]
  have hs := abs_le.mp (abs_restored hr k)
  have he : |-45*d430-restored7 (recovered7 d) k| ≤ 109*(d430:ℤ) := by
    rw [abs_le]
    constructor <;> linarith only [hs.1,hs.2,hp]
  exact (mul_le_mul (mesh_le7 _ _ (weights7_bound _)) he (abs_nonneg _) hp).trans_eq (by
    change (d430:ℤ) * _ = _
    ring)

theorem packed_fit (hi : checkedList7 rows (headRow a :: siteBoard true v))
    (hs : rows.length ≤ 648) (hc : ledger7 attenuation.toNat H K rows d)
    (hr : receiverCheck7 d = (H,K,true)) :
    FitResidual (restored7 (recovered7 d)) := by
  constructor
  · intro k _
    rw [val430,abs_div,abs_of_pos d430_pos,div_le_iff₀ d430_pos]
    exact_mod_cast abs_restored hr k
  intro k hk
  have hseed : ∀ p ∈ rows, isSeed7 p :=
    fun p h => by unfold isSeed7;exact of_decide_eq_true (List.all_eq_true.mp hi.2 p h)
  obtain ⟨hd,hm⟩ := reads_eq7 hs hc hseed weights7_bound hk
  obtain ⟨_,hl,hu⟩ := receiver7_ineq ((receiver7_ok hr).2.2.2 k hk) hk hd hm
  have he := sums_residual hi.1 (restored7 (recovered7 d)) k
  have hw := abs_le.mp (dummy_cap hr k)
  have hj := sum_density_cap hc hs k
  rw [abs_le]
  constructor <;> linarith only [hl,hu,he,hw.1,hw.2,hj,sq_nonneg (d430:ℤ)]

theorem restored_rows {b : List Fields7} {s : Bool} (hi : checkedList7 rows b)
    (hs : ∀ i, siteRow s v i ∈ b) (hc : ∀ p ∈ rows, passes7 attenuation.toNat H K p)
    (hr : receiverCheck7 d = (H,K,true)) (i : Site) :
    roundedRow s (restored7 (recovered7 d)) i = v s i := by
  have hh := hs i
  rw [←hi.1] at hh
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hh
  obtain ⟨hH,hK,hsize,_⟩ := receiver7_ok hr
  have hseed : isSeed7 p := by
    unfold isSeed7
    exact of_decide_eq_true (List.all_eq_true.mp hi.2 p hp)
  have hv := domain7 (hc p hp).1
  have ha := (hc p hp).2
  rw [hH,hK] at ha
  have hex := (charge_row p hseed (weights7_bound _) hsize hv.1 hv.2.1).symm.trans ha
  change row7 (fields7 p).q (restored7 (recovered7 d)) (fields7 p).x (fields7 p).u =
    (fields7 p).target at hex
  rw [he] at hex
  exact hex

theorem restored_estimator {cost : List RayRow}
    (hi : checkedList7 rows (headRow a :: siteBoard true v)) (hs : rows.length ≤ 648)
    (hc : ledger7 attenuation.toNat H K rows d) (hr : receiverCheck7 d = (H,K,true))
    (hi' : checkedList7 cost (siteBoard false v))
    (hc' : ∀ p ∈ cost, passes7 attenuation.toNat H K p) :
    ∃ f, FitResidual f ∧ ∀ s i, roundedRow s f i = v s i := by
  refine ⟨_,packed_fit hi hs hc hr,?_⟩
  intro s
  cases s
  · exact restored_rows hi' (site_mem false v) hc' hr
  exact restored_rows hi (fun i => List.mem_cons_of_mem _ (site_mem true v i)) hc.2 hr

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end
/-! The twelve-cell values and velocities at d are exact rationals. Use
the same root and weight integers as the other phase packets. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial V13.FixedPath
open Phase
set_option maxHeartbeats 26000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
set_option exponentiation.threshold 3600

def widthN (i : Fin 12) := (cuts i.succ).sum - (cuts i.castSucc).sum
def rateD : ℤ := 329462462351828166
def rateN : ℤ := 200000000000000000
def slopeN (i : Fin 12) := ((power 0 (cuts i.succ))-(power 0 (cuts i.castSucc))) * rateN
def sourceD : ℤ := 2*scale*meshScale
def signalD : ℤ := scale * meshScale^10
def sourceN (k : Site) :=
  widthN k.1 * rootW k.2 + ((cuts k.1.succ).sum+(cuts k.1.castSucc).sum)*meshScale
def sourceSlopeN (k : Site) :=
  slopeN k.1 * rootW k.2 +
    (power 0 (cuts k.1.succ)+power 0 (cuts k.1.castSucc))*rateN*meshScale

def termN (f : List ℤ → ℤ) (x : ℤ) (n : ℕ) : Polynomial → ℤ
  | [] => 0
  | c::cs => f c * ct x meshScale n * meshScale^(10-n) + termN f x (n+1) cs

def signalN (k : Site) := termN List.sum (rootW k.2) 0 (cells k.1)
def signalSlopeN (k : Site) := termN (power 0) (rootW k.2) 0 (cells k.1)*rateN
def massN (k : Site) :=
  rawSource (sourceN k) sourceD * widthN k.1 * weightW k.2 / sourceD

theorem widthN_pos : ∀ i, 0 < widthN i := by decide +kernel
theorem rateD_pos : 0 < rateD := by decide
theorem sourceD_pos : 0 < sourceD := by decide +kernel
theorem signalD_pos : 0 < signalD := by decide +kernel
theorem cell_size : ∀ i, (cells i).length ≤ 11 := by decide +kernel

theorem matchT (n : ℕ) (x : ℝ) : V13.FixedPath.cheb n x = Outer.cheb n x := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ => rw [V13.FixedPath.cheb,Outer.cheb,h₀,h₁]

theorem termN_real (f : List ℤ → ℤ) (x : ℤ) (n : ℕ) (B : Polynomial)
    (hn : B.length+n ≤ 11) :
    (termN f x n B:ℝ) = evaluate (x/(meshScale:ℝ)) (fun c => ordinate (f c)) n B * signalD := by
  induction B generalizing n with
  | nil => simp [termN,evaluate]
  | cons c B ih =>
    simp only [List.length_cons] at hn
    rw [termN,Int.cast_add,evaluate,add_mul,ih _ (by omega)]
    congr 1
    have h : (meshScale:ℝ)^10 = (meshScale:ℝ)^n * (meshScale:ℝ)^(10-n) := by
      rw [←pow_add,Nat.add_sub_of_le (by omega)]
    rw [Int.cast_mul,Int.cast_mul,Int.cast_pow,ct_eq _ _ mesh_pos,matchT,ordinate,
      signalD,Int.cast_mul,Int.cast_pow,Int.cast_natCast,h]
    have hs : 0 < (scale:ℝ) := by norm_num [scale]
    field_simp

theorem sourceN_real (k : Site) : x0 k = (sourceN k:ℝ)/sourceD := by
  unfold x0 X mid span short
  rw [edge,edge,z,ruleNode,xs,xs,ordinate,ordinate,
    sourceN,widthN,sourceD]
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hm : 0 < (meshScale:ℝ) := by exact_mod_cast mesh_pos
  push_cast
  field_simp

theorem signalN_real (k : Site) : value k = (signalN k:ℝ)/signalD := by
  rw [signalN,termN_real _ _ _ _ (cell_size _),mul_div_cancel_right₀ _
    (show (signalD:ℝ) ≠ 0 by exact_mod_cast signalD_pos.ne')]
  rfl

theorem sourceSlopeN_real (k : Site) : tx k = (sourceSlopeN k:ℝ)/(sourceD*rateD:ℤ) := by
  rw [tx,xRate,widthRate,midRate,ds,ds,ordinate,ordinate,z,ruleNode,
    sourceSlopeN,slopeN,sourceD]
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hm : 0 < (meshScale:ℝ) := by exact_mod_cast mesh_pos
  have hr : 0 < (rateD:ℝ) := by exact_mod_cast rateD_pos
  rw [show factor = (rateN:ℝ)/rateD by norm_num [factor,rateN,rateD]]
  push_cast
  field_simp

theorem signalSlopeN_real (k : Site) :
    phaseV k = (signalSlopeN k:ℝ)/(signalD*rateD:ℤ) := by
  have hs : 0 < (signalD:ℝ) := by exact_mod_cast signalD_pos
  have hr : 0 < (rateD:ℝ) := by exact_mod_cast rateD_pos
  rw [signalSlopeN,Int.cast_mul,termN_real _ _ _ _ (cell_size _),Int.cast_mul,
    phaseV,dz,z,ruleNode,show factor = (rateN:ℝ)/rateD by norm_num [factor,rateN,rateD]]
  field_simp

theorem widthN_real (i : Fin 12) : span i phase = (widthN i:ℝ)/(2*(scale:ℝ)) := by
  unfold span short
  rw [edge,edge,xs,xs,ordinate,ordinate,widthN,Int.cast_sub]
  ring

theorem massN_real (k : Site) : roundedMass k = massN k := by
  rw [roundedMass,sf430,sourceN_real,raw_source _ _ sourceD_pos,massN,
    ←Reference.Rule.floor_divided sourceD_pos]
  congr 1
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hm : 0 < (meshScale:ℝ) := by exact_mod_cast mesh_pos
  have hd := d430_pos
  rw [ruleCoeff,widthN_real,val430]
  simp only [Int.cast_mul,show (sourceD:ℝ) = 2*(scale:ℝ)*meshScale by simp [sourceD]]
  field_simp

def exactRow (s : Bool) (v : EndTargets) (k : Site) : Fields7 :=
  ⟨sourceN k * d430 / sourceD, signalN k * d430 / signalD,
    if s then massN k else 0,s,v s k⟩
def exactBoard (s : Bool) (v : EndTargets) :=
  (List.ofFn (fun i => List.ofFn (fun j => exactRow s v (i,j)))).flatten

theorem exact_row_eq (s : Bool) (v : EndTargets) (k : Site) :
    siteRow s v k = exactRow s v k := by
  rw [siteRow,exactRow,sourceN_real,signalN_real,scaled _ _ sourceD_pos,scaled _ _ signalD_pos,
    massN_real]

theorem exact_board_eq (s : Bool) (v : EndTargets) :
    siteBoard s v = exactBoard s v := by
  simp only [siteBoard,exactBoard,exact_row_eq]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial V13.FixedPath
open Phase
set_option maxHeartbeats 42000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
set_option exponentiation.threshold 5000

def quotientN (k : Site) :=
  slopeN k.1 * 25 * sourceD^2 - sourceN k * sourceSlopeN k * widthN k.1
def quotientD (k : Site) :=
  25 * sourceD^2 * rateD * widthN k.1

theorem quotientD_pos (k : Site) : 0 < quotientD k := by
  unfold quotientD
  have := sourceD_pos
  have := rateD_pos
  have := widthN_pos k.1
  positivity

theorem quotient_real (k : Site) : phaseQ k = (quotientN k:ℝ)/quotientD k := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  have hw : 0 < (widthN k.1:ℝ) := by exact_mod_cast widthN_pos k.1
  have hr : 0 < (rateD:ℝ) := by exact_mod_cast rateD_pos
  have hx : 0 < (sourceD:ℝ) := by exact_mod_cast sourceD_pos
  change widthRate k.1/span k.1 phase-x0 k*tx k/25=_
  rw [sourceN_real,sourceSlopeN_real,widthN_real,widthRate,ds,ds,ordinate,ordinate,
    quotientN,quotientD,slopeN,show factor = (rateN:ℝ)/rateD by norm_num [factor,rateN,rateD]]
  push_cast
  field_simp

def sumTop (v : EndTargets) (k : Site) :=
  quotientN k * v false k * (signalD * rateD) +
    2 * signalSlopeN k * v true k * quotientD k
def sumBase (k : Site) := quotientD k * (signalD * rateD) * d430
def addTop (k : Site) :=
  2 * sourceSlopeN k * (signalN k * sourceD - sourceN k * signalD)
def addBase : ℤ := 25 * (sourceD * rateD) * signalD * sourceD

def billed (v : EndTargets) (d : Bool) (k : Site) :=
  if d then massN k * (sumTop v k * addBase - addTop k * sumBase k) /
    (sumBase k * addBase)
  else massN k * v false k / d430

def billedSum (v : EndTargets) (d : Bool) :=
  (List.ofFn fun i => (List.ofFn fun j => billed v d (i,j)).sum).sum

theorem billed_floor {f : ℤ → ℤ} {v : EndTargets} (hv : ∀ s i, roundedRow s f i = v s i)
    (d : Bool) (k : Site) : billed v d k = sf430 (endRationalRow f d k) := by
  have hD : 0 < (d430:ℤ) := by decide +kernel
  have hP := quotientD_pos k
  have hS := sourceD_pos
  have hR := rateD_pos
  have hT := signalD_pos
  have he : 0 < sumBase k * addBase := by unfold sumBase addBase;positivity
  have hs : 0 < (sourceD:ℝ) := by exact_mod_cast hS
  have hr : 0 < (rateD:ℝ) := by exact_mod_cast hR
  have ht : 0 < (signalD:ℝ) := by exact_mod_cast hT
  have hp : 0 < (quotientD k:ℝ) := by exact_mod_cast hP
  have hd := d430_pos
  cases d
  · rw [billed,if_neg (by decide),←Reference.Rule.floor_divided hD,sf430]
    congr 1
    rw [endRationalRow,if_neg (by decide),weightedRow,hv,massN_real,val430,val430]
    push_cast
    field_simp
  rw [billed,if_pos rfl,←Reference.Rule.floor_divided he,sf430]
  congr 1
  rw [endRationalRow,if_pos rfl,weightedRow,weightedRow,hv,hv,massN_real,quotient_real,
    sourceN_real,signalN_real,sourceSlopeN_real,signalSlopeN_real]
  unfold val430 sumTop sumBase addTop addBase
  push_cast
  field_simp
  ring

theorem billed_sum_error {f : ℤ → ℤ} {v : EndTargets} (hv : ∀ s i, roundedRow s f i = v s i)
    (d : Bool) : |val430 (billedSum v d)-endRational f d| ≤ 1e-120 := by
  have he : billedSum v d = ∑ i, billed v d i := by
    simp only [billedSum,List.sum_ofFn,Fintype.sum_prod_type]
  rw [he,val430,Int.cast_sum,Finset.sum_div,endRational,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b:=∑ _ : Site,eps430)
  · apply Finset.sum_le_sum
    intro i _
    rw [billed_floor hv]
    exact phase_width _
  rw [Finset.sum_const,nsmul_eq_mul]
  norm_num [Site]
  linarith only [eps430_tiny]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference Outer.Debit Outer.Debit.Moving.Trial Outer.Arc.Endpoint.Right
open Phase V13.FixedPath
set_option maxHeartbeats 22000000
set_option maxRecDepth 56000
set_option Elab.async false
set_option autoImplicit false
set_option exponentiation.threshold 3000

theorem arc_from_boards
    (first : ∀ t ∈ Icc (0:ℝ) phase, PhasePrices.Test arcCost t 1.7e-8)
    (next : ∀ t ∈ Icc phase (phase+0.070), PhasePrices.Test arcCost t 2.8e-8)
    (s : ∀ t ∈ Icc (0:ℝ) phase, full12 t 1e-12 1e-11)
    (r : ∀ t ∈ Icc phase (phase+0.070), full12 t 3e-12 3e-12)
    {rows cost : List RayRow} {v : EndTargets} {a : ℤ} {d H K : ℕ}
    (hi : checkedList7 rows (headRow a :: exactBoard true v)) (hs : rows.length ≤ 648)
    (hc : ledger7 attenuation.toNat H K rows d) (hr : receiverCheck7 d = (H,K,true))
    (hi' : checkedList7 cost (exactBoard false v))
    (hc' : ∀ p ∈ cost, passes7 attenuation.toNat H K p)
    (hp : 166922310095540764809621*d430 ≤ 10^24*billedSum v false)
    (hv : 2600002*d430 ≤ 10^22*billedSum v true ∧ 10^22*billedSum v true ≤ 2601998*d430) :
    ArcData := by
  rw [←exact_board_eq] at hi hi'
  obtain ⟨f,hf,hex⟩ := restored_estimator hi hs hc hr hi' hc'
  have h₁ : 0.166922310095540764809621 ≤ val430 (billedSum v false) := by
    have h := (Int.cast_le (R:=ℝ)).mpr hp
    rw [val430,le_div_iff₀ d430_pos]
    push_cast at h
    linarith only [h]
  have h₂ : val430 (billedSum v true) ∈ Icc (2.600002e-16:ℝ) 2.601998e-16 := by
    have hl := (Int.cast_le (R:=ℝ)).mpr hv.1
    have hu := (Int.cast_le (R:=ℝ)).mpr hv.2
    rw [mem_Icc,val430,le_div_iff₀ d430_pos,div_le_iff₀ d430_pos]
    push_cast at hl hu
    constructor <;> linarith only [hl,hu]
  refine arc_from_rational first next s r hf ?_ ⟨?_,?_⟩
  · linarith only [h₁,(abs_le.mp (billed_sum_error hex false)).2]
  · linarith only [h₂.1,(abs_le.mp (billed_sum_error hex true)).2]
  · linarith only [h₂.2,(abs_le.mp (billed_sum_error hex true)).1]
end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end
