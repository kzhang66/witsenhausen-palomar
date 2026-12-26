/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP55Projection_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 17000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {τ : ℂ} {θ x M ε : ℝ}

def phasePoint (s : ℝ) := phase + 0.00026 * Real.cos s
theorem phase_coordinate (hθ : |θ-phase| ≤ 0.00026) :
    ∃ s ∈ Icc (0:ℝ) Real.pi, θ = phasePoint s := by
  have b : |(θ-phase)/0.00026| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.00026),div_le_iff₀ (by norm_num : (0:ℝ)<0.00026)]
    linarith only [hθ]
  obtain ⟨l,u⟩ := abs_le.mp b
  refine ⟨Real.arccos ((θ-phase)/0.00026),⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩,?_⟩
  rw [phasePoint,Real.cos_arccos l u]
  ring

def PhaseApprox (a : ℝ → ℝ) (M ε : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, Interpolation.Ellipse M 80 F ∧
    ∀ t ∈ Icc (0:ℝ) Real.pi, |a (phasePoint t)-(F (Real.cos t)).re| ≤ ε

def diskChart (z : ℂ) := (pinned:ℂ) + 0.00026*z

theorem phase_ellipse (z : ℂ) (hz : ‖z‖ ∈ Icc 1 80) : phaseLarge (diskChart (jouk z)) := by
  have hp : 0 < ‖z‖ := zero_lt_one.trans_le hz.1
  have h : ‖z‖+‖z‖⁻¹ ≤ 80.1 := by
    rw [←one_div,←le_sub_iff_add_le',div_le_iff₀ hp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2),hz.2]
  have hb : ‖jouk z‖ ≤ 40.05 := by
    rw [jouk,norm_div]
    have hs := norm_add_le z z⁻¹
    rw [norm_inv] at hs
    norm_num
    linarith only [hs,h]
  rw [phaseLarge,diskChart,add_sub_cancel_left,norm_mul,show ‖(0.00026:ℂ)‖ = (0.00026:ℝ) by norm_num]
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 0.00026)).trans (by norm_num)

theorem physical_ellipse {a : ℝ → ℝ} {F : ℂ → ℂ}
    (hd : ∀ τ, phaseLarge τ → DifferentiableAt ℂ F τ)
    (hm : ∀ τ, phaseLarge τ → ‖F τ‖ ≤ M)
    (ha : ∀ θ : ℝ, |θ-phase| ≤ 0.004 → |a θ-(F θ).re| ≤ ε) :
    PhaseApprox a M ε := by
  refine ⟨fun z => F (diskChart z),⟨by norm_num,?_,?_⟩,?_⟩
  · intro z hz
    exact (hd _ (phase_ellipse z hz)).comp (jouk z)
      (show DifferentiableAt ℂ diskChart (jouk z) by unfold diskChart;fun_prop)
  · intro z hz
    exact hm _ (phase_ellipse z ⟨by rw [hz];norm_num,hz.le⟩)
  intro t _
  have he : diskChart (Real.cos t) = ((phasePoint t:ℝ):ℂ) := by
    unfold diskChart phasePoint
    push_cast
    norm_num
    rfl
  dsimp only
  rw [he]
  apply ha
  rw [phasePoint,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.00026)]
  exact (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 0.00026) (Real.abs_cos_le_one _)).trans (by norm_num)
theorem true_strips (i : Cell) (z : ℝ) :
    PhaseApprox (fun u => onCell classical i u z) 1e5 1e-30 := by
  let x := 1.15*Real.cos z
  have hx : |x| ≤ 1.15 := by
    unfold x
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1.15)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  refine physical_ellipse (F:=fun t => cRow false true i t x)
    (fun _ ht => cRow_diff (large_regular ht) true i x)
    (fun _ ht => (large_row_bound ht hx true i).le.trans (by norm_num)) ?_
  intro θ ht
  have hi : inCell i 1.15 θ z = pointW (phaseCut θ) i x := by
    rw [inCell,Inward.Reach.Joint.cuts_eq,pointW,spanW]
    unfold x
    ring
  try dsimp only
  rw [onCell,hi,physical_source_row classical ht,actual_fitted ht,phase_real_row ht,Complex.ofReal_re]
  exact (real_trunc (measurable_fit θ) (wide_fitted_range ht) (extended_node_near ht i hx).1
    true (pointW (phaseCut θ) i x)).le.trans (by norm_num)

end Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ t u v : ℝ}

theorem norm10 (ht : t ∈ Icc (0:ℝ) Real.pi) : lebesgue 10 t < 2.6 := by
  refine norm_bound (by decide) ht (by norm_num) ?_
  apply Interpolation.numerical (m:=2928977)
  · decide +kernel
  all_goals norm_num

def lob10 (t : ℝ) (j : ℕ) := |Interpolation.cardinal 10 j t|

theorem lob10_sum (ht : t ∈ Icc (0:ℝ) Real.pi) :
    ∑ j ∈ Finset.range 11, lob10 t j ≤ 2.6 := by
  simp only [lob10,magnitude]
  exact (norm10 ht).le

theorem interp10_sq (ht : t ∈ Icc (0:ℝ) Real.pi) (f : ℝ → ℝ) :
    interp 10 f t ^ 2 ≤
      2.6*∑ j ∈ Finset.range 11, lob10 t j * f (node 10 j)^2 := by
  let a (j : ℕ) := Real.sqrt (lob10 t j)
  have ha (j : ℕ) : a j ^ 2 = lob10 t j := Real.sq_sqrt (abs_nonneg _)
  have hx := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range 11) a
    (fun j => a j*|f (node 10 j)|)
  have hs : ∑ j ∈ Finset.range 11, a j*(a j*|f (node 10 j)|) =
      ∑ j ∈ Finset.range 11, lob10 t j*|f (node 10 j)| := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [←mul_assoc,←sq,ha]
  rw [hs] at hx
  simp only [mul_pow,ha,sq_abs] at hx
  have he : |interp 10 f t| ≤ ∑ j ∈ Finset.range 11, lob10 t j*|f (node 10 j)| := by
    unfold interp
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun j _ => (abs_mul _ _).le
  rw [←sq_abs (interp 10 f t)]
  exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans (hx.trans
    (mul_le_mul_of_nonneg_right (lob10_sum ht)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))))

theorem expand10 {a : ℝ → ℝ} (hp : PhaseApprox a 2e5 0)
    (ht : t ∈ Icc (0:ℝ) Real.pi) :
    |a (phasePoint t) - interp 10 (fun x => a (phasePoint x)) t| ≤ 1e-15 := by
  obtain ⟨F,hf,h⟩ := hp
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) Real.pi) :
      a (phasePoint x) = (F (Real.cos x)).re :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (h x hx))
  have h₀ : Expansion 2e5 80 (fun x => a (phasePoint x)) := by
    obtain ⟨g,hg,hs⟩ := hf.expands
    refine ⟨g,hg,fun x hx => ?_⟩
    dsimp only
    rw [he x hx]
    exact hs x hx
  refine (error_from_modes (by decide) ht (by norm_num) (by norm_num) h₀).trans ?_
  rw [value_eq (by norm_num : (1:ℝ)<80)]
  norm_num

theorem smooth10 (h : |u-v| ≤ 1e-15) : u^2 ≤ 1.5*v^2+3e-30 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at he
  nlinarith only [he,sq_nonneg (2*(u-v)-v)]

def sample10 (j : ℕ) := phasePoint (node 10 j)

theorem range10 (s : ℝ) : |phasePoint s-phase| ≤ 0.004 := by
  rw [phasePoint,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.00026)]
  exact (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 0.00026) (Real.abs_cos_le_one _)).trans (by norm_num)

theorem row10 {w f : ℝ → ℝ} (ht : t ∈ Icc (0:ℝ) Real.pi)
    (hp : PhaseApprox f 2e5 0)
    (hw : 0 ≤ w (phasePoint t))
    (hr : ∀ j, w (phasePoint t) ≤ 2*w (sample10 j)) :
    w (phasePoint t) * f (phasePoint t)^2 ≤
      7.8 * ∑ j ∈ Finset.range 11, lob10 t j*(w (sample10 j)*f (sample10 j)^2) + w (phasePoint t)*3e-30 := by
  let F (s : ℝ) := f (phasePoint s)
  have hh := (smooth10 (expand10 hp ht)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (interp10_sq ht F) (by norm_num : (0:ℝ) ≤ 1.5)) le_rfl)
  refine (mul_le_mul_of_nonneg_left hh hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_right (hr j)
    (mul_nonneg (show 0 ≤ 3.9*lob10 t j from mul_nonneg (by norm_num) (abs_nonneg _))
      (sq_nonneg (f (sample10 j))))
  unfold sample10 at h ⊢
  unfold F
  linarith only [h]

theorem energy10 {ι : Type} [Fintype ι] 
    {w f : ℝ → ι → ℝ} (ht : t ∈ Icc (0:ℝ) Real.pi)
    (hp : ∀ i, PhaseApprox (fun x => f x i) 2e5 0)
    (hw : ∀ i, 0 ≤ w (phasePoint t) i)
    (hu : ∑ i, w (phasePoint t) i ≤ 11)
    (hr : ∀ i j, w (phasePoint t) i ≤ 2*w (sample10 j) i)
    (hs : ∀ j : ℕ, j ≤ 10 → ∑ i, w (sample10 j) i * f (sample10 j) i ^ 2 ≤ 3.01e-30) :
    ∑ i, w (phasePoint t) i * f (phasePoint t) i ^ 2 ≤ 9.5e-29 := by
  refine (Finset.sum_le_sum fun i _ => row10 (w:=fun x => w x i) ht (hp i) (hw i) (hr i)).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_comm]
  have he : ∑ i, w (phasePoint t) i * 3e-30 ≤ 11 * 3e-30 := by
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hu (by norm_num)
  apply le_trans _ (show (7.8:ℝ)*(2.6*3.01e-30)+11*3e-30 ≤ 9.5e-29 by norm_num)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) he
  apply le_trans _ (mul_le_mul_of_nonneg_right (lob10_sum ht) (by norm_num))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hs j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (abs_nonneg _)

end Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ ϕ t : ℝ}

theorem slope10 (i : Cell) (j : Fin 48) :
    PhaseApprox (fun s => truncatedSlope s i j) 2e5 0 := by
  refine physical_ellipse (F:=fun z => cRow false true i z (ruleNode j))
    (fun _ ht => cRow_diff (large_regular ht) true i _)
    (fun _ ht => (large_row_bound ht ((nodes_checked j).2.le.trans (by norm_num)) true i).le.trans
      (by norm_num)) ?_
  intro s hs
  try dsimp only
  rw [phase_real_row hs,Complex.ofReal_re,truncatedSlope,nodeSignal,nodePoint,wide_from_cell hs,
    show fitted0 s = phaseFit false s from rfl,sub_self,abs_zero]

theorem edge10 (k : Fin 11) :
    PhaseApprox (fun s => edgeGap cutRow60 s k) 2e5 0 := by
  refine physical_ellipse (F:=complexEdge k)
    (fun _ ht => (cRow_diff (large_regular ht) false _ 1).sub
      (cRow_diff (large_regular ht) false _ (-1))) ?_ ?_
  · intro z hz
    unfold complexEdge
    exact (norm_sub_le _ _).trans ((add_le_add (large_row_bound hz (by norm_num) false _).le
      (large_row_bound hz (by norm_num) false _).le).trans (by norm_num))
  intro s hs
  rw [edge_real hs,Complex.ofReal_re,sub_self,abs_zero]

structure Sample10 (j : ℕ) : Prop where
  energy : originalEnergy classical (sample10 j) ≤ 3e-30
  jumps : jumpEnergy classical (sample10 j) ≤ 1.5e-31
  strips : ∀ i : Cell, ∀ k : ℕ, k ≤ 24 → |onCell classical i (sample10 j) (node 24 k)| ≤ 1.2e-12

def Samples10 := ∀ j : ℕ, j ≤ 10 → Sample10 j

theorem bounded_mass (ht : |θ-phase| ≤ 0.004) :
    ∑ a : Cell × Fin 48, nodeWeight θ a.1 a.2 ≤ 11 := by
  have hb : phaseLarge θ := (disk_real ht).trans (by norm_num)
  have hi (i : Cell) (j : Fin 48) : nodeWeight θ i j ≤ |ruleCoeff j| * 0.4 := by
    have h := large_source hb (nodes_checked j).2.le i
    rw [real_phase_source,Complex.norm_real,Real.norm_eq_abs] at h
    have hw : ruleCoeff j * sourceW (phaseCut θ) i (ruleNode j) = nodeWeight θ i j := by
      rw [sourceW,nodeWeight,mul_assoc]
      rfl
    rw [←hw]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left h (abs_nonneg _)))
  rw [Fintype.sum_prod_type]
  refine le_trans (b:=∑ _ : Cell,(2.01*0.4:ℝ)) ?_ (by norm_num)
  refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ => hi i j).trans ?_
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right weights_norm (by norm_num)

theorem bounded_jumps (s : ℝ) : ∑ k, sourcePdf (phaseCut s (free k)) ≤ 11 := by
  refine le_trans (b:=∑ _ : Fin 11,(1:ℝ)) ?_ (by norm_num)
  exact Finset.sum_le_sum fun _ _ => (source_upper _).trans (by norm_num)

theorem original10 (h : Samples10) (ht : t ∈ Icc (0:ℝ) Real.pi) :
    originalEnergy classical (phasePoint t) < (1e-14:ℝ)^2 := by
  let w (s : ℝ) (a : Cell × Fin 48) := nodeWeight s a.1 a.2
  let f (s : ℝ) (a : Cell × Fin 48) := truncatedSlope s a.1 a.2
  have he (s : ℝ) (hs : |s-phase| ≤ 0.004) :
      (complexEnergy s).re = ∑ i, w s i * f s i ^ 2 := by
    rw [value_energy hs,Fintype.sum_prod_type]
  have hh : (complexEnergy (phasePoint t)).re ≤ 9.5e-29 := by
    rw [he _ (range10 _)]
    refine energy10 (w:=w) (f:=f) ht (fun a => slope10 a.1 a.2)
      (fun a => (wide_small_weight (range10 _) _ _).1.le)
      (bounded_mass (range10 _))
      (fun a j => weight35 (range10 _) (range10 _) a.1 a.2) ?_
    intro j hj
    have hj' : |sample10 j-phase| ≤ 0.004 := range10 _
    rw [←he _ hj']
    linarith only [(abs_le.mp (error_energy hj')).1,(h j hj).energy]
  linarith only [(abs_le.mp (error_energy (range10 t))).2,hh]

theorem jumps10 (h : Samples10) (ht : t ∈ Icc (0:ℝ) Real.pi) :
    jumpEnergy classical (phasePoint t) < (1e-14:ℝ)^2 := by
  let w (s : ℝ) (k : Fin 11) := sourcePdf (phaseCut s (free k))
  have hh : (complexJumps (phasePoint t)).re ≤ 9.5e-29 := by
    rw [value_jumps (range10 _)]
    refine energy10 (w:=w) (f:=edgeGap cutRow60) ht edge10
      (fun _ => (sourcePdf_pos _).le) (bounded_jumps _)
      (fun k j => seam35 (range10 _) (range10 _) k) ?_
    intro j hj
    have hj' : |sample10 j-phase| ≤ 0.004 := range10 _
    unfold w
    rw [←value_jumps hj']
    linarith only [(abs_le.mp (error_jumps hj')).1,(h j hj).jumps]
  linarith only [(abs_le.mp (error_jumps (range10 t))).2,hh]

theorem strip10 (h : Samples10) (ht : |θ-phase| ≤ 0.00026)
    (i : Cell) (k : ℕ) (hk : k ≤ 24) :
    |onCell classical i θ (node 24 k)| ≤ 5e-12 := by
  obtain ⟨t,hπ,rfl⟩ := phase_coordinate ht
  obtain ⟨F,hF,he⟩ := true_strips i (node 24 k)
  let f (u : ℝ) := (F (Real.cos u)).re
  have hm (j : ℕ) (hj : j ≤ 10) : |f (node 10 j)| ≤ 1.2e-12 + 1e-30 := by
    have hu : |onCell classical i (sample10 j) (node 24 k)-f (node 10 j)| ≤ 1e-30 :=
      he _ (node_angle (by decide) hj)
    rw [abs_sub_comm] at hu
    exact (abs_le.mpr (by
      obtain ⟨l,r⟩ := abs_le.mp ((h j hj).strips i k hk)
      obtain ⟨a,b⟩ := abs_le.mp hu
      constructor <;> linarith only [a,b,l,r]))
  have hv : valueTail 1e5 80 10 ≤ 1e-13 := by rw [value_eq (by norm_num : (1:ℝ)<80)];norm_num
  have hv' := transfer (norm10 hπ) (by norm_num) hm
    ((error_from_modes (by decide : 0<10) hπ (by norm_num) (by norm_num) hF.expands).trans hv)
    (he t hπ)
  exact hv'.trans (by norm_num)

theorem nominal10 (h : Samples10) (ht : |θ-phase| ≤ 0.00026) : NominalTests classical θ := by
  obtain ⟨t,hπ,he⟩ := phase_coordinate ht
  refine ⟨he.symm ▸ original10 h hπ,?_,?_⟩
  · change jumpEnergy classical θ < _
    rw [he]
    exact jumps10 h hπ
  intro i x hx
  obtain ⟨z,hz,rfl⟩ := cell_coordinate (ht.trans (by norm_num)) (q:=1.15) (by norm_num) i x hx
  have hc := full_cell_error classical (ht.trans (by norm_num))
  exact (transfer (f:=onCell classical i θ) (norm24 hz) (by norm_num : (0:ℝ) ≤ 5e-12)
    (strip10 h ht i) (hc i z hz)
    (show |onCell classical i θ z - onCell classical i θ z| ≤ 0 by simp)).trans_lt (by norm_num)

end Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
end
