/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP54Pure_T
public import WitsBenchmark.CP52Packing_T
public import WitsBenchmark.CP52Unroll

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ t u v : ℝ}

theorem norm35 (ht : t ∈ Icc (0:ℝ) Real.pi) : lebesgue 35 t < 3.4 := by
  refine norm_bound (by decide) ht (by norm_num) ?_
  apply Interpolation.numerical (m:=4146807)
  · decide +kernel
  all_goals norm_num

def lob35 (t : ℝ) (j : ℕ) := |Interpolation.cardinal 35 j t|

theorem lob35_sum (ht : t ∈ Icc (0:ℝ) Real.pi) :
    ∑ j ∈ Finset.range 36, lob35 t j ≤ 3.4 := by
  simp only [lob35,magnitude]
  exact (norm35 ht).le

theorem interp35_sq (ht : t ∈ Icc (0:ℝ) Real.pi) (f : ℝ → ℝ) :
    interp 35 f t ^ 2 ≤
      3.4*∑ j ∈ Finset.range 36, lob35 t j * f (node 35 j)^2 := by
  let a (j : ℕ) := Real.sqrt (lob35 t j)
  have ha (j : ℕ) : a j ^ 2 = lob35 t j := Real.sq_sqrt (abs_nonneg _)
  have hx := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range 36) a
    (fun j => a j*|f (node 35 j)|)
  have hs : ∑ j ∈ Finset.range 36, a j*(a j*|f (node 35 j)|) =
      ∑ j ∈ Finset.range 36, lob35 t j*|f (node 35 j)| := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [←mul_assoc,←sq,ha]
  rw [hs] at hx
  simp only [mul_pow,ha,sq_abs] at hx
  have he : |interp 35 f t| ≤ ∑ j ∈ Finset.range 36, lob35 t j*|f (node 35 j)| := by
    unfold interp
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum fun j _ => (abs_mul _ _).le
  rw [←sq_abs (interp 35 f t)]
  exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans (hx.trans
    (mul_le_mul_of_nonneg_right (lob35_sum ht)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))))

theorem expand35 {a : ℝ → ℝ} (hp : PhaseApprox a 2e5 0)
    (ht : t ∈ Icc (0:ℝ) Real.pi) :
    |a (phasePoint t) - interp 35 (fun x => a (phasePoint x)) t| ≤ 1e-18 := by
  obtain ⟨F,hf,h⟩ := hp
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) Real.pi) :
      a (phasePoint x) = (F (Real.cos x)).re :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (h x hx))
  have h₀ : Expansion 2e5 5 (fun x => a (phasePoint x)) := by
    obtain ⟨g,hg,hs⟩ := hf.expands
    refine ⟨g,hg,fun x hx => ?_⟩
    dsimp only
    rw [he x hx]
    exact hs x hx
  refine (error_from_modes (by decide) ht (by norm_num) (by norm_num) h₀).trans ?_
  rw [value_eq (by norm_num : (1:ℝ)<5)]
  norm_num

theorem smooth35 (h : |u-v| ≤ 1e-18) : u^2 ≤ 1.1*v^2+1.1e-35 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at he
  nlinarith only [he,sq_nonneg (10*(u-v)-v)]

def sample35 (j : ℕ) := phasePoint (node 35 j)

theorem slot35 (j : ℕ) : sample35 j = phasePoint (node 70 (↑(2*j:ℕ))) := by
  unfold sample35
  congr 1
  unfold node
  push_cast
  ring

theorem range35 (s : ℝ) : |phasePoint s-phase| ≤ 0.004 := by
  rw [phasePoint,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.004)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)

theorem row35 {w f : ℝ → ℝ} (ht : t ∈ Icc (0:ℝ) Real.pi)
    (hp : PhaseApprox f 2e5 0)
    (hw : 0 ≤ w (phasePoint t)) (hu : w (phasePoint t) ≤ 1)
    (hr : ∀ j, w (phasePoint t) ≤ 2*w (sample35 j)) :
    w (phasePoint t) * f (phasePoint t)^2 ≤
      7.48 * ∑ j ∈ Finset.range 36, lob35 t j*(w (sample35 j)*f (sample35 j)^2) + 1.1e-35 := by
  let F (s : ℝ) := f (phasePoint s)
  have hh := (smooth35 (expand35 hp ht)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (interp35_sq ht F) (by norm_num : (0:ℝ) ≤ 1.1)) le_rfl)
  refine (mul_le_mul_of_nonneg_left hh hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (by norm_num) hu)
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_right (hr j)
    (mul_nonneg (show 0 ≤ 3.74*lob35 t j from mul_nonneg (by norm_num) (abs_nonneg _))
      (sq_nonneg (f (sample35 j))))
  unfold sample35 at h ⊢
  unfold F
  linarith only [h]

theorem energy35 {ι : Type} [Fintype ι] (hn : Fintype.card ι ≤ 624)
    {w f : ℝ → ι → ℝ} (ht : t ∈ Icc (0:ℝ) Real.pi)
    (hp : ∀ i, PhaseApprox (fun x => f x i) 2e5 0)
    (hw : ∀ i, 0 ≤ w (phasePoint t) i) (hu : ∀ i, w (phasePoint t) i ≤ 1)
    (hr : ∀ i j, w (phasePoint t) i ≤ 2*w (sample35 j) i)
    (hs : ∀ j : ℕ, j ≤ 35 → ∑ i, w (sample35 j) i * f (sample35 j) i ^ 2 ≤ 3.01e-30) :
    ∑ i, w (phasePoint t) i * f (phasePoint t) i ^ 2 ≤ 8e-29 := by
  refine (Finset.sum_le_sum fun i _ => row35 (w:=fun x => w x i) ht (hp i) (hw i) (hu i) (hr i)).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_comm]
  have he : ∑ _ : ι, (1.1e-35:ℝ) ≤ 624*1.1e-35 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by norm_num)
  apply le_trans _ (show (7.48:ℝ)*(3.4*3.01e-30)+624*1.1e-35 ≤ 8e-29 by norm_num)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) he
  apply le_trans _ (mul_le_mul_of_nonneg_right (lob35_sum ht) (by norm_num))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hs j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (abs_nonneg _)

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000
set_option Elab.async false
variable {θ ϕ t : ℝ}

theorem source35 (ht : |θ-phase| ≤ 0.004) (hs : |ϕ-phase| ≤ 0.004)
    (i : Cell) {x : ℝ} (hx : |x| ≤ 1) :
    sourcePdf (pointW (phaseCut θ) i x) ≤ 1.21*sourcePdf (pointW (phaseCut ϕ) i x) := by
  have hm (r : ℝ) (hr : |r-phase| ≤ 0.004) :
      |pointW (phaseCut r) i x-pointW (phaseCut pinned) i x| ≤ 0.00536 := by
    have hh := (phase_changes (disk_real hr) hx i).1
    rw [diskNode_real,diskNode_real,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
    linarith only [hh,disk_real hr]
  have hu (r : ℝ) (hr : |r-phase| ≤ 0.004) :
      |pointW (phaseCut r) i x| ≤ 50 := (wide_cell_radius hr (wide_phase_point hr i hx)).le
  have h₀ := hu pinned (by change |phase-phase| ≤ _;norm_num)
  have ha := source_ratio_small (hu θ ht) h₀ (hm θ ht)
  have hb := source_ratio_small h₀ (hu ϕ hs) ((abs_sub_comm _ _).le.trans (hm ϕ hs))
  linarith only [ha,hb]

theorem weight35 (ht : |θ-phase| ≤ 0.004) (hs : |ϕ-phase| ≤ 0.004) (i : Cell) (j : Fin 48) :
    nodeWeight θ i j ≤ 2*nodeWeight ϕ i j := by
  have he := source35 ht hs i (nodes_checked j).2.le
  have hc : 0 ≤ ruleCoeff j := (by norm_num : (0:ℝ) ≤ 0.002).trans (nodes_checked j).1.le
  have hg := mul_le_mul_of_nonneg_left he (le_trans (by norm_num) (wide_grid_weight ht i j).le)
  refine hg.trans ?_
  rw [nodeWeight,←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sourcePdf_pos _).le
  rw [mul_assoc,mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hc
  linarith only [(length_full ht i).2,(length_full hs i).1]

theorem seam35 (ht : |θ-phase| ≤ 0.004) (hs : |ϕ-phase| ≤ 0.004) (k : Fin 11) :
    sourcePdf (phaseCut θ (free k)) ≤ 2*sourcePdf (phaseCut ϕ (free k)) := by
  have he := source35 ht hs (leftCell k) (by norm_num : |(1:ℝ)| ≤ 1)
  rw [(phase_endpoints _ _).1,(phase_endpoints _ _).1,(at_cut k).1] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by norm_num) (sourcePdf_pos _).le)

theorem slope35 (i : Cell) (j : Fin 48) :
    PhaseApprox (fun s => truncatedSlope s i j) 2e5 0 := by
  refine physical_ellipse (F:=fun z => cRow false true i z (ruleNode j))
    (fun _ ht => cRow_diff (large_regular ht) true i _)
    (fun _ ht => (large_row_bound ht ((nodes_checked j).2.le.trans (by norm_num)) true i).le.trans
      (by norm_num)) ?_
  intro s hs
  try dsimp only
  rw [phase_real_row hs,Complex.ofReal_re,truncatedSlope,nodeSignal,nodePoint,wide_from_cell hs,
    show fitted0 s = phaseFit false s from rfl,sub_self,abs_zero]

theorem edge35 (k : Fin 11) :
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

structure Sample35 (j : ℕ) : Prop where
  energy : originalEnergy classical (sample35 j) ≤ 3e-30
  jumps : jumpEnergy classical (sample35 j) ≤ 1.5e-31
  strips : ∀ i : Cell, ∀ k : ℕ, k ≤ 24 → |onCell classical i (sample35 j) (node 24 k)| ≤ 1.2e-12

def Samples35 := ∀ j : ℕ, j ≤ 35 → Sample35 j

theorem original35 (h : Samples35) (ht : t ∈ Icc (0:ℝ) Real.pi) :
    originalEnergy classical (phasePoint t) < (1e-14:ℝ)^2 := by
  let w (s : ℝ) (a : Cell × Fin 48) := nodeWeight s a.1 a.2
  let f (s : ℝ) (a : Cell × Fin 48) := truncatedSlope s a.1 a.2
  have he (s : ℝ) (hs : |s-phase| ≤ 0.004) :
      (complexEnergy s).re = ∑ i, w s i * f s i ^ 2 := by
    rw [value_energy hs,Fintype.sum_prod_type]
  have hh : (complexEnergy (phasePoint t)).re ≤ 8e-29 := by
    rw [he _ (range35 _)]
    refine energy35 (w:=w) (f:=f) (by norm_num) ht (fun a => slope35 a.1 a.2)
      (fun a => (wide_small_weight (range35 _) _ _).1.le)
      (fun a => (wide_small_weight (range35 _) _ _).2)
      (fun a j => weight35 (range35 _) (range35 _) a.1 a.2) ?_
    intro j hj
    have hj' : |sample35 j-phase| ≤ 0.004 := range35 _
    rw [←he _ hj']
    linarith only [(abs_le.mp (error_energy hj')).1,(h j hj).energy]
  linarith only [(abs_le.mp (error_energy (range35 t))).2,hh]

theorem jumps35 (h : Samples35) (ht : t ∈ Icc (0:ℝ) Real.pi) :
    jumpEnergy classical (phasePoint t) < (1e-14:ℝ)^2 := by
  let w (s : ℝ) (k : Fin 11) := sourcePdf (phaseCut s (free k))
  have hh : (complexJumps (phasePoint t)).re ≤ 8e-29 := by
    rw [value_jumps (range35 _)]
    refine energy35 (w:=w) (f:=edgeGap cutRow60) (by norm_num) ht edge35
      (fun _ => (sourcePdf_pos _).le) (fun _ => (source_upper _).trans (by norm_num))
      (fun k j => seam35 (range35 _) (range35 _) k) ?_
    intro j hj
    have hj' : |sample35 j-phase| ≤ 0.004 := range35 _
    unfold w
    rw [←value_jumps hj']
    linarith only [(abs_le.mp (error_jumps hj')).1,(h j hj).jumps]
  linarith only [(abs_le.mp (error_jumps (range35 t))).2,hh]

theorem strip35 (h : Samples35) (ht : |θ-phase| ≤ 0.002)
    (i : Cell) (k : ℕ) (hk : k ≤ 24) :
    |onCell classical i θ (node 24 k)| ≤ 5e-12 := by
  obtain ⟨t,hπ,rfl⟩ := phase_coordinate ht
  obtain ⟨F,hF,he⟩ := true_strips i (node 24 k)
  let f (u : ℝ) := (F (Real.cos u)).re
  have hm (j : ℕ) (hj : j ≤ 35) : |f (node 35 j)| ≤ 1.2e-12 + 1e-30 := by
    have hu : |onCell classical i (sample35 j) (node 24 k)-f (node 35 j)| ≤ 1e-30 :=
      he _ (node_angle (by decide) hj)
    rw [abs_sub_comm] at hu
    exact (abs_le.mpr (by
      obtain ⟨l,r⟩ := abs_le.mp ((h j hj).strips i k hk)
      obtain ⟨a,b⟩ := abs_le.mp hu
      constructor <;> linarith only [a,b,l,r]))
  have hv : valueTail 1e5 5 35 ≤ 1e-13 := by rw [value_eq (by norm_num : (1:ℝ)<5)];norm_num
  have hv' := transfer (norm35 hπ) (by norm_num) hm
    ((error_from_modes (by decide : 0<35) hπ (by norm_num) (by norm_num) hF.expands).trans hv)
    (he t hπ)
  exact hv'.trans (by norm_num)

theorem nominal35 (h : Samples35) (ht : |θ-phase| ≤ 0.002) : NominalTests classical θ := by
  obtain ⟨t,hπ,he⟩ := phase_coordinate ht
  refine ⟨he.symm ▸ original35 h hπ,?_,?_⟩
  · change jumpEnergy classical θ < _
    rw [he]
    exact jumps35 h hπ
  intro i x hx
  obtain ⟨z,hz,rfl⟩ := cell_coordinate ht (q:=1.15) (by norm_num) i x hx
  have hc := full_cell_error classical (ht.trans (by norm_num))
  exact (transfer (f:=onCell classical i θ) (norm24 hz) (by norm_num : (0:ℝ) ≤ 5e-12)
    (strip35 h ht i) (hc i z hz)
    (show |onCell classical i θ z - onCell classical i θ z| ≤ 0 by simp)).trans_lt (by norm_num)

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Common.Shell
open Central Parameters Rows Rows.Thirteen Local13 V13.FixedPath Interpolation
open V13.FixedPath.WideSample Reference
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
set_option Elab.async false

end Wits.Gaussian.V14.Outer.Debit.Common.Shell
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid Outer.Rows.Thirteen
open Joint.Transfer23 InlineTransfer Rebase
open V13.FixedPath SplitTotals
open InnerPaper.Near Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Phase.Hessian Phase.Hessian.Tight
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false
open V13.FixedPath.WideSample
end Wits.Gaussian.V14.Inward.Jumps
end

