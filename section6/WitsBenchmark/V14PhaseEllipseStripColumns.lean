/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseStripFormula

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 160000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ c : ℝ} {v : Fin 14 → ℝ} {z : ℂ} {i : Fin 13}

theorem stripBulk_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hz : |z.im| ≤ 0.084) : ∑ i, ‖stripBulk θ v z i‖ ≤ bulkMax z.re := by
  obtain ⟨hp,_,_,hh⟩ := moved_receiver_strip ht hv hz
  rw [Fintype.sum_prod_type] at hp
  unfold stripBulk
  exact cBulk_bound (W:=fun i j => cWeight (moveM θ v) (moveU θ v) z (i,j))
    (T:=fun i j => testFactor true (cReceiver (moveM θ v) (moveU θ v) z) z (moveU θ v (i,j)))
    hp (fun i j => d_bound hh.le hz ((moved_strip ht hv).limits (i,j)))

theorem stripEdge_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hz : |z.im| ≤ 0.084) (he : edgeOf θ v i c) :
    ‖stripEdge θ v z c i‖ ≤ edgeMax z.re := by
  obtain ⟨hp,_,_,hh⟩ := moved_receiver_strip ht hv hz
  have hu : |raised θ v i c| ≤ 45 :=
    (displaced_geometry ht hv (edge_node ht hv he).1).2.1.le.trans (by norm_num)
  unfold stripEdge
  refine cEdge_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) hp ?_ (shifted_d_bounds hh.le hz hu).1
  simp_rw [cWeight_norm (moved_strip ht hv) z]
  rw [←Finset.sum_mul,norm_mul,Complex.norm_of_nonneg (sourcePdf_pos _).le,exact_envelope,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (edge_ratios ht hv he z.re).2 (Real.exp_pos _).le

theorem stripH_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hz : |z.im| ≤ 0.084) (i : Fin 13) (k : Fin 11) :
    ‖stripH θ v i k z‖ ≤ columnMax z.re := by
  obtain ⟨ha,hb⟩ := incident_pair θ v k
  refine cColumn_bound ?_ (stripBulk_size ht hv hz) ?_ (stripEdge_size ht hv hz ha)
    (stripEdge_size ht hv hz hb)
  · intro l
    rw [abs_div,abs_of_pos (lam_pos k)]
    exact (lift_difference _ _ _).le
  rw [abs_of_pos (inv_pos.mpr (lam_pos k))]
  exact (moved_cut_box ht hv k).2.1.le

end Ellipse

end Wits.Gaussian.V14.Phase
