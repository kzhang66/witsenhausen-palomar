/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterE22Terminal
public import WitsBenchmark.V13ActTriangle_T_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Central Parameters Rows.Thirteen Local13
variable {p : Parameters} {T S h g : ℝ → ℝ} {θ z x a q m w : ℝ} {c : Cut → ℝ}

theorem offset_norm (p : Parameters) (a z q : ℝ) :
    Real.sqrt (∫ _ in Ioc a z, q^2 ∂p.source) ≤ |q| *Real.sqrt (Q p a) := by
  rw [setIntegral_const,smul_eq_mul,mul_comm,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (measureReal_mono Ioc_subset_Ioi_self)) (abs_nonneg _)

theorem terminal_minkowski (ht : Remote.Policy p T g) (alt : Bool) (θ a z q : ℝ) :
    Real.sqrt (∫ x in Ioc a z, (T x-edge alt θ x)^2 ∂p.source) ≤
      Real.sqrt (∫ x in Ioc a z, (T x-edge alt θ x-q)^2 ∂p.source)+|q| *Real.sqrt (Q p a) := by
  have hc : Continuous (edge alt θ) :=
    continuous_iff_continuousAt.mpr fun x => (edge_deriv alt θ x).continuousAt
  have hi := (memLp_two_iff_integrable_sq ((ht.adm.sig.sub hc.measurable).sub measurable_const).aestronglyMeasurable).mpr
    (at_terminal ht alt θ a z q)
  have hr := Tail.rms_triangle (f:=fun x => T x-edge alt θ x) (g:=fun _ => q)
    (h:=fun _ => 0) hi (by simp only [sub_zero]; exact memLp_const _)
  simp only [sub_zero] at hr
  exact hr.trans (add_le_add le_rfl (offset_norm _ _ _ _))

theorem norm_transfer (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.003) (hc : Moved c (refcut θ))
    (hs : Admissible (p.source.restrict (Icc (-49.4) 49.4)) S h)
    (ht : Remote.Policy p T g) (alt : Bool) (ha : 40.36 ≤ position alt c) (hz : z < 49.4)
    (he : EqOn (orient alt S) T (Ioc (position alt c) z))
    (hd : ∀ i, |diffcut c θ i| ≤ m) (hw : |norm p 49.4 (anchorSignal θ c) S| ≤ w) :
    Real.sqrt (∫ x in Ioc (position alt c) z, (T x-edge alt θ x)^2 ∂p.source) ≤
      w+1.10*m*1.89e-8 := by
  have hu := Real.sqrt_le_sqrt (observed hθ hc hs alt (by linarith only [ha]) hz he)
  rw [Real.sqrt_sq_eq_abs] at hu
  have hv : Real.sqrt (Q p (position alt c)) ≤ 1.89e-8 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,(small hp ha).trans (by norm_num)⟩
  have hm := (abs_nonneg _).trans (hd 0)
  exact (terminal_minkowski ht alt θ (position alt c) z (translate alt θ c)).trans
    (add_le_add (hu.trans hw) (mul_le_mul (offsets hd alt).2 hv (Real.sqrt_nonneg _) (by positivity)))
end Debit

end Wits.Gaussian.V14.Outer
