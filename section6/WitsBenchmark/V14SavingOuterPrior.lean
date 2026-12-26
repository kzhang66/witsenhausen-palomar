/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterPoint

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


variable {θ c : ℝ}

theorem raw_integral (ht : Measurable T) (p : Parameters) (r u z : ℝ) :
    (∫ x in Iic r, Trace.term u z 0 (T x) ∂p.source) =
    tail p r * Trace.U p.source (Iic r) T u z := by
  have hh := tpos p r
  rw [Saving.left_formula ht]
  change _ = tail p r * (1/tail p r * _)
  rw [← mul_assoc,mul_one_div_cancel hh.ne',one_mul]
  simp only [Trace.term_exp,sub_zero]

theorem spent (ht : T ∈ p.canonical) (hj : 4.2 ≤ T r-leftSignal T r)
    (hr : R (p.fit T) (T r) ≤ 0.24) (hθ : 0.61 ≤ θ) (y : ℝ) :
    let G := fun x => bell y * budget θ * Trace.term (T r) (-1.45) 0 (T x)
    Integrable G p.source ∧ (∫ x in Iic r, G x ∂p.source) ≤ 0.001 * tail p r * bell y := by
  have h := (term_formula (μ:=p.source) ht.1.sig (T r) (-1.45) 0).1
  refine ⟨h.const_mul _,?_⟩
  rw [integral_const_mul,raw_integral ht.1.sig]
  have ht' := (F_control ht hj hr).2
  obtain ⟨h₁,h₂⟩ := budget_small hθ
  have h₃ := mul_le_mul_of_nonneg_left ht'.le h₁
  have h₄ := mul_nonneg (tpos p r).le (show 0 ≤ bell y from (phi_pos 0 _).le)
  linarith only [mul_le_mul_of_nonneg_right h₃ h₄,mul_le_mul_of_nonneg_right h₂.le h₄]

theorem prior_both (ht : T ∈ p.canonical) (hj : 4.2 ≤ T r-leftSignal T r)
    (hr : R (p.fit T) (T r) ≤ 0.24) (ha : a-T r ∈ Icc (0:ℝ) 0.46) (hc : r ≤ c)
    (hy : 1.5 ≤ y) (hz : y ≤ z) (hθ : 0.61 ≤ θ) :
    (∫ x in Iic r, piece T c (a+z) x ∂p.source) ≤ 0.001 * tail p r * bell y ∧
    (∫ x in Iic r, fee T c (a+z) (a+θ) x ∂p.source) ≤ θ^2 * (0.001 * tail p r * bell y) := by
  obtain ⟨hi,he⟩ := spent ht hj hr hθ y
  let G := fun x => bell y * budget θ * Trace.term (T r) (-1.45) 0 (T x)
  have hh : ∀ᵐ x ∂p.source.restrict (Iic r),
      piece T c (a+z) x ≤ G x ∧ fee T c (a+z) (a+θ) x ≤ θ^2*G x := by
    filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae (cutoff_ae p r)] with x hx hn
    have hx' := lt_of_le_of_ne (show x ≤ r from hx) hn
    have hv := (switch_order (Saving.pair ht) ((Remote.canonical_policy ht).opt r) hj).1 x hx'
    rw [fee,piece,indicator_of_mem (show x ∈ Iic c from hx'.le.trans hc)]
    exact prior_cost hθ hy hz ha (by linarith only [hv])
  constructor
  · exact le_trans (integral_mono_ae (piece_int ht.1.sig p _ _).integrableOn hi.integrableOn
      (hh.mono fun _ hx => hx.1)) he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [← integral_const_mul]
  exact integral_mono_ae (fee_int ht _ _ _).integrableOn (hi.const_mul _).integrableOn
    (hh.mono fun _ hx => hx.2)


end Wits.Gaussian.V14.Geo.OuterTrial
