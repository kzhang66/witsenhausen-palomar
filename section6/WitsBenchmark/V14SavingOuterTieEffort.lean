/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterTieAmount
public import WitsBenchmark.V14SavingApply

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


open Saving.Near
variable {D V : ℝ}

def trunk (p : Parameters) (a b d D : ℝ) :=
  0.04*(rightEffort p b D+leftEffort p a d)

theorem trial_lower (hp : p.σ=5) (hr : r ∈ Icc a b) (hu : u-r ∈ Icc d D) (hd : 0 ≤ d) :
    trunk p a b d D ≤
      0.04*(∫ x, (x-r-(u-r))^2 ∂ProbabilityTheory.cond p.source (Ioi r)) := by
  rw [both_halves,trunk]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add
  · apply le_trans _ (cond_le (r:=r) (right_integrable p r D)
      (right_integrable p r (u-r)) (fun x => pow_le_pow_left₀ (le_max_right _ _)
        (max_le_max (sub_le_sub_left hu.2 _) le_rfl) _))
    exact le_trans (trial_right hp b (hd.trans (hu.1.trans hu.2))).symm.le
      (cond_increase hp hr.2 (rightUp _) (right_integrable p _ _) (right_integrable p _ _))
  rw [← trial_left hp a hd]
  exact (left_order hp hr.1 _).trans (cond_le (left_integrable p r d)
    (left_integrable p r (u-r)) (fun x => pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (sub_le_sub_right hu.1 _) le_rfl) _))

theorem price_exact (ht : T ∈ p.canonical) (r u : ℝ) :
    R (p.fit T) u + 0.04*(∫ x, (x-r-(u-r))^2 ∂ProbabilityTheory.cond p.source (Ioi r)) -
      Saving.E p r (Saving.A (R (p.fit T)) T r u) =
      ∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi r) := by
  have h₀ : (fun x => Saving.A (R (p.fit T)) T r u (x-r)) =
      fun x => R (p.fit T) u+0.04*(x-r-(u-r))^2-costAt p T x := by
    funext x
    rw [Saving.A,add_sub_cancel,costAt]
    ring
  have hi := (whole_integrable p r (u-r)).const_mul (0.04:ℝ)
  have hh : Integrable (fun x => R (p.fit T) u + 0.04*(x-r-(u-r))^2) p.source :=
    (integrable_const _).add hi
  have hj : Integrable (costAt p T) p.source := row_int ht.1 0.04
  rw [Saving.E,h₀,conditional_formula,conditional_formula,conditional_formula,
    integral_sub hh.integrableOn hj.integrableOn,
    integral_add (integrable_const _) hi.integrableOn,integral_const_mul,
    setIntegral_const,smul_eq_mul]
  have he := tpos p r
  rw [sub_div,add_div,show p.source.real (Ioi r) = tail p r from rfl,
    mul_div_cancel_left₀ _ he.ne']
  ring

theorem from_savings (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (ho : Opt 0.04 (R (p.fit T)) r u) (hr : r ∈ Icc a b)
    (hu : u-r ∈ Icc d D) (hd : 0 ≤ d) (hD : D ≤ 32)
    (hl : l ≤ r) (hv : v ≤ R (p.fit T) u) (hV : R (p.fit T) u ≤ V)
    (B : ℕ → ℝ) (hB : ∀ i ≤ 320, Saving.A (R (p.fit T)) T r u (Saving.knot i) ≤ B i) :
    v + trunk p a b d D - Saving.Aupper p l V B ≤
      ∫ x, costAt p T x ∂ProbabilityTheory.cond p.source (Ioi r) := by
  have hq := (Remote.canonical_policy ht).opt
  rw [hk] at hq
  have hm : Measurable (R (p.fit T)) := (actual ht).diff.continuous.measurable
  rw [←price_exact ht r u]
  exact sub_le_sub (add_le_add hv (trial_lower hp hr hu hd))
    (Saving.saved hp (R_nn _) hm ht.1.sig hq ho hl (hd.trans hu.1) (hu.2.trans hD) hV B hB)

end Wits.Gaussian.V14.Geo.OuterTrial
