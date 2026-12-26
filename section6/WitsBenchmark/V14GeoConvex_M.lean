/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GeoArithmetic_M

@[expose] public section

/-! ### V14GeoConvex -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}

theorem bell_diff (x : ℝ) : HasDerivAt bell (-x*bell x) x := by
  have he : bell = fun t => unitFactor * W t 0 := funext (normalize 0)
  rw [he]
  convert (WD x 0).const_mul unitFactor using 1
  ring

theorem bell_second (x : ℝ) : HasDerivAt (deriv bell) ((x^2-1)*bell x) x := by
  rw [show deriv bell = fun t => -t*bell t from funext fun t => (bell_diff t).deriv]
  refine HasDerivAt.congr_deriv (((hasDerivAt_id' x).fun_neg.fun_mul (bell_diff x))) (Eq.symm ?_)
  ring

theorem bell_slope : MonotoneOn (deriv bell) (Ici 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x _ => (bell_second x).continuousAt.continuousWithinAt)
    (fun x _ => (bell_second x).differentiableAt.differentiableWithinAt)
  intro x hx
  have h : 1 ≤ x := interior_subset hx
  rw [(bell_second x).deriv]
  exact mul_nonneg (by nlinarith) (phi_pos 0 x).le

theorem bell_tangent (hx : 1 ≤ x) (hy : 1 ≤ y) :
    bell x + deriv bell x * (y-x) ≤ bell y := by
  let F := fun t => bell t - deriv bell x * (t-x)
  have hF (t : ℝ) : HasDerivAt F (deriv bell t - deriv bell x) t := by
    convert (bell_diff t).sub (((hasDerivAt_id' t).sub_const x).const_mul (deriv bell x)) using 1
    rw [(bell_diff t).deriv,mul_one]
  have hh : F x ≤ F y := by
    rcases le_total x y with h|h
    · have hs : MonotoneOn F (Ici x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici _)
          (fun t _ => (hF t).continuousAt.continuousWithinAt)
          (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
        intro t ht
        have he : x ≤ t := interior_subset ht
        rw [(hF t).deriv]
        exact sub_nonneg.mpr (bell_slope hx (hx.trans he) he)
      exact hs (show x ∈ Ici x from le_refl x) h h
    have hs : AntitoneOn F (Icc 1 x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun t _ => (hF t).continuousAt.continuousWithinAt)
        (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
      intro t ht
      have he : t ∈ Icc 1 x := interior_subset ht
      rw [(hF t).deriv]
      exact sub_nonpos.mpr (bell_slope he.1 hx he.2)
    exact hs ⟨hy,h⟩ ⟨hx,le_rfl⟩ h
  unfold F at hh
  linarith only [hh]

theorem convex_average {n : ℕ} {m g : ℕ → ℝ} {M β : ℝ}
    (hm : ∀ i ∈ Finset.range n, 0 ≤ m i)
    (hg : ∀ i ∈ Finset.range n, 0 ≤ g i)
    (ht : ∑ i ∈ Finset.range n, m i = M)
    (hb : ∑ i ∈ Finset.range n, m i*g i = M*β)
    (hβ : 0 ≤ β) (hy : 1 ≤ y) :
    M*bell (y+β) ≤ ∑ i ∈ Finset.range n, m i*bell (y+g i) := by
  let D := deriv bell (y+β)
  have hh : ∑ i ∈ Finset.range n, (m i*(bell (y+β)-D*β)+m i*g i*D)
      ≤ ∑ i ∈ Finset.range n, m i*bell (y+g i) := by
    apply Finset.sum_le_sum
    intro i hi
    have he := bell_tangent (show 1 ≤ y+β by linarith)
      (show 1 ≤ y+g i by linarith [hg i hi])
    unfold D
    linarith only [mul_le_mul_of_nonneg_left he (hm i hi)]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,ht,hb] at hh
  linarith only [hh]

end Wits.Gaussian.V14.Geo
end
end

/-! ### V14GeoStep -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 250000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q L U c : ℝ}

def weight (p : Parameters) (A Q L U : ℝ) :=
  (tail p (A+L)-tail p (A+U))/tail p (A+Q)

theorem weight_eq (p : Parameters) (A Q : ℝ) (h : L ≤ U) :
    weight p A Q L U = p.source.real (Ioc (A+L) (A+U))/tail p (A+Q) := by
  rw [weight,span p (by linarith : A+L ≤ A+U)]

theorem weight_nn (p : Parameters) (A Q : ℝ) (h : L ≤ U) :
    0 ≤ weight p A Q L U := by
  rw [weight_eq p A Q h]
  exact div_nonneg measureReal_nonneg (tpos p _).le

theorem mass_const (p : Parameters) (S : Set ℝ) (m : ℝ) :
    p.source.real S*m = ∫ _x in S, m ∂p.source := by rw [setIntegral_const,smul_eq_mul]

theorem cutoff_ae (p : Parameters) (r : ℝ) : ∀ᵐ x ∂p.source, x ≠ r := by
  rw [ae_iff]
  simp

theorem piece_upper (ht : Measurable T) (p : Parameters) {S : Set ℝ} (hS : MeasurableSet S)
    (hs : ∀ x ∈ S, x<r → T x-a ≤ c)
    (hy : y ≤ z) (hc : c ≤ y) :
    (∫ x in S, piece T r (a+z) x ∂p.source) ≤ p.source.real S*bell (y-c) := by
  rw [mass_const]
  apply integral_mono_ae (piece_int ht p r (a+z)).integrableOn (integrable_const (bell (y-c)))
  filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae (cutoff_ae p r)] with x hx hn
  by_cases hh : x ∈ Iic r
  · rw [piece,indicator_of_mem hh]
    exact upper_φ (hs x hx (lt_of_le_of_ne hh hn)) hy hc
  have hφ : 0 ≤ bell (y-c) := (phi_pos 0 _).le
  simp [piece,hh,hφ]

theorem piece_lower (ht : Measurable T) (p : Parameters) {S : Set ℝ} (hS : MeasurableSet S)
    (hr : ∀ x ∈ S, x ≤ r) (hs : ∀ x ∈ S, x<r → -c ≤ T x-a ∧ T x-a ≤ y) :
    p.source.real S*bell (y+c) ≤ ∫ x in S, piece T r (a+y) x ∂p.source := by
  rw [mass_const]
  apply integral_mono_ae (integrable_const (bell (y+c))) (piece_int ht p r (a+y)).integrableOn
  filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae (cutoff_ae p r)] with x hx hn
  have hh := hr x hx
  rw [piece,indicator_of_mem (show x ∈ Iic r from hh)]
  exact lower_φ (hs x hx (lt_of_le_of_ne hh hn)).1 (hs x hx (lt_of_le_of_ne hh hn)).2

end Wits.Gaussian.V14.Geo
end
end
