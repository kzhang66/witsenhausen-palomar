/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoConvex_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q L U c : ℝ}

theorem step_upper (ht : Measurable T) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hl : L ≤ U) (hu : U ≤ Q) (hs : ∀ x ∈ Ioc (a+L) (a+U), x<a+q → T x-a ≤ c)
    (hy : y ≤ z) (hc : c ≤ y) :
    (accum p T (a+q) (a+z) (a+U)-accum p T (a+q) (a+z) (a+L))/tail p (a+q)
      ≤ weight p A Q L U * bell (y-c) := by
  rw [increment ht p _ _ (by linarith : a+L ≤ a+U),weight_eq p A Q hl]
  have hφ : 0 ≤ bell (y-c) := (phi_pos 0 _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (block_mono (L:=L) hp ha hq hu) hφ)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (tpos p _).le
  exact piece_upper ht p measurableSet_Ioc hs hy hc

theorem step_lower (ht : Measurable T) (hp : p.σ=5) (ha : A ≤ a) (hq : Q ≤ q)
    (hl : L ≤ U) (hu : U ≤ Q)
    (hs : ∀ x ∈ Ioc (a+L) (a+U), x<a+q → -c ≤ T x-a ∧ T x-a ≤ y) :
    weight p A Q L U * bell (y+c) ≤
      (accum p T (a+q) (a+y) (a+U)-accum p T (a+q) (a+y) (a+L))/tail p (a+q) := by
  rw [increment ht p _ _ (by linarith : a+L ≤ a+U),weight_eq p A Q hl]
  have hφ : 0 ≤ bell (y+c) := (phi_pos 0 _).le
  refine le_trans (mul_le_mul_of_nonneg_right (block_mono (L:=L) hp ha hq (hu.trans hq)) hφ) ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (tpos p _).le
  exact piece_lower ht p measurableSet_Ioc (fun x hx => by linarith [hx.2]) hs

theorem remote_prefix (ht : Measurable T) (p : Parameters) (a q : ℝ)
    (hs : ∀ x ≤ a+(-4.1), T x-a ≤ -5.59) (hy : y ≤ z) (hc : 1.5 ≤ y) :
    accum p T (a+q) (a+z) (a+(-4.1)) ≤ 150*bell (y+5.59) := by
  have hφ : 0 ≤ bell (y+5.59) := (phi_pos 0 _).le
  have hu : p.source.real (Iic (a+(-4.1))) ≤ 150 := by
    apply le_trans (measureReal_mono (subset_univ _))
    rw [probReal_univ]
    norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu hφ)
  rw [show y+5.59 = y-(-5.59) by ring]
  exact piece_upper ht p measurableSet_Iic (fun x hx _ => hs x hx) hy (by linarith)

end Wits.Gaussian.V14.Geo
