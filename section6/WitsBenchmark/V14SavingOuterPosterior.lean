/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterMoment
public import WitsBenchmark.V14SavingOuterEnvelope
public import WitsBenchmark.V14SavingOuterDeficit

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


theorem upper_value (hw : Frame p T r a q) (hq : q ≤ 5.75)
    (hx : x < a+q) : T x ≤ a+1.15 := by
  rcases le_or_gt x a with h|h
  · linarith only [hw.prior x h]
  linarith only [(hw.live x ⟨h,hx⟩).2,hx,hq]

theorem current_lower (ht : T ∈ p.canonical) (hw : Frame p T r a q)
    (hy : 1.5 ≤ y) (hq : q ≤ 5.75) :
    (tail p r - tail p (a+q))*bell (a+y-T r) ≤
      ∫ x, piece T (a+q) (a+y) x ∂p.source := by
  have hr := hw.before.trans (le_add_of_nonneg_right hw.nonneg)
  have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
  rw [← span p hr,show a+y-T r=y+(a-T r) by ring]
  refine le_trans ?_ (setIntegral_le_integral (s:=Ioc r (a+q))
    (piece_int ht.1.sig p _ _) (.of_forall fun x => piece_nn T _ _ _))
  apply piece_lower ht.1.sig p measurableSet_Ioc (fun x hx => hx.2)
  exact fun x hx h => ⟨by linarith only [hm hx.1.le],by linarith only [upper_value hw hq h,hy]⟩

theorem deficit_scaled (hp : p.σ=5) (ha : 10 ≤ a) (hr : 1.9 ≤ a-r) (hq : 1.2 ≤ q)
    (hy : 1.5 ≤ y) :
    tail p r * (3.3*exp (-(4.2*(1.45+y)))) ≤ 0.00004*(tail p r-tail p (a+q)) := by
  have he := final_deficit hp ha hr hq hy
  rw [div_lt_iff₀ (lt_trans (by norm_num) (remaining_mass hp ha hr hq))] at he
  have hh := mul_le_mul_of_nonneg_left he.le (tpos p r).le
  rw [mul_left_comm (tail p r) 0.00004,mul_sub,mul_one,mul_div_cancel₀ _ (tpos p r).ne'] at hh
  exact hh

theorem posterior_lower (ht : T ∈ p.canonical) (hp : p.σ=5)
    (ha : 10 ≤ a) (hr : 1.9 ≤ a-r) (hq : 1.2 ≤ q) (hq' : q ≤ 5.75)
    (hw : Frame p T r a q) (hy : 1.5 ≤ y) :
    T r-0.00004 ≤ Packet.H p.source (Iic (a+q)) T (a+y) := by
  let w := a+y-T r
  have hr' := hw.before.trans (le_add_of_nonneg_right hw.nonneg)
  have hh := deficit_moment ht hr' w
  rw [show T r+w=a+y by unfold w;ring] at hh
  have hs := U_decay ht hw.jump hw.risk hy (show y ≤ w by unfold w;linarith only [hw.offset.1])
  have he := (mul_le_mul_of_nonneg_left hs (tpos p _).le).trans (deficit_scaled hp ha hr hq hy)
  have hm := hh.trans (mul_le_mul_of_nonneg_left he (show 0 ≤ bell w from (phi_pos 0 _).le))
  have hl := current_lower ht hw hy hq'
  apply le_of_mul_le_mul_left _ ((density_data ht (a+q)).2 (a+y))
  rw [retained_first ht,prefix_integral ht.1.sig,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (tpos p _).le
  unfold w at hm
  linarith only [hm,hl]


end Wits.Gaussian.V14.Geo.OuterTrial
