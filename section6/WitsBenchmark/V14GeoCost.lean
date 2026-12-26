/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoPoint
public import WitsBenchmark.V14GeoPosterior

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
variable {θ A Q : ℝ}

theorem active_cost (ht : T ∈ p.canonical) (hw : Windows T a q) (hu : q ≤ 4.2)
    (hθ : 0.5 ≤ θ) (z : ℝ) :
    (∫ x in Ioi a, fee T (a+q) (a+z) (a+θ) x ∂p.source) ≤
      θ^2*(∫ x in Ioi a, piece T (a+q) (a+z) x ∂p.source) := by
  rw [← integral_const_mul]
  apply integral_mono_ae (fee_int ht _ _ _).integrableOn
    ((piece_int ht.1.sig p _ _).const_mul (θ^2)).integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (cutoff_ae p (a+q))] with x hx hn
  by_cases hh : x ∈ Iic (a+q)
  · have hx' : a < x := hx
    have hxr := lt_of_le_of_ne (show x ≤ a+q from hh) hn
    obtain ⟨h1,h2⟩ := hw.active x ⟨hx'.le,hxr⟩
    have hs := gamma_spec (show x-a ∈ Icc (0:ℝ) 4.2 by constructor <;> linarith)
    exact mul_le_mul_of_nonneg_right (active_fee hθ ⟨h1,h2.trans hs.1.2⟩) (piece_nn T _ _ _)
  simp [fee,piece,hh]

theorem active_total (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 4.2) (hw : Windows T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hθ : 0.5 ≤ θ) :
    (∫ x in Ioi a, fee T (a+q) (a+z) (a+θ) x ∂p.source)/tail p (a+q)
      ≤ θ^2 * ∑ i ∈ Finset.range 42, slab p A Q y i := by
  have hi := piece_int ht.1.sig p (a+q) (a+z)
  have he := integral_add_compl (s:=Iic a) measurableSet_Iic hi
  have hh := slab_control ht.1.sig hp ha hq hQ hw hy hc
  rw [compl_Iic] at he
  unfold accum at hh
  rw [piece_whole T p (by linarith : a+q ≤ a+Q),← he,add_sub_cancel_left] at hh
  apply le_trans (div_le_div_of_nonneg_right (active_cost ht hw (hq.trans hQ.2) hθ z) (tpos p _).le)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem old_cost (ht : T ∈ p.canonical) (hw : Windows T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hθ : 0.5 ≤ θ) (hh : 2 ≤ θ*y) :
    (∫ x in Iic (a+(-4.1)), fee T (a+q) (a+z) (a+θ) x ∂p.source)
      ≤ θ^2*(150*bell (y+5.59)) := by
  have hn : 0 ≤ θ^2*(150*bell (y+5.59)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (phi_pos 0 _).le)
  have h1 : p.source.real (Iic (a+(-4.1))) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  apply le_trans _ (mul_le_of_le_one_left hn h1)
  rw [mass_const]
  apply setIntegral_mono_on (fee_int ht _ _ _).integrableOn (integrable_const _) measurableSet_Iic
  intro x hx
  by_cases h : x ∈ Iic (a+q)
  · rw [fee,piece,indicator_of_mem h]
    exact earlier_fee hθ hc hy hh (hw.remote x hx)
  simpa [fee,piece,h] using hn

theorem recent_cost (ht : T ∈ p.canonical) (hw : Windows T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hθ : 0.5 ≤ θ) (hh : 2 ≤ θ*y) :
    (∫ x in Ioc (a+(-4.1)) a, fee T (a+q) (a+z) (a+θ) x ∂p.source)
      ≤ p.source.real (Ioc (a+(-4.1)) a)*(θ^2*bell y) := by
  rw [mass_const]
  apply setIntegral_mono_on (fee_int ht _ _ _).integrableOn (integrable_const _) measurableSet_Ioc
  intro x hx
  by_cases h : x ∈ Iic (a+q)
  · rw [fee,piece,indicator_of_mem h]
    exact left_fee hθ hc hy hh (hw.prior x hx.2)
  have hn : 0 ≤ θ^2*bell y := mul_nonneg (sq_nonneg _) (phi_pos 0 _).le
  simpa [fee,piece,h] using hn

end Wits.Gaussian.V14.Geo
