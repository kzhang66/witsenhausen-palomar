/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterScale
public import WitsBenchmark.V14SavingOuterPrior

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


variable {A Q L θ : ℝ}

structure Frame (p : Parameters) (T : ℝ → ℝ) (r a q : ℝ) : Prop where
  jump : 4.2 ≤ T r-leftSignal T r
  risk : R (p.fit T) (T r) ≤ 0.24
  offset : a-T r ∈ Icc (0:ℝ) 0.46
  before : r ≤ a
  prior : ∀ x ≤ a, T x ≤ a
  nonneg : 0 ≤ q
  live : Active T a q

theorem current_part (ht : Measurable T) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 5.75) (hw : Active T a q) (hy : y ≤ z) (hc : 1.5 ≤ y) :
    (∫ x in Ioi a, piece T (a+q) (a+z) x ∂p.source) / tail p (a+q) ≤
      ∑ i ∈ Finset.range 23, slab p A Q y i := by
  have hi := piece_int ht p (a+q) (a+z)
  have he := integral_add_compl (s:=Iic a) measurableSet_Iic hi
  have hh := slab_control ht hp ha hq hQ hw hy hc
  rw [compl_Iic] at he
  unfold accum at hh
  rwa [piece_whole T p (by linarith : a+q ≤ a+Q),← he,add_sub_cancel_left] at hh

theorem prefix_bound (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hr : a-r ≤ L) (hQ : Q ∈ Icc (0:ℝ) 5.75) (hw : Frame p T r a q)
    (hy : y ≤ z) (hc : 1.5 ≤ y) :
    Packet.P p.source (Iic (a+q)) T (a+z) ≤ envelope p A Q L y := by
  have hx := hw.before.trans (le_add_of_nonneg_right hw.nonneg)
  have hh := (prior_both ht hw.jump hw.risk hw.offset hx hc hy (le_refl 0.61)).1
  rw [prefix_integral ht.1.sig,← one_mul (envelope _ _ _ _ _)]
  apply sum_bound hp ha hq hQ.1 hr hw.before (by norm_num) (piece_int ht.1.sig p _ _)
    (by rwa [one_mul]) _ _ hw.nonneg
  · intro x h
    rw [one_mul,piece,indicator_of_mem (show x ∈ Iic (a+q) from
      h.2.trans (le_add_of_nonneg_right hw.nonneg))]
    simpa only [sub_zero] using upper_φ (show T x-a ≤ 0 from sub_nonpos.mpr (hw.prior x h.2))
      hy (by linarith : 0 ≤ y)
  rw [one_mul]
  exact current_part ht.1.sig hp ha hq hQ hw.live hy hc

theorem active_price (ht : T ∈ p.canonical) (hw : Active T a q)
    (hq : q ≤ 5.75) (hθ : 0.61 ≤ θ) (z : ℝ) :
    (∫ x in Ioi a, fee T (a+q) (a+z) (a+θ) x ∂p.source) ≤
      θ^2 * ∫ x in Ioi a, piece T (a+q) (a+z) x ∂p.source := by
  rw [← integral_const_mul]
  apply integral_mono_ae (fee_int ht _ _ _).integrableOn
    ((piece_int ht.1.sig p _ _).const_mul (θ^2)).integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (cutoff_ae p (a+q))] with x hx hn
  by_cases hh : x ∈ Iic (a+q)
  · have hxr := lt_of_le_of_ne (show x ≤ a+q from hh) hn
    obtain ⟨h1,h2⟩ := hw x ⟨hx,hxr⟩
    have h₀ : (a+θ-T x)^2 ≤ θ^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) _
    exact mul_le_mul_of_nonneg_right h₀ (piece_nn T _ _ _)
  simp [fee,piece,hh]

theorem price_bound (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hr : a-r ≤ L) (hQ : Q ∈ Icc (0:ℝ) 5.75) (hw : Frame p T r a q)
    (hy : y ≤ z) (hc : 1.5 ≤ y) (hθ : 0.61 ≤ θ) (h₂ : 2 ≤ θ*y) :
    (∫ x, fee T (a+q) (a+z) (a+θ) x ∂p.source) / tail p (a+q) ≤
      θ^2 * envelope p A Q L y := by
  have hx := hw.before.trans (le_add_of_nonneg_right hw.nonneg)
  have hh := (prior_both ht hw.jump hw.risk hw.offset hx hc hy hθ).2
  apply sum_bound hp ha hq hQ.1 hr hw.before (sq_nonneg _) (fee_int ht _ _ _) hh _ _ hw.nonneg
  · intro x h
    rw [fee,piece,indicator_of_mem (show x ∈ Iic (a+q) from
      h.2.trans (le_add_of_nonneg_right hw.nonneg))]
    exact left_fee (by linarith) hc hy h₂ (sub_nonpos.mpr (hw.prior x h.2))
  apply le_trans (div_le_div_of_nonneg_right (active_price ht hw.live (hq.trans hQ.2) hθ z)
    (tpos p _).le)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (current_part ht.1.sig hp ha hq hQ hw.live hy hc) (sq_nonneg _)


end Wits.Gaussian.V14.Geo.OuterTrial
