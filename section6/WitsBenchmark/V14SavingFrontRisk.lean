/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingFrontMean_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q θ : ℝ}
theorem active_cost (ht : T ∈ p.canonical) (hw : Saving.Front.Window T a q) (hu : q ≤ 4.2)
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
    exact mul_le_mul_of_nonneg_right (active_fee hθ ⟨h1,by linarith⟩) (piece_nn T _ _ _)
  simp [fee,piece,hh]

theorem active_total (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 4.2) (hw : Saving.Front.Window T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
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

theorem old_cost (ht : T ∈ p.canonical) (hw : Saving.Front.Window T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hθ : 0.5 ≤ θ) (hh : 2 ≤ θ*y) :
    (∫ x in Iic (a+(-4)), fee T (a+q) (a+z) (a+θ) x ∂p.source)
      ≤ θ^2*(150*bell (y+5.59)) := by
  have hn : 0 ≤ θ^2*(150*bell (y+5.59)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (phi_pos 0 _).le)
  have h1 : p.source.real (Iic (a+(-4))) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  apply le_trans _ (mul_le_of_le_one_left hn h1)
  rw [mass_const]
  apply setIntegral_mono_on (fee_int ht _ _ _).integrableOn (integrable_const _) measurableSet_Iic
  intro x hx
  by_cases h : x ∈ Iic (a+q)
  · rw [fee,piece,indicator_of_mem h]
    exact earlier_fee hθ hc hy hh (hw.remote x hx)
  simpa [fee,piece,h] using hn

theorem recent_cost (ht : T ∈ p.canonical) (hw : Saving.Front.Window T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hθ : 0.5 ≤ θ) (hh : 2 ≤ θ*y) :
    (∫ x in Ioc (a+(-4)) a, fee T (a+q) (a+z) (a+θ) x ∂p.source)
      ≤ p.source.real (Ioc (a+(-4)) a)*(θ^2*bell y) := by
  rw [mass_const]
  apply setIntegral_mono_on (fee_int ht _ _ _).integrableOn (integrable_const _) measurableSet_Ioc
  intro x hx
  by_cases h : x ∈ Iic (a+q)
  · rw [fee,piece,indicator_of_mem h]
    exact left_fee hθ hc hy hh (hw.prior x hx.2)
  have hn : 0 ≤ θ^2*bell y := mul_nonneg (sq_nonneg _) (phi_pos 0 _).le
  simpa [fee,piece,h] using hn

theorem past_total (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : 0 ≤ Q) (hw : Saving.Front.Window T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hθ : 0.5 ≤ θ) (hh : 2 ≤ θ*y) :
    (∫ x in Iic a, fee T (a+q) (a+z) (a+θ) x ∂p.source)/tail p (a+q)
      ≤ θ^2*(150*bell (y+5.59)/tail p (A+Q) + weight p A Q (-4) 0*bell y) := by
  have hd : Disjoint (Iic (a+(-4))) (Ioc (a+(-4)) a) :=
    disjoint_left.mpr (fun _ hx hy => not_lt.mpr hx hy.1)
  have hu : Iic a = Iic (a+(-4)) ∪ Ioc (a+(-4)) a := by
    ext x
    simp only [mem_union,mem_Iic,mem_Ioc]
    constructor
    · intro h
      rcases le_or_gt x (a+(-4)) with hx|hx
      · exact Or.inl hx
      exact Or.inr ⟨hx,h⟩
    rintro (h|⟨_,h⟩) <;> linarith
  have hi := fee_int ht (a+q) (a+z) (a+θ)
  rw [hu,setIntegral_union hd measurableSet_Ioc hi.integrableOn hi.integrableOn,add_div,mul_add]
  apply add_le_add
  · have hs : tail p (A+Q) ≤ tail p (a+q) := measureReal_mono (Ioi_subset_Ioi (by linarith))
    have hn : 0 ≤ θ^2*(150*bell (y+5.59)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (phi_pos 0 _).le)
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (old_cost ht hw hy hc hθ hh) (tpos p _).le).trans
      (div_le_div_of_nonneg_left hn (tpos p _) hs)
  have hb := block_mono (L:=-4) hp ha hq hQ
  rw [add_zero,add_zero] at hb
  have hp' := div_le_div_of_nonneg_right (recent_cost ht hw hy hc hθ hh) (tpos p (a+q)).le
  rw [weight_eq p A Q (by norm_num : (-4:ℝ) ≤ 0),add_zero]
  have hn : 0 ≤ θ^2*bell y := mul_nonneg (sq_nonneg _) (phi_pos 0 _).le
  refine hp'.trans ?_
  convert mul_le_mul_of_nonneg_right hb hn using 1 <;> ring

theorem retained_cost (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 4.2) (hw : Saving.Front.Window T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hθ : 0.5 ≤ θ) (hh : 2 ≤ θ*y) :
    Packet.P p.source (Iic (a+q)) T (a+z) *
      (a+θ-Packet.H p.source (Iic (a+q)) T (a+z))^2 ≤ θ^2*envelope p A Q y := by
  apply le_trans (conditional_jensen ht _ _ _)
  have hi := fee_int ht (a+q) (a+z) (a+θ)
  rw [← integral_add_compl (s:=Iic a) measurableSet_Iic hi,compl_Iic,add_div,envelope_sum,mul_add]
  exact add_le_add (past_total ht hp ha hq hQ.1 hw hy hc hθ hh)
    (active_total ht hp ha hq hQ hw hy hc hθ)

end Wits.Gaussian.V14.Geo.Opening
