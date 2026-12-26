/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketInner
public import WitsBenchmark.PracPocketApply

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ}
def TwoSides (μ : Measure ℝ) (S : Set ℝ) (a : ℝ) : Prop :=
  ∃ (ν σ τ : Measure ℝ) (_ : IsProbabilityMeasure ν) (_ : IsProbabilityMeasure σ)
    (_ : IsProbabilityMeasure τ) (A m n : ℝ),
  Mix μ ν σ τ A m n ∧ (∀ᵐ v ∂ν, v ∈ S) ∧ m ≤ 2.6*A ∧ n ≤ 2.6*A ∧
  (∀ᵐ v ∂σ, 5.67 ≤ 1*(v-a)) ∧ ∀ᵐ v ∂τ, 5.67 ≤ -1*(v-a)

theorem central_curve (hs : TwoSides μ S a) (hw : Radius S a w)
    (hk : InnerEstimate w k) (hx : x ∈ S) :
    k ≤ deriv (deriv (R (post μ))) x/2 := by
  obtain ⟨ν,σ,τ,hν,hσ,hτ,A,m,n,hm,hh,hp,hn,hg,hg'⟩ := hs
  obtain ⟨h0,h1,i,id',im,ib,ik⟩ := hk
  obtain ⟨hl,hr⟩ := abs_le.mp (hw x hx)
  have h2 : Far (rebase σ x) 1 i := by
    apply shift_far
    filter_upwards [hg] with v hv
    linarith only [id',hv,hr]
  have h3 : Far (rebase τ x) (-1) i := by
    apply shift_far
    filter_upwards [hg'] with v hv
    linarith only [id',hv,hl]
  have h4 : Population (rebase μ x) (rebase ν x) (rebase σ x) (rebase τ x)
      A m n w (w+(x-a)) i i :=
    ⟨shift_mass hm x,shift_band hh h0 h1 hw hx,h2,h3,
      by rw [im];exact hp,by rw [im];exact hn,
      by linarith only [ib,hr],by linarith only [ib,hl]⟩
  exact ik.trans (lemma_S4_2 h4).2.2

def Valley (F : ℝ → ℝ) (S : Set ℝ) (a : ℝ) :=
  Forced F ∧ deriv F a = 0 ∧ a ∈ S ∧ IsPreconnected S ∧
    ∀ v ∈ S, ∃ x, |x-a| ≤ 4.15 ∧ Opt 0.04 F x v

theorem growth (hf : Valley F S a) (hb : ∀ v ∈ S, k ≤ deriv (deriv F) v/2)
    (hl : l ∈ S) (hr : r ∈ S) (hx : l < r) :
    k*(r-l) ≤ deriv F r/2-deriv F l/2 := by
  have hd (x : ℝ) := (hf.1.diff₂ x).hasDerivAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (deriv F) (deriv (deriv F)) hx
    hf.1.diff₂.continuous.continuousOn (fun z _ => hd z)
  rw [eq_div_iff (sub_ne_zero.mpr hx.ne')] at he
  have hm := hb z (hf.2.2.2.1.ordConnected.out hl hr (Ioo_subset_Icc_self hz))
  linarith only [he,mul_le_mul_of_nonneg_right hm (sub_pos.mpr hx).le]

theorem tighten (hf : Valley (R (post μ)) S a) (hs : TwoSides μ S a)
    (hw : Radius S a w) (hk : InnerEstimate w k)
    (hy : 0 < y) (hp : 0 < k+0.04) (hc : 0.04*4.15 ≤ (k+0.04)*y) :
    Radius S a y := by
  intro v hv
  obtain ⟨x,hx,ho⟩ := hf.2.2.2.2 v hv
  have he := Wits.stationary ho (hf.1.diff _).hasDerivAt
  rw [abs_le]
  constructor
  · by_contra! hi
    have hh := growth hf (fun _ h => central_curve hs hw hk h) hv hf.2.2.1 (by linarith only [hi,hy])
    linarith only [hh,hf.2.1,he,(abs_le.mp hx).1,hc,mul_lt_mul_of_pos_left hi hp]
  by_contra! hi
  have hh := growth hf (fun _ h => central_curve hs hw hk h) hf.2.2.1 hv (by linarith only [hi,hy])
  linarith only [hh,hf.2.1,he,(abs_le.mp hx).2,hc,mul_lt_mul_of_pos_left hi hp]

theorem central_sequence (hf : Valley (R (post μ)) S a) (hs : TwoSides μ S a)
    (hw : Radius S a 0.52) (hv : v ∈ S) :
    |v-a| ≤ 0.173 ∧ 0.939562 ≤ deriv (deriv (R (post μ))) v/2 := by
  have h1 : Radius S a 0.36 := tighten hf hs hw inner520 (by norm_num) (by norm_num) (by norm_num)
  have h2 : Radius S a 0.25 := tighten hf hs h1 inner360 (by norm_num) (by norm_num) (by norm_num)
  have h3 : Radius S a 0.19 := tighten hf hs h2 inner250 (by norm_num) (by norm_num) (by norm_num)
  have h4 : Radius S a 0.173 := tighten hf hs h3 inner190 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h4 v hv,central_curve hs h4 inner173 hv⟩

end Wits.Gaussian.Local.Scatter.Narrow
