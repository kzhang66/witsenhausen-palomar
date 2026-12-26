/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracTraceApplied

@[expose] public section

/-! ### PracTraceShift -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

def RootAt (f : ℝ → ℝ) (a x d : ℝ) := deriv f (a+d) = 0.08*(x-d)

theorem root_opt (hf : Forced f) (ho : Opt 0.04 f (a+x) (a+d)) : RootAt f a x d := by
  unfold RootAt
  linarith only [Wits.stationary ho (hf.diff _).hasDerivAt]

def offsetNum (d μ θ z : ℝ) := likelihood d z*(1+μ*d*(z-d))-θ

def offsetTest (d μ ℓ θ c : ℝ) :=
  0 ≤ ℓ ∧ μ ∈ Icc (0:ℝ) 1 ∧
    SquareTest (shiftDen d μ ((1-μ)/d) ℓ θ) (offsetNum d μ θ) c

def shiftedFloor (ρ d μ ℓ c : ℝ) :=
  d*(μ+(1-μ)/2)+(d*(1+μ)-(ℓ+(1-μ)/d)*ρ-c)/0.08

theorem eq_S4_17 (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a ≤ ρ) (hd : 0 < d)
    (ho : Opt 0.04 (R (p.fit T)) (a+x) (a+d))
    (hs : offsetTest d μ ℓ θ c) : shiftedFloor ρ d μ ℓ c ≤ x := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  let k := (1-μ)/d
  have hdk : d*k = 1-μ := by unfold k;field_simp
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr hs.2.1.2) hd.le
  have hn : shiftNum d μ k θ = offsetNum d μ θ := by
    ext z
    unfold shiftNum offsetNum
    rw [mul_add d, hdk]
    ring
  have h0 : SquareTest (shiftDen d μ k ℓ θ) (shiftNum d μ k θ) c := by
    rw [hn];exact hs.2.2
  have h1 := real_shift (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv h0 a
  have hd' : deriv (R (p.fit T)) (a+d) = 0.08*(x-d) := root_opt (actual ht) ho
  change 2*d*μ+d^2*k-c ≤ μ*deriv (R (p.fit T)) (a+d)+k*R (p.fit T) (a+d)+
    ℓ*R (p.fit T) a-θ*deriv (R (p.fit T)) a at h1
  rw [hd',ha.2] at h1
  have h2 : R (p.fit T) (a+d) ≤ ρ+0.04*d*(2*x-d) := by
    have hh := ho a
    unfold row at hh
    linarith only [hh,hr]
  change d*(μ+(1-μ)/2)+(d*(1+μ)-(ℓ+k)*ρ-c)/0.08 ≤ x
  rw [← le_sub_iff_add_le',div_le_iff₀ (by norm_num)]
  linarith only [h1,mul_le_mul_of_nonneg_left h2 hk,mul_le_mul_of_nonneg_left hr hs.1,
    congrArg (fun y => y*d) hdk,congrArg (fun y => y*x) hdk]

def curvedFloor (ρ L d ℓ t c : ℝ) := 1+ℓ*(d^2-ρ)-0.08*t*(L-d)-c

theorem eq_S4_18 (ht : T ∈ p.canonical) (hr : R (p.fit T) a ≤ ρ)
    (hℓ : 0 ≤ ℓ) (hu : t=0 ∨ (0 ≤ t ∧ x ≤ L ∧ RootAt (R (p.fit T)) a x d))
    (hs : SquareTest (curveDen d ℓ t) (curveNum d ℓ t) c) :
    curvedFloor ρ L d ℓ t c ≤ deriv (deriv (R (p.fit T))) (a+d)/2 := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have h1 := real_curve (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv hs a
  have h2 : t*deriv (R (p.fit T)) (a+d) ≤ 0.08*t*(L-d) := by
    rcases hu with rfl|⟨h0,hL,hs'⟩
    · simp
    unfold RootAt at hs'
    rw [hs']
    linarith only [mul_le_mul_of_nonneg_left hL h0]
  unfold curvedFloor
  apply le_trans _ h1
  change _ ≤ 1+ℓ*(d^2-R (p.fit T) a)-t*deriv (R (p.fit T)) (a+d)-c
  linarith only [h2,mul_le_mul_of_nonneg_left hr hℓ]

end Wits.Gaussian.Local.Low
end
end

/-! ### PracTraceTravel -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

def firstTravel (d θ D ℓ ρ c : ℝ) :=
  d+(1-θ)*D + (2*d-ℓ*ρ-c)/0.08
def secondTravel (d θ D ℓ ρ c : ℝ) :=
  d/2+(1-θ/d)*D + (ℓ*d^2+2*d*θ-(ℓ+1)*ρ-c)/(0.08*d)

theorem risk_travel (ho : Opt 0.04 f (r+s) (u+d)) :
    f (u+d) ≤ f u + 0.04*d*(2*s-2*(u-r)-d) := by
  have hi := ho u
  unfold row at hi
  linarith only [hi]

theorem first_travel (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ho : Opt 0.04 (R h) r u) (hp : Opt 0.04 (R h) (r+s) (u+d)) (hr : R h u ≤ ρ)
    (hℓ : 0 ≤ ℓ) (hθ : θ ≤ 1) (hh : D ≤ u-r)
    (hs : SquareTest (shiftDen d 1 0 ℓ θ) (shiftNum d 1 0 θ) c) : firstTravel d θ D ℓ ρ c ≤ s := by
  have hf := forced hc hm hb hg
  have h1 := real_shift hc hm hb hg hs u
  have h2 := Wits.stationary ho (hf.diff _).hasDerivAt
  have h3 := Wits.stationary hp (hf.diff _).hasDerivAt
  unfold firstTravel
  rw [← le_sub_iff_add_le',div_le_iff₀ (by norm_num)]
  have h4 := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hθ)
  have h5 := mul_le_mul_of_nonneg_left hr hℓ
  linarith only [h1,h3,h4,h5,congrArg (fun z : ℝ => θ*z) h2]

theorem second_travel (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ho : Opt 0.04 (R h) r u) (hp : Opt 0.04 (R h) (r+s) (u+d)) (hr : R h u ≤ ρ)
    (hd : 0 < d) (hℓ : 0 ≤ ℓ) (hθ : θ ≤ d) (hh : D ≤ u-r)
    (hs : SquareTest (effortDen d ℓ θ) (effortNum d ℓ θ) c) : secondTravel d θ D ℓ ρ c ≤ s := by
  have hf := forced hc hm hb hg
  have h1 := real_effort hc hm hb hg hs u
  have h2 := Wits.stationary ho (hf.diff _).hasDerivAt
  have h3 := risk_travel hp
  have h4 := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hθ)
  have h5 := mul_le_mul_of_nonneg_left hr hℓ
  unfold secondTravel
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  rw [show (s - (d/2+(1-θ/d)*D))*(0.08*d) =
      (s-d/2)*(0.08*d)-(d-θ)*D*0.08 by field_simp;ring]
  linarith only [h1,h3,h4,h5,hr,congrArg (fun z : ℝ => θ*z) h2]

theorem far_travel (hp : Opt 0.04 (R h) (r+s) (u+d)) (hr : R h u ≤ 0.27)
    (hd : 5.4 ≤ d) (hh : 1.5+e ≤ u-r) (he : 0 ≤ e) :
    3.34+0.8*e ≤ s := by
  have h1 := risk_travel hp
  have hv := R_nn h (u+d)
  have h2 := mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ d)
  have h3 : 0 ≤ (d-5.4)*(d+5.4-2*(3.34-1.5)) := mul_nonneg (by linarith) (by linarith)
  apply le_of_mul_le_mul_left _ (by linarith : 0 < d)
  linarith only [h1,hv,h2,h3,hr,mul_nonneg he (by linarith : 0 ≤ d)]

end Wits.Gaussian.Local.Low
end
end

/-! ### PracTraceUp -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

theorem no_two_rising (hc : Continuous f) (hx : f x = 0) (hy : f y = 0)
    (hr : ∀ z ∈ Icc x y, f z=0 → 0 < deriv f z) (hxy : x < y) : False := by
  have rise (z : ℝ) (hz : z ∈ Icc x y) (he : f z = 0) :
      ∀ᶠ w in 𝓝[≠] z, 0 < slope f z w := by
    have hp := hr z hz he
    have hd : DifferentiableAt ℝ f z :=
      by_contra fun hn => hp.ne' (deriv_zero_of_not_differentiableAt hn)
    exact (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).eventually (lt_mem_nhds hp)
  have hh := (rise x (left_mem_Icc.mpr hxy.le) hx).filter_mono (nhdsGT_le_nhdsNE x)
  obtain ⟨q,hq,hp⟩ := ((show ∀ᶠ q in 𝓝[>] x, q ∈ Ioo x y from Ioo_mem_nhdsGT hxy).and hh).exists
  rw [slope_def_field,hx,sub_zero] at hp
  have hq' : 0 < f q := by rwa [lt_div_iff₀ (sub_pos.mpr hq.1),zero_mul] at hp
  let S := Icc q y ∩ f ⁻¹' {0}
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  have hy' : y ∈ S := ⟨right_mem_Icc.mpr hq.2.le,hy⟩
  obtain ⟨z,⟨hz,hz'⟩,hmin⟩ := hs.exists_isLeast ⟨y,hy'⟩
  change f z = 0 at hz'
  have hqz : q < z := hz.1.lt_of_ne (by rintro rfl;exact hq'.ne' hz')
  have hz0 : z ∈ Icc x y := ⟨hq.1.le.trans hz.1,hz.2⟩
  have hleft := (rise z hz0 hz').filter_mono (nhdsLT_le_nhdsNE z)
  obtain ⟨w,hw,hw'⟩ := ((show ∀ᶠ w in 𝓝[<] z, w ∈ Ioo q z from Ioo_mem_nhdsLT hqz).and hleft).exists
  rw [slope_def_field,hz',sub_zero,lt_div_iff_of_neg (sub_neg.mpr hw.2),zero_mul] at hw'
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc' hw.1.le hc.continuousOn (show (0:ℝ) ∈ Icc (f w) (f q) from ⟨hw'.le,hq'.le⟩)
  exact (not_le_of_gt (hv.2.trans_lt hw.2)) (hmin (show v ∈ S from ⟨⟨hv.1,hv.2.trans (hw.2.le.trans hz.2)⟩,hv'⟩))

end Wits.Gaussian.Local.Low
end
end
