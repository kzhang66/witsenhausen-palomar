/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14SavingFrontShape

@[expose] public section

/-! ### V14SavingFrontMean -/
section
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
def stepWeight (p : Parameters) (A Q : ℝ) (i : ℕ) :=
  weight p A Q (-lag (i+1)) (-lag i)
def stepShift (i : ℕ) := 0.042 * lag (i+1)
def M₀ (p : Parameters) (A Q : ℝ) := (tail p (A-2.7) - tail p (A+Q)) / tail p (A+Q)
def meanShift (p : Parameters) (A Q : ℝ) :=
    (∑ i ∈ Finset.range 27, stepShift i *
      (tail p (A-lag (i+1))-tail p (A-lag i))) / (M₀ p A Q * tail p (A+Q))

theorem lag_range {i : ℕ} (hi : i ∈ Finset.range 27) :
    0 ≤ lag i ∧ lag i ≤ lag (i+1) ∧ lag (i+1) ≤ 2.7 := by
  have hi' : i ≤ (26:ℕ) := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have ht : (i:ℝ) ≤ 26 := by exact_mod_cast hi'
  unfold lag
  push_cast
  exact ⟨by positivity,by linarith,by linarith⟩

theorem M₀_pos (p : Parameters) (A : ℝ) (hq : 0 ≤ Q) : 0 < M₀ p A Q := by
  have he := span p (show A-2.7 ≤ A+Q by linarith)
  unfold M₀
  rw [← he]
  apply div_pos _ (tpos p _)
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have hh := gaussianReal_absolutelyContinuous' 0 p.Vpos h
  simp at hh
  linarith

theorem total_weight (p : Parameters) (A Q : ℝ) :
    (∑ i ∈ Finset.range 27, stepWeight p A Q i) + weight p A Q 0 Q = M₀ p A Q := by
  unfold stepWeight weight M₀
  simp only [← sub_eq_add_neg]
  rw [← Finset.sum_div,Finset.sum_range_sub (fun j => tail p (A-lag j))]
  rw [show lag 27 = 2.7 by norm_num [lag],show lag 0=0 by norm_num [lag],sub_zero,add_zero]
  ring

theorem weighted_shift (p : Parameters) (A : ℝ) (hq : 0 ≤ Q) :
    (∑ i ∈ Finset.range 27, stepWeight p A Q i * stepShift i) =
      M₀ p A Q * meanShift p A Q := by
  have hw := M₀_pos p A hq
  have he (x : ℝ) : M₀ p A Q * (x/(M₀ p A Q * tail p (A+Q))) = x / tail p (A+Q) := by
    rw [← mul_div_assoc,mul_div_mul_left _ _ hw.ne']
  rw [meanShift,he]
  simp only [stepWeight,weight,← sub_eq_add_neg]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem step_nonneg (p : Parameters) (A Q : ℝ) {i : ℕ} (hi : i ∈ Finset.range 27) :
    0 ≤ stepWeight p A Q i ∧ 0 ≤ stepShift i := by
  obtain ⟨hl,hm,_⟩ := lag_range hi
  exact ⟨weight_nn p A Q (neg_le_neg hm),
    mul_nonneg (by norm_num : (0:ℝ) ≤ 0.042) (hl.trans hm)⟩

theorem shift_nn (p : Parameters) (A : ℝ) (hq : 0 ≤ Q) : 0 ≤ meanShift p A Q := by
  apply nonneg_of_mul_nonneg_right _ (M₀_pos p A hq)
  rw [← weighted_shift p A hq]
  exact Finset.sum_nonneg (fun i hi => mul_nonneg (step_nonneg p A Q hi).1 (step_nonneg p A Q hi).2)

theorem shifted_jensen (p : Parameters) (A : ℝ) (hq : 0 ≤ Q) (hy : 1 ≤ y) :
    M₀ p A Q * bell (y+meanShift p A Q) ≤
    (∑ i ∈ Finset.range 27, stepWeight p A Q i * bell (y+stepShift i)) +
    weight p A Q 0 Q * bell y := by
  let b := meanShift p A Q
  let m := stepWeight p A Q
  let P := weight p A Q 0 Q
  let D := deriv bell (y+b)
  have hb := shift_nn p A hq
  have hx : 1 ≤ y+b := by unfold b; linarith
  have h1 : (∑ i ∈ Finset.range 27, (m i*(bell (y+b)-D*b)+m i*stepShift i*D))
      ≤ ∑ i ∈ Finset.range 27, m i*bell (y+stepShift i) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hm,hg⟩ := step_nonneg p A Q hi
    have hh := bell_tangent hx (show 1 ≤ y+stepShift i by linarith)
    unfold m D
    linarith only [mul_le_mul_of_nonneg_left hh hm]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul] at h1
  have hw : (∑ i ∈ Finset.range 27, m i) = M₀ p A Q - P :=
    eq_sub_of_add_eq (total_weight p A Q)
  have he : (∑ i ∈ Finset.range 27, m i*stepShift i) = M₀ p A Q*b := weighted_shift p A hq
  rw [hw,he] at h1
  have h2 := mul_le_mul_of_nonneg_left (bell_tangent hx hy) (weight_nn p A Q hq)
  unfold P D m b at h1
  unfold b at h2
  linarith only [h1,h2]

end Wits.Gaussian.V14.Geo.Opening
end
end

/-! ### V14SavingFrontPosterior -/
section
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
theorem remote_deficit (hy : 1.5 ≤ y) (hu : u-a ≤ -5.843 ∨ -0.175 ≤ u-a) :
    (a-0.175-u)*φ u (a+y) ≤ 5.59*bell (y+5.59) := by
  rcases hu with hu|hu
  · have h1 : 5.59 ≤ a-u := by linarith
    have ht := deficit_mono hy (show (5.59:ℝ) ∈ Ici (5.59:ℝ) from le_refl (5.59:ℝ)) h1 h1
    have he : φ u (a+y) = bell (y+(a-u)) := by
      rw [φ,bell,normalize,normalize]
      unfold W
      ring_nf
    rw [he]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (phi_pos 0 _).le) ht
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (phi_pos _ _).le)
    (mul_nonneg (by norm_num) (phi_pos 0 _).le)

theorem near_amount (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ∈ Icc (4:ℝ) 11.4)
    (hq : q ∈ Icc (1.5:ℝ) 4.2) (hw : Saving.Front.Window T a q) (hy : 1.5 ≤ y) :
    0.005*bell y ≤ ∫ x, piece T (a+q) (a+y) x ∂p.source := by
  have he := (source_value hp).le.trans (slab_mass hp ha hq.1)
  apply le_trans (mul_le_mul_of_nonneg_right he (show 0 ≤ bell y from (phi_pos 0 y).le))
  apply le_trans _ (setIntegral_le_integral (s := Ioc a (a+q))
    (piece_int ht.1.sig p _ _) (.of_forall fun x => piece_nn T _ _ _))
  have hh (x) (hx : x ∈ Ioc a (a+q)) (hr : x<a+q) :
      -(0:ℝ) ≤ T x-a ∧ T x-a ≤ y := by
    obtain ⟨h1,h2⟩ := hw.active x ⟨hx.1.le,hr⟩
    exact ⟨by linarith,by linarith [hx.2,hq.2]⟩
  simpa only [add_zero] using piece_lower ht.1.sig p measurableSet_Ioc (fun _ h => h.2) hh

theorem loss_cap (ht : T ∈ p.canonical) (hw : Saving.Front.Window T a q)
    (hy : 1.5 ≤ y) :
    (a-0.175)*(∫ x, piece T (a+q) (a+y) x ∂p.source) -
      (∫ x, T x*piece T (a+q) (a+y) x ∂p.source) ≤ 5.59*bell (y+5.59) := by
  have hi := (piece_int ht.1.sig p (a+q) (a+y)).const_mul (a-0.175)
  have hj := weighted_signal ht (a+q) (a+y)
  have hu : (∫ _x, 5.59*bell (y+5.59) ∂p.source) = 5.59*bell (y+5.59) := by
    rw [integral_const,probReal_univ,one_smul]
  rw [← integral_const_mul,← integral_sub hi hj,← hu]
  apply integral_mono_ae (hi.sub hj) (integrable_const _)
  filter_upwards [cutoff_ae p (a+q)] with x hx
  rw [Pi.sub_apply,← sub_mul]
  have h0 := mul_nonneg (by norm_num : (0:ℝ) ≤ 5.59) (show 0 ≤ bell (y+5.59) from (phi_pos 0 _).le)
  rcases le_or_gt x a with h1|h1
  · by_cases haz : x ∈ Iic (a+q)
    · rw [piece,indicator_of_mem haz]
      exact remote_deficit hy (hw.split x h1)
    simpa [piece,haz] using h0
  rcases lt_or_gt_of_ne hx with h2|h2
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith [(hw.active x ⟨h1.le,h2⟩).1])
      (piece_nn T _ _ _)) h0
  simpa [piece,show x ∉ Iic (a+q) from not_le.mpr h2] using h0

theorem posterior_lower (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ∈ Icc (4:ℝ) 11.4)
    (hq : q ∈ Icc (1.5:ℝ) 4.2) (hw : Saving.Front.Window T a q)
    (hy : 1.5 ≤ y) : -0.176 ≤ Packet.H p.source (Iic (a+q)) T (a+y)-a := by
  have h1 := near_amount ht hp ha hq hw hy
  have h2 := loss_cap ht hw hy
  have h3 := negligible hy
  rw [le_sub_iff_add_le]
  apply le_of_mul_le_mul_left _ ((density_data ht (a+q)).2 (a+y))
  rw [retained_first ht,prefix_integral ht.1.sig,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (tpos p _).le
  linarith only [h1,h2,h3]

end Wits.Gaussian.V14.Geo.Opening
end
end

/-! ### V14SavingFrontPrefix -/
section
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
theorem remote_prefix (ht : Measurable T) (p : Parameters) (a q : ℝ)
    (hs : ∀ x ≤ a+(-4), T x-a ≤ -5.59) (hy : y ≤ z) (hc : 1.5 ≤ y) :
    accum p T (a+q) (a+z) (a+(-4)) ≤ 150*bell (y+5.59) := by
  have hφ : 0 ≤ bell (y+5.59) := (phi_pos 0 _).le
  have hu : p.source.real (Iic (a+(-4))) ≤ 150 := by
    apply le_trans (measureReal_mono (subset_univ _))
    rw [probReal_univ]
    norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu hφ)
  rw [show y+5.59 = y-(-5.59) by ring]
  exact piece_upper ht p measurableSet_Iic (fun x hx _ => hs x hx) hy (by linarith)

def slab (p : Parameters) (A Q y : ℝ) (i : ℕ) :=
  weight p A Q (knot Q i) (knot Q (i+1))*bell (y-0.042 * (knot Q (i+1)))

def envelope (p : Parameters) (A Q y : ℝ) :=
  (150*bell (y+5.59) + (tail p (A-4)-tail p A)*bell y +
    ∑ i ∈ Finset.range 42, (tail p (A+knot Q i)-tail p (A+knot Q (i+1)))*
      bell (y-0.042 * (knot Q (i+1))))/tail p (A+Q)

theorem slab_control (ht : Measurable T) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 4.2) (hw : Saving.Front.Window T a q) (hy : y ≤ z) (hc : 1.5 ≤ y) :
    (accum p T (a+q) (a+z) (a+Q)-accum p T (a+q) (a+z) a)/tail p (a+q) ≤
      ∑ i ∈ Finset.range 42, slab p A Q y i := by
  let F := fun i => accum p T (a+q) (a+z) (a+knot Q i)/tail p (a+q)
  have h' : F 42-F 0 ≤ ∑ i ∈ Finset.range 42, slab p A Q y i := by
    rw [← Finset.sum_range_sub F 42]
    apply Finset.sum_le_sum
    intro i _
    have hd := (knot_le hQ i).1
    have he := (knot_le hQ (i+1)).1
    have hh : knot Q (i+1) ∈ Icc (0:ℝ) 4.2 := ⟨he.1,he.2.trans hQ.2⟩
    unfold F slab
    rw [← sub_div]
    apply step_upper ht hp ha hq (knot_le hQ i).2 he.2 _ hy
      (by linarith only [hc,hh.2])
    intro x hx hr
    have hv := hw.active x ⟨by linarith [hx.1,hd.1],hr⟩
    linarith only [hv.2,hx.2]
  have h0 : knot Q 0 = 0 := by simp [knot,hQ.1]
  have h1 : knot Q 42 = Q := by unfold knot;exact min_eq_right (by norm_num; linarith [hQ.2])
  unfold F at h'
  rwa [h1,h0,add_zero,← sub_div] at h'

theorem envelope_sum (p : Parameters) (A Q y : ℝ) :
    envelope p A Q y = 150*bell (y+5.59)/tail p (A+Q) + weight p A Q (-4) 0*bell y +
      ∑ i ∈ Finset.range 42, slab p A Q y i := by
  unfold envelope slab weight
  rw [add_div,add_div,Finset.sum_div,add_zero,show A+(-4)=A-4 by ring]
  congr 1
  · ring
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem prefix_bound (ht : Measurable T) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ∈ Icc (0:ℝ) 4.2) (hw : Saving.Front.Window T a q) (hy : y ≤ z) (hc : 1.5 ≤ y) :
    Packet.P p.source (Iic (a+q)) T (a+z) ≤ envelope p A Q y := by
  have h0 := remote_prefix ht p a q hw.remote hy hc
  have h1 := step_upper ht hp ha hq (by norm_num : (-4:ℝ) ≤ 0) hQ.1
    (c:=0) (fun x hx _ => hw.prior x (by linarith [hx.2])) hy (by linarith)
  rw [add_zero,sub_zero] at h1
  have h2 := slab_control ht hp ha hq hQ hw hy hc
  have hφ : 0 ≤ bell (y+5.59) := (phi_pos 0 _).le
  have h3 : tail p (A+Q) ≤ tail p (a+q) :=
    measureReal_mono (Ioi_subset_Ioi (by linarith))
  have h4 := (div_le_div_of_nonneg_right h0 (tpos p (a+q)).le).trans
    (div_le_div_of_nonneg_left (by positivity) (tpos p _) h3)
  rw [prefix_integral ht,envelope_sum,← piece_whole T p (by linarith : a+q ≤ a+Q)]
  unfold accum at h1 h2 h4
  rw [sub_div] at h1 h2
  linarith only [h1,h2,h4]

end Wits.Gaussian.V14.Geo.Opening
end
end

/-! ### V14SavingFrontSwitch -/
section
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

theorem cap (ht : T ∈ p.canonical)
    (he : Exterior (R (p.fit T)) T a b r)
    (hr : PacketEstimate.Regular (R (p.fit T)) a l r) (hl : l ≤ a) :
    ∀ x < r, T x ≤ a+0.175 := by
  have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
  have hh := (hr r ⟨hl.trans (by linarith only [he.distance.1]),le_rfl⟩).2.1
  rw [he.left] at hh
  intro x hx
  have hb : BddAbove (T '' Iio r) :=
    ⟨T r,by rintro _ ⟨y,hy,rfl⟩;exact hm (le_of_lt hy)⟩
  have hv : T x ≤ leftSignal T r := le_csSup hb (mem_image_of_mem T hx)
  linarith only [(abs_lt.mp hh).2,hv]

theorem no_margin (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hh : ∀ x < r, T x ≤ a+0.175) (v : ℝ) : margin p T r v ≤ 0 := by
  have h := lemma_S3_6 p ht.1 ht.2.1 hh
  dsimp only at h
  rw [hk] at h
  exact sub_nonpos.mpr (h.1 v)

variable {M N D V β : ℝ}

theorem pressure (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hc : ∀ x < r, T x ≤ a+0.175) (hu' : 4.60 < u-a)
    (hm : 0 < M) (hn : 0 < N)
    (hb : ∀ y ∈ Ici (a+1), M*φ (a-β) y ≤ Packet.P p.source (Iic r) T y)
    (hβ : 0 ≤ β) (hd : d ≤ u-a) (hu : u-a ≤ D) (hv : R (p.fit T) u ≤ V) :
    M*((max (d-0.175) 0)^2*(overlap (D+β) N-N*TableBound.Q (d-1))-N*V) ≤
      Packet.L p.source (Iic r) T (p.fit T) := by
  obtain ⟨hp,hh⟩ := density_data ht r
  have hm' := mul_pos hm hn
  have h1 := retained_overlap hp hh hm hn hb hd hu (by linarith)
  have h := lemma_S3_6 p ht.1 ht.2.1 hc
  dsimp only at h
  rw [hk] at h
  have h2 := h.2 u (a+1) (M*N) (by linarith only [hu']) hm'.le
  have h4 := pressure_product (setIntegral_nonneg measurableSet_Ici
    (fun y _ => (sum_harm (hh y) (mul_pos hm' (phi_pos u y)).le).1)) h1
    (mul_le_mul_of_nonneg_left hv hm'.le)
    (show 0 ≤ u-(a+0.175) by linarith only [hu'])
    (show d-0.175 ≤ u-(a+0.175) by linarith)
  exact (le_of_eq (by ring)).trans (h4.trans h2)


end Wits.Gaussian.V14.Geo.Opening
end
end
