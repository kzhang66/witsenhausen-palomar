/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWGeoObsBlock73
public import WitsBenchmark.V14GeoMargin63
public import WitsBenchmark.WarmReplayAffine_T
public import WitsBenchmark.V14GeoPressOrder
public import WitsBenchmark.V14GeoPressCheck_M
public import WitsBenchmark.V14GeoArrow_M
public import WitsBenchmark.V14GeoLeafSound
public import WitsBenchmark.V14GeoSliceSum
public import WitsBenchmark.V14GeoEntryBook
public import WitsBenchmark.V14GeoAdoptCommon
public import WitsBenchmark.V14GeoAutoLocks2980
public import WitsBenchmark.V14GeoBareLocks3220_M

@[expose] public section

-- V14GeoCutDone 46a3e0762b0515156f0c04d37d5050e2d62f3313f818c7b6039e5be9be62536e
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
variable {T : ℝ → ℝ}

theorem tails_verified : TailOK := qThrough625
theorem sheet_verified : SheetVerified := sheetThrough16

theorem final_column (hp : p.σ=5) {i : ℤ} (hi : columnsA i) :
    0.0220 ≤ tableDelta p i 167 cutValues 0 ∧
    0.0150 ≤ tableDelta p i 167 (farValues 167) 0 := by
  have hl : 40 ≤ i := by exact_mod_cast hi.1
  have hu : i ≤ 113 := by exact_mod_cast hi.2
  have hm : i.toNat-40 < 74 := by omega
  have hh := two_rows hp tails_verified sheet_verified (by omega : 40 ≤ i.toNat)
    (by omega) (marginProof74 _ hm) (obsProof74 _ hm)
  rwa [← Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ i)] at hh

theorem artificial_cut (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hw : Windows T a (r-a)) (hs : Split T a)
    (hf : FutureAt (p.fit T) T a r) {i : ℤ} (hi : aCell a i) (he : r=a+4.2) :
    0.0220 ≤ margin p T r (testSignal a i 167) := by
  exact (final_column hp (i:=i) hi.1).1.trans (table_upper ht hk hp hw hs hi
    (by norm_num) (by constructor <;> linarith) (fun n _ => cut_rows hf he n) (cap_nonneg ht r))

theorem cut_impossible (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hb : Next (R (p.fit T)) b a) (ha : a ∈ Ioo (4:ℝ) 11.222)
    (hn : NearPair (R (p.fit T)) b a) (hx : OutCut (R (p.fit T)) T a r) : r < a+4.2 := by
  have hK : p.k^2=0.04 := by rw [hk];norm_num
  have hw := windows ht hK hb.1 hn.1 hb.2.1 hn.2.1 hn.2.2.1.le hn.2.2.2.le hx
  have hs := split ht hK hb.1 hb.2.1 hn
  have hf := known_future ht hK hb.2.1 hn.2.1 hx
  obtain ⟨i,hi⟩ := a_cover ha
  apply lt_of_le_of_ne hx.1.2
  intro he
  have hh := artificial_cut ht hk hp hw hs hf hi he
  exact (by norm_num : ¬(0.0220:ℝ) ≤ 0) (hh.trans (margin_nonpos (comparison_at ht hK hx) _))

end Wits.Gaussian.V14.Geo

end
end

-- V14GeoPressGridWidth ecff0c42b23de7695b4688cfaf572cbc81ebaeac7e6e68356d8fc3fb2c81f88c
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
variable {p : Parameters} {i j k n X Y I : ℕ}

theorem press_width (hp : p.σ=5) (hi : i ∈ Icc (40:ℕ) 113) (hj : j ∈ Icc (60:ℕ) 167) :
    (pressWidth i j:ℝ) ≤ (prec:ℝ)*
      (tail p (i/10-2.5)-tail p (i/10+j/40)) ∧
    (prec:ℝ)*tail p (i/10+j/40) ≤ qUpper40 (4*i+j) := by
  have hw := (press_one hi hj).1
  obtain ⟨hi₁,hi₂⟩ := hi
  obtain ⟨_,hj₂⟩ := hj
  have hl := (source_box hp tails_verified (show 4*i-100 ≤ 624 by omega)).1
  have hu := (source_box hp tails_verified (show 4*i+j ≤ 624 by omega)).2
  rw [show ((4*i-100:ℕ):ℝ)/40 = i/10-2.5 by
    rw [Nat.cast_sub (by omega : 100 ≤ 4*i)];push_cast;ring] at hl
  rw [show ((4*i+j:ℕ):ℝ)/40 = i/10+j/40 by push_cast;ring] at hu
  unfold pressWidth at *
  refine ⟨?_,hu⟩
  rw [Nat.cast_sub (by omega : qUpper40 (4*i+j) ≤ qLower40 (4*i-100)),mul_sub]
  exact sub_le_sub hl hu

theorem phase_mono (hx : X ∈ Icc (40:ℕ) 113) (hy : Y ∈ Icc (60:ℕ) 167)
    (hI : I ∈ Icc X 113) (hj : j ∈ Icc (60:ℕ) Y) :
    phaseShift X Y ≤ phaseShift I j := by
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨_,hy₂⟩ := hy
  obtain ⟨hI₁,hI₂⟩ := hI
  obtain ⟨hj₁,hj₂⟩ := hj
  apply le_trans (b:=phaseShift I Y)
  · induction I,hI₁ using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      exact (ih (by omega)).trans ((press_one (i:=k) (j:=Y) ⟨by omega,by omega⟩
        ⟨by omega,hy₂⟩).2.1 (by omega))
  induction Y,hj₂ using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact ((press_one (i:=I) (j:=k) ⟨by omega,hI₂⟩
      ⟨by omega,by omega⟩).2.2 (by omega)).trans (ih (by omega) (by omega))

end Wits.Gaussian.V14.Geo

end

-- V14GeoPressEstimate e222e7ed443ade15d87f8452fe7075011eb9ef37410e483759ddf469b682bd09
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
variable {p : Parameters} {i j k n X Y I : ℕ}

theorem press_endpoint (hi : i ∈ Icc (40:ℕ) 113) (hn : n ≤ 25) :
    ((4*i-4*n:ℕ):ℝ)/40 = (i:ℝ)/10 - lag n := by
  obtain ⟨hl,_⟩ := hi
  rw [Nat.cast_sub (by omega : 4*n ≤ 4*i)]
  unfold lag
  push_cast
  ring

theorem press_term (hp : p.σ=5) (hi : i ∈ Icc (40:ℕ) 113) (hn : n ∈ Finset.range 25) :
    (100000:ℝ)*(prec:ℝ)*(stepShift n *
      (tail p (i/10-lag (n+1))-tail p (i/10-lag n))) ≤ pressTerm i n := by
  have hl := hi.1
  have hu := hi.2
  have ht := Finset.mem_range.mp hn
  have hw := width_real hp tails_verified
    (show 4*i-4*(n+1) ≤ 4*i-4*n by omega) (by omega)
  rw [press_endpoint hi (show n+1 ≤ 25 by omega),press_endpoint hi ht.le] at hw
  have hs : (100000:ℝ)*stepShift n ≤ upperInv (4*(n+1)) := by
    have h := (inv_safe (show 4*(n+1) ≤ 168 by omega)).1
    rw [show ((4*(n+1):ℕ):ℝ)/40 = lag (n+1) by unfold lag;push_cast;ring] at h
    unfold point unit at h
    unfold stepShift
    norm_num at h
    linarith only [h]
  rw [pressTerm,Nat.cast_mul]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul hs hw.2 hw.1 (by positivity))

theorem press_sum (hp : p.σ=5) (hi : i ∈ Icc (40:ℕ) 113) :
    (100000:ℝ)*(prec:ℝ)*(∑ n ∈ Finset.range 25, stepShift n *
      (tail p (i/10-lag (n+1))-tail p (i/10-lag n))) ≤ pressPacked i := by
  rw [press_match hi,Nat.cast_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun n hn => press_term hp hi hn

end Wits.Gaussian.V14.Geo

end

-- V14GeoPressGrid fdc2bd4fb2abcc27750a2a16dd657a21e7e85b1c57dd51c112c5cc094d4cbb46
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
variable {p : Parameters} {i j k n X Y I : ℕ}

theorem mass_here (hp : p.σ=5) (hi : i ∈ Icc (40:ℕ) 113) (hj : j ∈ Icc (60:ℕ) 167) :
    (minMass i j:ℝ)/1000000000 ≤ M₀ p (i/10) (j/40) := by
  obtain ⟨hl,hu⟩ := press_width hp hi hj
  have hd := tpos p ((i:ℝ)/10+j/40)
  have hb := down_bound (pressWidth i j*1000000000) (qUpper40 (4*i+j))
  rw [Nat.cast_mul,Nat.cast_ofNat] at hb
  change (minMass i j:ℝ)*qUpper40 (4*i+j) ≤ _ at hb
  unfold M₀
  rw [div_le_div_iff₀ (by norm_num) hd]
  apply le_of_mul_le_mul_left _ precision_pos
  linarith only [hb,hl,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) (minMass i j))]

theorem mass_floor (hp : p.σ=5) (hx : X ∈ Icc (40:ℕ) 113) (hy : Y ∈ Icc (60:ℕ) 167)
    (hi : i ∈ Icc (40:ℕ) X) (hj : j ∈ Icc (60:ℕ) Y) :
    (minMass i j:ℝ)/1000000000 ≤ M₀ p (X/10) (Y/40) := by
  have h₁ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hi.2) (by norm_num : (0:ℝ) ≤ 10)
  have h₂ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hj.2) (by norm_num : (0:ℝ) ≤ 40)
  refine le_trans (mass_here hp ⟨hi.1,hi.2.trans hx.2⟩ ⟨hj.1,hj.2.trans hy.2⟩) ?_
  have hh := increasing_weight hp h₁ h₂ (show (-2.5:ℝ) ≤ j/40 by
    exact le_trans (by norm_num) (by positivity : (0:ℝ) ≤ j/40)) h₂
  unfold weight at hh
  simp only [← sub_eq_add_neg] at hh
  refine le_trans hh ?_
  unfold M₀
  exact div_le_div_of_nonneg_right (sub_le_sub le_rfl (measureReal_mono
    (Ioi_subset_Ioi (add_le_add le_rfl h₂)))) (tpos _ _).le

theorem phase_here (hp : p.σ=5) (hi : i ∈ Icc (40:ℕ) 113) (hj : j ∈ Icc (60:ℕ) 167) :
    meanShift p (i/10) (j/40) ≤ (phaseShift i j:ℝ)/1000000 := by
  have hm := (press_width hp hi hj).1
  have hd := tpos p ((i:ℝ)/10+j/40)
  have hD := mul_pos (M₀_pos p ((i:ℝ)/10) (by positivity : (0:ℝ) ≤ j/40)) hd
  have he : M₀ p (i/10) (j/40) * tail p (i/10+j/40) =
      tail p (i/10-2.5)-tail p (i/10+j/40) := div_mul_cancel₀ _ hd.ne'
  have hu := up_bound (10*pressPacked i) (press_one hi hj).1
  rw [Nat.cast_mul,Nat.cast_ofNat] at hu
  change (10:ℝ)*pressPacked i ≤ (phaseShift i j:ℝ)*pressWidth i j at hu
  unfold meanShift
  rw [div_le_div_iff₀ hD (by norm_num),he]
  apply le_of_mul_le_mul_left _ precision_pos
  linarith only [hu,press_sum hp hi,
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) (phaseShift i j))]

theorem phase_shift (hp : p.σ=5) (hx : X ∈ Icc (40:ℕ) 113) (hy : Y ∈ Icc (60:ℕ) 167)
    (hI : I ∈ Icc X 113) (hj : j ∈ Icc (60:ℕ) Y) :
    meanShift p (X/10) (Y/40) ≤ (phaseShift I j:ℝ)/1000000 :=
  (phase_here hp hx hy).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (phase_mono hx hy hI hj)) (by norm_num))

end Wits.Gaussian.V14.Geo

end

-- V14GeoPressCost 50ccdc58b0d14cb1f82d6499d67dc616f38fa3757882cffcf15a195b49101650
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
variable {p : Parameters} {i j k n X Y I : ℕ}

def radius (I j D : ℕ) := (25000*(D+2)+phaseShift I j)/10000+1

def award (i j _I J d _D K T O : ℕ) := minMass i j *
  ((2500*d - upperInv (J+1))^2 * (O*1000000000-T*tailBound d) - T*(K+1)*10^23)/10^26

end Wits.Gaussian.V14.Geo

end

-- V14GeoPressArithmetic 245f6612c6ac670e63b08bf43133d7cc9ce6e8065c203e78c8e43fee02c9fbed
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
variable {p : Parameters} {i j k n X Y I : ℕ}

theorem press_round {M g E c : ℝ} {m G u v F : ℕ}
    (hm : (m:ℝ)/1000000000 ≤ M) (hg : (G:ℝ) ≤ 100000*g)
    (he : (u:ℝ)-v ≤ 10^24*E) (hc : 10^34*c ≤ F) :
    ((m*(G^2*(u-v)-F)/10^26:ℕ):ℝ) ≤ (tableBase:ℝ)*max 0 (M*(g^2*E-c)) := by
  have hnn : 0 ≤ (tableBase:ℝ)*max 0 (M*(g^2*E-c)) :=
    mul_nonneg tableBase_pos.le (le_max_left ..)
  rcases le_or_gt (G^2*(u-v)) F with h|h
  · rw [Nat.sub_eq_zero_of_le h,mul_zero,Nat.zero_div,Nat.cast_zero]
    exact hnn
  have hv : v ≤ u := le_of_not_ge (by
    intro h'
    rw [Nat.sub_eq_zero_of_le h',mul_zero] at h
    omega)
  apply le_trans (down_ratio _ _ (by norm_num : 0 < 10^26))
  rw [Nat.cast_mul,Nat.cast_sub h.le,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hv]
  have hg' := pow_le_pow_left₀ (Nat.cast_nonneg _) hg 2
  have hE : (G:ℝ)^2*((u:ℝ)-v)-F ≤ 10^34*(g^2*E-c) := by
    have hh := mul_le_mul hg' he (sub_nonneg.mpr (Nat.cast_le.mpr hv)) (sq_nonneg _)
    linarith only [hh,hc]
  have hnn' : 0 ≤ (G:ℝ)^2*((u:ℝ)-v)-F := by
    have h' := Nat.cast_le (α:=ℝ) |>.mpr h.le
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hv] at h'
    exact sub_nonneg.mpr h'
  have hb : (tableBase:ℝ) = 10^17 := by norm_num [tableBase,prec]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) tableBase_pos.le)
  have hh := mul_le_mul hm hE hnn' ((by positivity : (0:ℝ) ≤ m/1000000000).trans hm)
  rw [hb,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [hh]

end Wits.Gaussian.V14.Geo

end

-- V14GeoPressAnalytic c5a63050137e262b0db05d1d38e0b1c7002f7a9d5555f3bb9e0a76884d52d4c3
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
variable {p : Parameters} {i j k n X Y I : ℕ}

variable {J d D K T O : ℕ} {a k' : ℝ}

theorem press_radius (hp : p.σ=5) (hx : X ∈ Icc (40:ℕ) 113) (hy : Y ∈ Icc (60:ℕ) 167)
    (hu : I ∈ Icc X 113) (hj : j ∈ Icc (60:ℕ) Y) (hd : (Y:ℝ)+a ≤ D) :
    (Y+a+2)/40+meanShift p (X/10) (Y/40) ≤ (radius I j D:ℝ)/100 := by
  have hs := phase_shift hp hx hy hu hj
  have h := up_bound (25000*(D+2)+phaseShift I j) (by decide : 0 < (10000:ℕ))
  change ((25000*(D+2)+phaseShift I j:ℕ):ℝ) ≤ (radius I j D:ℝ)*10000 at h
  push_cast at h
  linarith only [hs,h,hd]

theorem press_gap (hJ : J ∈ Icc Y 167) (hd : (d:ℝ) ≤ Y+a) :
    ((2500*d-upperInv (J+1):ℕ):ℝ) ≤ 100000*max ((Y+a)/40-gamma ((Y+1)/40)) 0 := by
  have hl : (Y:ℝ) ≤ J := by exact_mod_cast hJ.1
  have hu : (J:ℝ) ≤ 167 := by exact_mod_cast hJ.2
  have hg := gamma_order.monotoneOn
    (show ((Y:ℝ)+1)/40 ∈ Icc 0 4.2 from ⟨by positivity,by linarith⟩)
    (show ((J:ℝ)+1)/40 ∈ Icc 0 4.2 from ⟨by positivity,by linarith⟩) (by linarith)
  have hi := (inv_safe (show J+1 ≤ 168 from Nat.succ_le_succ hJ.2)).1
  rw [Nat.cast_add,Nat.cast_one] at hi
  unfold point unit at hi
  norm_num at hi
  rcases le_total (upperInv (J+1)) (2500*d) with h|h
  · rw [Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num))
    linarith only [hg,hi,hd]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
  exact mul_nonneg (by norm_num) (le_max_right ..)

theorem press_overlap (hp : p.σ=5) (hx : X ∈ Icc (40:ℕ) 113) (hy : Y ∈ Icc (60:ℕ) 167)
    (hu : I ∈ Icc X 113) (hj : j ∈ Icc (60:ℕ) Y)
    (hh : 126 ≤ d) (hd : (Y:ℝ)+a ∈ Icc (d:ℝ) D)
    (ht : 0 < T) (ho : (O:ℝ) ≤ prec*overlap ((radius I j D:ℝ)/100) (T/1000000000)) :
    (O:ℝ)*1000000000 - T*tailBound d ≤ 10^24*
      (overlap ((Y+a+2)/40+meanShift p (X/10) (Y/40)) (T/1000000000)
        - (T/1000000000)*TableBound.Q ((Y+a)/40-1)) := by
  have hh' : 0 ≤ (Y:ℝ)+a := le_trans (Nat.cast_nonneg _) hd.1
  have hn := shift_nn p ((X:ℝ)/10) (by positivity : (0:ℝ) ≤ Y/40)
  have h := overlap_decreases (by positivity : (0:ℝ)<T/1000000000)
    (add_nonneg (by linarith only [hh']) hn) (press_radius hp hx hy hu hj hd.2)
  have he := exit_tail hh (div_le_div_of_nonneg_right hd.1 (by norm_num : (0:ℝ) ≤ 40))
  have hr : (prec:ℝ) = 10^15 := by norm_num [prec]
  rw [hr] at ho he
  linarith only [ho,h,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) T)]

end Wits.Gaussian.V14.Geo

end

-- V14GeoPressAward 5f4bb6399d4a5cea2128332be6e7902c254b1c4f227ee6ef67e7a1b2ef4fdc61
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
variable {p : Parameters} {i j k n X Y I : ℕ}

theorem award_valid {J d D K T O : ℕ} {a k : ℝ}
    (hp : p.σ=5) (hx : X ∈ Icc (40:ℕ) 113) (hy : Y ∈ Icc (60:ℕ) 167)
    (hl : i ∈ Icc (40:ℕ) X) (hu : I ∈ Icc X 113) (hj : j ∈ Icc (60:ℕ) Y)
    (hJ : J ∈ Icc Y 167) (hh : 126 ≤ d) (hd : (Y:ℝ)+a ∈ Icc (d:ℝ) D)
    (hk : k ∈ Icc (0:ℝ) K) (ht : 0 < T)
    (ho : (O:ℝ) ≤ prec*overlap ((radius I j D:ℝ)/100) (T/1000000000)) :
    (award i j I J d D K T O:ℝ) ≤ tableBase*press p X Y a k (T/1000000000) := by
  unfold award press
  refine press_round (mass_floor hp hx hy hl hj) (press_gap hJ hd.1) ?_ ?_
  · push_cast
    exact press_overlap hp hx hy hu hj hh hd ht ho
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hk.2 (Nat.cast_nonneg (α:=ℝ) T)]

end Wits.Gaussian.V14.Geo

end

-- V14GeoTile 1c29a754d87fd38d96f850458f92b925eaee141cc4ee4f3d4a29829f9adb551f
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

structure Tile where
  loI : ℕ
  loJ : ℕ
  loD : ℕ
  loV : ℕ
  hiI : ℕ
  hiJ : ℕ
  hiD : ℕ
  hiV : ℕ
  deriving DecidableEq

structure Visit (T : Tile) (X Y S V : ℕ) : Prop where
  x : X ∈ Icc T.loI T.hiI
  y : Y ∈ Icc T.loJ T.hiJ
  s : S ∈ Icc T.loD T.hiD
  v : V ∈ Icc T.loV T.hiV

structure Subject (X Y S V : ℕ) : Prop where
  x : X ∈ Icc (40:ℕ) 113
  y : Y ∈ Icc (60:ℕ) 167
  max : S ≤ Y+186
  ret : retained Y ((S:ℝ)-Y) V
  exc : excluded Y ((S:ℝ)-Y) V

def Outcome (p : Parameters) (X Y S V : ℕ) :=
  ∃ N : ℝ, 0 < N ∧ 0.0035 ≤ tableDelta p X Y (certLine ((S:ℝ)-Y) V)
    (press p X Y ((S:ℝ)-Y) V N)

def Settled (p : Parameters) (T : Tile) :=
  ∀ X Y S V, Subject X Y S V → Visit T X Y S V → Outcome p X Y S V

structure Ledger where
  key : ℕ → ℕ
  row : ℕ → Record
  bill : ℕ → Bill

structure Audited (M : Ledger) : Prop where
  keys : Locks M.key
  rows : ∀ i, rowTest M.key (M.row i) = true
  bills : ∃ R : ℕ → ℕ, Matches R ∧ ∀ i, billTest R (M.bill i) = true
  entries : ∀ i < 1086, entryTest i = true

def creditCode (P : ℕ → ℕ) (u : ℕ) := P (u-1)

def credit (T : Tile) (P : ℕ → ℕ) (u : ℕ) : ℕ :=
  if u = 0 then 0 else
    let θ := creditCode P u
    award T.loI T.loJ T.hiI T.hiJ T.loD T.hiD T.hiV (rateN (spanK θ)) (spanZ θ)

def regional (T : Tile) := decide (
  40 ≤ T.loI ∧ T.hiI ≤ 113 ∧ 60 ≤ T.loJ ∧ T.hiJ ≤ 167 ∧ 126 ≤ T.loD)

def bankTest (T : Tile) (i : ℕ) := decide (
  i < 1086 ∧ 40 ≤ entryA i ∧ entryHighA i ≤ 113 ∧ 60 ≤ entryQ i ∧ entryHighQ i ≤ 167 ∧
  entryA i ≤ T.loI ∧ T.hiI ≤ entryHighA i ∧ entryQ i ≤ T.loJ ∧ T.hiJ ≤ entryHighQ i)

def rowFits (T : Tile) (r : Record) := decide (
  r.H+T.hiJ ≤ T.loD+120 ∧ min 306 (T.hiD+120-T.loJ) ≤ r.A ∧
  r.k ≤ T.loV ∧ T.hiV ≤ r.K)

def payable (T : Tile) (M : Ledger) (w : ℕ) :=
  let r := M.row (w%8192)
  let t := M.bill ((w>>>13)%2048)
  let i := (w>>>24)%2048
  let u := w>>>35
  regional T && bankTest T i && rowFits T r &&
  decide (t.lo = 4*T.loI+T.loJ ∧ t.hi = r40 T.hiI T.hiJ ∧
    (u=0 ∨ spanD (creditCode M.key u) = radius T.hiI T.loJ T.hiD) ∧
    360000000000000 + entryCost i ≤ dotNodes r.nodes t.price + credit T M.key u)

end Wits.Gaussian.V14.Geo

end
end

-- V14GeoTileSplit ae02a458b22afde4fd5353d567fa83a955b4c160317e8eb48183f36158dfdd39
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
variable {X Y S V w h : ℕ} {T : Tile} {M : Ledger}

def halfJ (T : Tile) :=
  let m := (T.loJ+T.hiJ)/2
  if 4 ≤ T.hiJ-T.loJ then 4*((m+2)/4)-1 else m

def halfLeft (T : Tile) (n : ℕ) :=
  if n=1 then {T with hiI := (T.loI+T.hiI)/2}
  else if n=2 then {T with hiJ := halfJ T}
  else if n=3 then {T with hiD := (T.loD+T.hiD)/2}
  else {T with hiV := (T.loV+T.hiV)/2}

def halfRight (T : Tile) (n : ℕ) :=
  if n=1 then {T with loI := (T.loI+T.hiI)/2+1}
  else if n=2 then {T with loJ := halfJ T+1}
  else if n=3 then {T with loD := (T.loD+T.hiD)/2+1}
  else {T with loV := (T.loV+T.hiV)/2+1}

theorem visit_split (n : ℕ) (hv : Visit T X Y S V) :
    Visit (halfLeft T n) X Y S V ∨ Visit (halfRight T n) X Y S V := by
  rw [halfLeft,halfRight]
  split
  · rcases le_or_gt X ((T.loI+T.hiI)/2) with h|h
    · exact Or.inl ⟨⟨hv.x.1,h⟩,hv.y,hv.s,hv.v⟩
    exact Or.inr ⟨⟨h,hv.x.2⟩,hv.y,hv.s,hv.v⟩
  split
  · rcases le_or_gt Y (halfJ T) with h|h
    · exact Or.inl ⟨hv.x,⟨hv.y.1,h⟩,hv.s,hv.v⟩
    exact Or.inr ⟨hv.x,⟨h,hv.y.2⟩,hv.s,hv.v⟩
  split
  · rcases le_or_gt S ((T.loD+T.hiD)/2) with h|h
    · exact Or.inl ⟨hv.x,hv.y,⟨hv.s.1,h⟩,hv.v⟩
    exact Or.inr ⟨hv.x,hv.y,⟨h,hv.s.2⟩,hv.v⟩
  rcases le_or_gt V ((T.loV+T.hiV)/2) with h|h
  · exact Or.inl ⟨hv.x,hv.y,hv.s,⟨hv.v.1,h⟩⟩
  exact Or.inr ⟨hv.x,hv.y,hv.s,⟨h,hv.v.2⟩⟩

theorem settle_split (n : ℕ) (hl : Settled p (halfLeft T n)) (hr : Settled p (halfRight T n)) :
    Settled p T := by
  intro X Y S V hf hv
  rcases visit_split n hv with h|h
  · exact hl X Y S V hf h
  exact hr X Y S V hf h

end Wits.Gaussian.V14.Geo

end
end

-- V14GeoBypass 5953561deaa15ee7a69536ab4d9052ab22bdf2de05f8dc10b15f127e3f1e4a51
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
variable {X Y S V w h : ℕ} {T : Tile} {M : Ledger}

def highDisplacement (T : Tile) :=
  max (T.hiJ-T.loD) (min 187 (T.hiD+1-T.loJ))

def lowDisplacement (T : Tile) :=
  max (T.loD-T.hiJ) (T.loJ-(T.hiD+1))

def clearCore (T : Tile) :=
  184 < T.loD ∧ upperInv (T.hiJ+1) < 2500*(T.loD-168) ∧
  T.hiD < 324 ∧ 86 < T.loJ ∧ T.hiJ < 166 ∧ T.hiV < 32

instance choose_clear (T : Tile) : Decidable (clearCore T) := by
  unfold clearCore
  infer_instance

def emptyTile (T : Tile) := decide (T.hiJ+186 < T.loD ∨ clearCore T ∨
  10*(400*(T.hiV+1)+highDisplacement T ^2) < 9*T.loJ^2 ∨
  6400+(T.hiJ+1)^2 < 400*T.loV+lowDisplacement T ^2)

theorem high_displacement (hf : Subject X Y S V) (hv : Visit T X Y S V) :
    max |(S:ℝ)-Y| |(S:ℝ)-Y+1| ≤ highDisplacement T := by
  obtain ⟨hy,hy'⟩ := hv.y
  obtain ⟨hd,hd'⟩ := hv.s
  have hz := hf.max
  have h1 : (Y:ℝ) ≤ S + (highDisplacement T:ℝ) := by
    exact_mod_cast (by unfold highDisplacement;omega : Y ≤ S + highDisplacement T)
  have h2 : (S:ℝ)+1 ≤ Y + (highDisplacement T:ℝ) := by
    exact_mod_cast (by unfold highDisplacement;omega : S+1 ≤ Y + highDisplacement T)
  rw [max_le_iff,abs_le,abs_le]
  constructor <;> constructor <;> linarith only [h1,h2]

theorem low_displacement (hv : Visit T X Y S V) :
    (lowDisplacement T:ℝ) ≤ max (max 0 ((S:ℝ)-Y)) (-((S:ℝ)-Y)-1) := by
  obtain ⟨hy,hy'⟩ := hv.y
  obtain ⟨hd,hd'⟩ := hv.s
  rw [lowDisplacement,Nat.cast_max,max_le_iff]
  constructor
  · apply le_trans _ (le_max_left ..)
    by_cases h : T.hiJ ≤ T.loD
    · rw [Nat.cast_sub h]
      exact le_max_of_le_right (sub_le_sub (by exact_mod_cast hd) (by exact_mod_cast hy'))
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    exact le_max_left ..
  by_cases h : T.hiD+1 ≤ T.loJ
  · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
    apply le_max_of_le_right
    have hh : (T.loJ:ℝ) ≤ Y := by exact_mod_cast hy
    have hh' : (S:ℝ) ≤ T.hiD := by exact_mod_cast hd'
    linarith only [hh,hh']
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
  exact (le_max_left ..).trans (le_max_left ..)

theorem core_excluded (hf : Subject X Y S V) (hv : Visit T X Y S V) (hc : clearCore T) : False := by
  obtain ⟨hy,hy'⟩ := hv.y
  obtain ⟨hd,hd'⟩ := hv.s
  have hk := hv.v.2
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hc
  have ha : 184 < (S:ℝ) := by exact_mod_cast h1.trans_le hd
  have hb : (S:ℝ) < 324 := by exact_mod_cast hd'.trans_lt h3
  have hg : 86 < (Y:ℝ) := by exact_mod_cast h4.trans_le hy
  have hh : (Y:ℝ) < 166 := by exact_mod_cast hy'.trans_lt h5
  have he : (V:ℝ) < 32 := by exact_mod_cast hk.trans_lt h6
  have hq : (T.loD:ℝ) ≤ Y+((S:ℝ)-Y) := by
    have : (T.loD:ℝ) ≤ S := by exact_mod_cast hd
    linarith only [this]
  have hx := press_gap ⟨hy',by omega⟩ hq
  have hu : 420000 < ((2500*T.loD-upperInv (T.hiJ+1):ℕ):ℝ) := by
    exact_mod_cast (by omega : 420000 < 2500*T.loD-upperInv (T.hiJ+1))
  have hm : 4.20 < (Y+((S:ℝ)-Y))/40-gamma ((Y+1)/40) := by
    rcases max_choice (((Y:ℝ)+(S-Y))/40-gamma ((Y+1)/40)) 0 with h|h <;>
      rw [h] at hx <;> linarith only [hx,hu]
  rcases hf.exc with h|h|h|h|h|h <;> linarith only [ha,hb,hg,hh,he,hm,h]

end Wits.Gaussian.V14.Geo

end
end

-- V14GeoBypassSound 3168fb86931a2e9ee4c7792d161727ea760930ad124ae18365f07c1ca96d4b98
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
variable {X Y S V w h : ℕ} {T : Tile} {M : Ledger}

theorem empty_valid (hc : emptyTile T = true) : Settled p T := by
  intro X Y S V hf hv
  rw [emptyTile,decide_eq_true_eq] at hc
  have h := hf.ret
  obtain ⟨_,_,h1,h2⟩ := h
  rcases hc with h|h|h|h
  · have hl := hv.s.1
    have hh := hv.y.2
    have hu := hf.max
    omega
  · exact (core_excluded hf hv h).elim
  · have ha : 10*(400*((T.hiV:ℝ)+1)+(highDisplacement T:ℝ)^2) < 9*(T.loJ:ℝ)^2 := by
      exact_mod_cast h
    have hb := pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left ..))
      (high_displacement hf hv) 2
    have hd : (V:ℝ) ≤ T.hiV := by exact_mod_cast hv.v.2
    have hy := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) T.loJ)
      (by exact_mod_cast hv.y.1 : (T.loJ:ℝ) ≤ Y) 2
    linarith only [h1,ha,hb,hd,hy]
  have ha : 6400+((T.hiJ:ℝ)+1)^2 < 400*(T.loV:ℝ)+(lowDisplacement T:ℝ)^2 := by
    exact_mod_cast h
  have hb := pow_le_pow_left₀ (Nat.cast_nonneg _) (low_displacement hv) 2
  have hd : (T.loV:ℝ) ≤ V := by exact_mod_cast hv.v.1
  have hy := pow_le_pow_left₀ (by positivity : 0 ≤ (Y:ℝ)+1)
    (by exact_mod_cast (Nat.add_le_add_right hv.y.2 1) : (Y:ℝ)+1 ≤ T.hiJ+1) 2
  linarith only [h2,ha,hb,hd,hy]

end Wits.Gaussian.V14.Geo

end
end

-- V14GeoTilePrice 1bbdabdf25ad231af996ce9614b48400e3d77df7befc7a883e60e64a5d02782e
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
variable {X Y S V w h : ℕ} {T : Tile} {M : Ledger}

theorem bank_sound (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified)
    (hM : Audited M) (hv : Visit T X Y S V) (hb : bankTest T i = true) :
    tableBase * testDebit p X Y ≤ (entryCost i:ℝ) := by
  rw [bankTest,decide_eq_true_eq] at hb
  obtain ⟨hi,h1,h2,h3,h4,h5,h6,h7,h8⟩ := hb
  have ht := hM.entries i hi
  rw [entryTest,decide_eq_true_eq] at ht
  rw [← ht]
  exact bill_slice hp hQ hs ⟨h1,h2,h3,h4,⟨h5.trans hv.x.1,hv.x.2.trans h6⟩,
    ⟨h7.trans hv.y.1,hv.y.2.trans h8⟩⟩

theorem tile_panel (hv : Visit T X Y S V) (hT : regional T = true) :
    Panel T.loI T.loJ T.hiI T.hiJ X Y := by
  rw [regional,decide_eq_true_eq] at hT
  exact ⟨hT.1,hT.2.1,hT.2.2.1,hT.2.2.2.1,hv.x,hv.y⟩

theorem credit_sound (hp : p.σ=5) (hs : SheetVerified) (hM : Audited M)
    (hf : Subject X Y S V) (hv : Visit T X Y S V) (hT : regional T = true)
    (hR : w=0 ∨ spanD (creditCode M.key w) = radius T.hiI T.loJ T.hiD) :
    ∃ N : ℝ, 0 < N ∧ (credit T M.key w:ℝ) ≤
      tableBase*press p X Y ((S:ℝ)-Y) V N := by
  unfold credit
  split
  · rw [Nat.cast_zero]
    exact ⟨1,one_pos,mul_nonneg tableBase_pos.le (le_max_left ..)⟩
  rename_i hw
  have hl : ticketOK (creditCode M.key w) = true := hM.keys _
  obtain ⟨hk,ho⟩ := bounded_ticket hs hl
  rw [hR.resolve_left hw] at ho
  have ha : (Y:ℝ)+((S:ℝ)-Y) ∈ Icc (T.loD:ℝ) T.hiD := by
    rw [add_sub_cancel]
    exact ⟨by exact_mod_cast hv.s.1,by exact_mod_cast hv.s.2⟩
  rw [regional,decide_eq_true_eq] at hT
  obtain ⟨h1,h2,h3,h4,h5⟩ := hT
  exact ⟨_,rate_pos hk,award_valid hp hf.x hf.y ⟨h1,hv.x.1⟩ ⟨hv.x.2,h2⟩ ⟨h3,hv.y.1⟩
    ⟨hv.y.2,h4⟩ h5 ha ⟨Nat.cast_nonneg _,by exact_mod_cast hv.v.2⟩ (prices_positive ⟨_,hk⟩) ho⟩

theorem tile_price (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified) (hM : Audited M)
    (hf : Subject X Y S V) (hv : Visit T X Y S V) (hT : regional T = true)
    (hR : rowFits T (M.row i) = true)
    (hl : (M.bill j).lo = 4*T.loI+T.loJ) (hu : (M.bill j).hi = r40 T.hiI T.hiJ) :
    (dotNodes (M.row i).nodes (M.bill j).price:ℝ) ≤ (tableBase:ℝ)*
      (lowerTable p (rLeft X Y) (rRight X Y) (certLine ((S:ℝ)-Y) V)+0.0001) := by
  obtain ⟨R,hr,hb⟩ := hM.bills
  rw [rowFits,decide_eq_true_eq] at hR
  have ⟨hy,hy'⟩ := hv.y
  have ⟨hd,hd'⟩ := hv.s
  have hh := hf.max
  have ha : ((S:ℝ)-Y)+120 ∈ Icc ((M.row i).H:ℝ) (M.row i).A := by
    have h1 : ((M.row i).H:ℝ)+Y ≤ (S:ℝ)+120 := by
      exact_mod_cast (by omega : (M.row i).H+Y ≤ S+120)
    have h2 : (S:ℝ)+120 ≤ ((M.row i).A:ℝ)+Y := by
      exact_mod_cast (by omega : S+120 ≤ (M.row i).A+Y)
    exact ⟨by linarith only [h1],by linarith only [h2]⟩
  have hk : (V:ℝ) ∈ Icc ((M.row i).k:ℝ) (M.row i).K :=
    ⟨by exact_mod_cast hR.2.2.1.trans hv.v.1,by exact_mod_cast hv.v.2.trans hR.2.2.2⟩
  exact product_total hp hQ hs hM.keys hr (tile_panel hv hT) ha hk (hM.rows i) (hb j) hl hu

end Wits.Gaussian.V14.Geo

end
end

-- V14GeoSettle 0e85f39359a7fc9c06b7f5b00c8937f3f87294055ed0aa71da176913b89c629e
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
variable {X Y S V w h : ℕ} {T : Tile} {M : Ledger}

theorem tile_sound (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified) (hM : Audited M)
    (ht : payable T M w = true) : Settled p T := by
  intro X Y S V hf hv
  unfold payable at ht
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hT,hB⟩,hR⟩,hl,hu,hC,hc⟩ := ht
  have h1 := bank_sound hp hQ hs hM hv hB
  have h2 := tile_price hp hQ hs hM hf hv hT hR hl hu
  obtain ⟨N,hN,h3⟩ := credit_sound hp hs hM hf hv hT hC
  have h4 := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at h4
  refine ⟨N,hN,?_⟩
  rw [tableDelta]
  apply le_of_mul_le_mul_left _ tableBase_pos
  have h5 : (tableBase:ℝ)=100000000000000000 := by norm_num [tableBase,prec]
  linarith only [h1,h2,h3,h4,h5]

end Wits.Gaussian.V14.Geo

end
end

-- V14GeoFitTree ce9c5273c74693c3886ee41d179a47af58249d762698510a82231d412672fc56
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}
variable {X Y S V w h : ℕ} {T : Tile} {M : Ledger}

def nodeSignal (w : ℕ) := w%8
def nodeData (w : ℕ) := (w>>>3)%281474976710656

def fitTree (M : Ledger) : ℕ → Tile → ℕ → Bool
  | 0,_,_ => false
  | n+1,T,w =>
    if nodeSignal w = 0 then emptyTile T
    else if nodeSignal w = 5 then payable T M (nodeData w)
    else fitTree M n (halfLeft T (nodeSignal w)) (w>>>51) &&
      fitTree M n (halfRight T (nodeSignal w)) (w>>>(51*nodeData w))

theorem fit_tree_sound (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified) (hM : Audited M)
    (ht : fitTree M n T w = true) : Settled p T := by
  induction n generalizing T w with
  | zero => simp [fitTree] at ht
  | succ n ih =>
    rw [fitTree] at ht
    split at ht
    · exact empty_valid ht
    split at ht
    · exact tile_sound hp hQ hs hM ht
    rw [Bool.and_eq_true] at ht
    exact settle_split _ (ih ht.1) (ih ht.2)

def combined (T U W : Tile) (i : ℕ) :=
  decide (halfLeft T i = U ∧ halfRight T i = W)

theorem join_tree {U W : Tile} (i : ℕ) (h : combined T U W i = true)
    (hu : Settled p U) (hw : Settled p W) : Settled p T := by
  rw [combined,decide_eq_true_eq] at h
  exact settle_split i (h.1.symm ▸ hu) (h.2.symm ▸ hw)

end Wits.Gaussian.V14.Geo

end
end

-- V14GeoInitFee 6f94e6216975d9b5bcd679aa56bd4879f03a39f7f1a1c2f8d38f4d8102a8b6fa
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.InitPass
open Parameters Local Local.Low Local.Scatter Local.Scatter.Narrow Real Trace TableBound PacketEstimate
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
variable {p : Parameters} {T : ℝ → ℝ}
variable {a b c d e x y l r k m u v w s t z : ℝ} {i j n : ℕ}

abbrev Beam := Local.Scatter.Side
def lever (w a : ℝ) := 5.673-w-2*a-w^2/(5.673-a-2*w)

def light (w a x r : ℝ) := (5.673-a+2*w)*2.6 *
  exp (((r+2*w)^2-(5.673-a-x)^2)/2)

def penalty (w l r q : ℝ) := (2*r+(1-l^2)*(2*w))*q+(1-l^2)/2*q^2

def tagFee (w a l r : ℝ) :=
  max (max (r-Local.Scatter.C l*(lever w a-r)) (r-Local.Scatter.C r*(lever w a-r))) 0

def applyFee (w a _l r : ℝ) :=
  if r ≤ 1.6 then light w a r r else 2*r+6

def price (w a l r : ℝ) :=
  if l < 1 then penalty w l r (light w a r r) + penalty w l r (light w a (-l) r)
  else tagFee w a l r * applyFee w a l r

def grid (i : ℕ) := (i:ℝ)/500

def total (w a : ℝ) :=
  (∑ i ∈ Finset.range 5000, price w a (grid i) (grid (i+1))*bell (grid i))/500 + 0.000002

structure Range (w a : ℝ) : Prop where
  pos : 0 < w
  top : w ≤ 0.52
  below : -w ≤ a
  above : a ≤ w

def beam (h : Range w a) : Beam :=
  ⟨5.673-a,2.6,w+a,by linarith [h.top,h.above],by norm_num,by linarith [h.below]⟩

structure Slice (l r : ℝ) : Prop where
  nn : 0 ≤ l
  next : l ≤ r
  cap : l < 1 → r ≤ 1

theorem actual_grid (i : ℕ) : Slice (grid i) (grid (i+1)) := by
  unfold grid
  push_cast
  refine ⟨by positivity,by linarith,?_⟩
  intro h
  have hl : i < 500 := by exact_mod_cast (by linarith : (i:ℝ) < 500)
  have hh : (i:ℝ)+1 ≤ 500 := by exact_mod_cast (by omega : i+1 ≤ 500)
  linarith

theorem light_pos (hw : Range w a) (x r : ℝ) : 0 ≤ light w a x r :=
  mul_nonneg (mul_nonneg (by linarith [hw.top,hw.pos,hw.above]) (by norm_num)) (exp_pos _).le

theorem cost_pos (hw : Range w a) (hx : Slice l r) : 0 ≤ price w a l r := by
  have h1 : 0 ≤ r := hx.nn.trans hx.next
  rw [price]
  split
  · rename_i h
    have hv : 0 ≤ 1-l^2 := by nlinarith only [h,hx.nn]
    have he {u : ℝ} (hu : 0 ≤ u) : 0 ≤ penalty w l r u :=
      add_nonneg (mul_nonneg (add_nonneg (by positivity) (mul_nonneg hv
        (mul_nonneg (by norm_num) hw.pos.le))) hu) (mul_nonneg (by positivity) (sq_nonneg _))
    exact add_nonneg (he (light_pos hw _ _)) (he (light_pos hw _ _))
  apply mul_nonneg (le_max_right ..)
  unfold applyFee
  split
  · exact light_pos hw _ _
  positivity

end Wits.Gaussian.V14.Geo.InitPass

end
end

-- V14GeoInitCodes 7a0a740ad0169c28dc582d13245d41b604846e60b270ee65f1597fe85c53fe2f
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.InitPass
open Parameters Local Local.Low Local.Scatter Local.Scatter.Narrow Real Trace TableBound PacketEstimate
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
variable {p : Parameters} {T : ℝ → ℝ}
variable {a b c d e x y l r k m u v w s t z : ℝ} {i j n : ℕ}


def sample (i : ℕ) := (0x223a06b2c0382e02965c51e852e2407e59234e1ad6277694a833e6ab1a3d98b0c084a85e1f7870d4fdc5a40a264ff104b186f1242f6961446508af883ba3819a300b09a04c26820e200e37a0627a02aad81283c080a2037e70185080a954049c00202400e040061d802ab8012a9008288039180190000af4 >>> (21*i)) % 2097152

def upperK (z : ℕ) := if z < 8000 then sheetUp (2*z) else bellUpper 800000
def lowerK (z : ℕ) := sheetLo (2*z)
def faceD (W B : ℕ) := 5673+W-B
def faceH (W B : ℕ) :=
  let D := faceD W B
  1000*(D-B)-natUp (1000*W*W) (D-2*W)

def lightCode (W B y r : ℕ) := natUp
  ((faceD W B+2*W)*26*upperK y*100000000000) (lowerK (r+2*W))

def factorCode (W B z r : ℕ) :=
  let H := faceH W B
  2*r*1000000000 + (r*r-1000000)*(1000*r-H) - (z*z-1000000)*(H-1000*r)

def chip (W B z r : ℕ) :=
  if z < 1000 then
    let u := lightCode W B (faceD W B-r) r
    let v := lightCode W B (faceD W B+z) r
    let c := 1000000-z*z
    2*(2*r*1000000+2*W*c)*1000000000000*(u+v)+c*(u*u+v*v)
  else
    let u := if r ≤ 1600 then lightCode W B (faceD W B-r) r else (2*r+6000)*1000000000000
    factorCode W B z r * u * 1000000000

def chipPrice (W B i : ℕ) := chip W B (2*i) (2*i+2)*upperK (2*i)

def parts (W B i : ℕ) := serial (fun j => chipPrice W B (i*50+j)) 50

def passTotal (W B : ℕ) := serial (parts W B) 100

def signedCheck (W B i : ℕ) := decide (
  passTotal W B + 200*10^46 ≤ sample i * 10^46)

def scale (z : ℕ) := (z:ℝ)/1000
def offset (W B : ℕ) := scale B - scale W

structure Valid (W B : ℕ) : Prop where
  positive : 0 < W
  small : W ≤ 520
  bound : B ≤ 2*W

theorem range_valid {W B : ℕ} (h : Valid W B) : Range (scale W) (offset W B) := by
  have h1 := Nat.cast_pos (α:=ℝ) |>.mpr h.positive
  have h2 : (W:ℝ) ≤ 520 := by exact_mod_cast h.small
  have h3 : (B:ℝ) ≤ 2*W := by exact_mod_cast h.bound
  unfold offset scale
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) B]



end Wits.Gaussian.V14.Geo.InitPass

end
end

-- V14GeoInitLanes 2f4a455b7cbf0cec95b0b863a5c2073206ccc45c83147653928a1ba93c7af321
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.InitPass
open Parameters Local Local.Low Local.Scatter Local.Scatter.Narrow Real Trace TableBound PacketEstimate
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200
variable {p : Parameters} {T : ℝ → ℝ}
variable {a b c d e x y l r k m u v w s t z : ℝ} {i j n : ℕ}

variable {W B J Z D G : ℕ}

def lane (f : ℕ → ℕ) (n q : ℕ) := serial (fun j => f (n+j)) q

theorem merge_lane {f : ℕ → ℕ} {u v q m : ℕ}
    (h : serial f n = u) (h' : lane f n m = v) (he : u+v=q) : serial f (n+m)=q := by
  rw [← he,← h,← h',serial_sum,Finset.sum_range_add,serial_sum,lane,serial_sum]

theorem finish_lane {q : ℕ} (h : serial (parts W B) 100 = q)
    (he : q+200*10^46 ≤ sample i*10^46) : signedCheck W B i = true := by
  rw [signedCheck,decide_eq_true_eq,passTotal,h]
  exact he

theorem grid_sum (f : ℕ → ℕ) (m n : ℕ) :
    serial (fun i => serial (fun j => f (i*m+j)) m) n =
      ∑ i ∈ Finset.range (n*m), f i := by
  induction n with
  | zero => simp [serial]
  | succ n ih =>
    rw [serial,ih,Nat.succ_mul,Finset.sum_range_add,serial_sum]

theorem pass_sum (W B : ℕ) :
    passTotal W B = ∑ i ∈ Finset.range 5000, chipPrice W B i :=
  grid_sum (chipPrice W B) 50 100

end Wits.Gaussian.V14.Geo.InitPass

end
end

-- V14GeoAdopt e8a6be81b2823140148fa428270798eb35af504bba49ef421f6a8398989adfa5
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

def liftRow (r : Bare.Record) : Record := ⟨r.head,r.nodes,r.proof⟩

def liftBill (b : Bare.Bill) : Bill := ⟨b.lo,b.hi,b.price⟩

def liftTile (t : Bare.Tile) : Tile :=
  ⟨t.loI,t.loJ,t.loD,t.loV,t.hiI,t.hiJ,t.hiD,t.hiV⟩

def liftLedger (M : Bare.Ledger) : Ledger :=
  ⟨M.key,fun i => liftRow (M.row i),fun i => liftBill (M.bill i)⟩

theorem adopt_stripe : Bare.stripe = stripe := by
  funext f n
  induction n with
  | zero => rfl
  | succ n ih => rw [Bare.stripe,stripe,ih]

theorem adopt_overlap : Bare.overlapCode = overlapCode := by
  funext D T
  rw [Bare.overlapCode,overlapCode,adopt_serial]
  rfl

theorem adopt_ticket (i : ℕ) : Bare.ticketOK (Bare.lockAt i) = ticketOK (lockAt i) := by
  simp only [Bare.ticketOK,ticketOK,adopt_overlap]
  all_goals rfl

theorem adopt_chip : Bare.chipPrice = InitPass.chipPrice := by rfl

theorem adopt_parts : Bare.parts = InitPass.parts := by
  funext W B i
  rw [Bare.parts,InitPass.parts,adopt_serial,adopt_chip]

theorem adopt_signed (W B i : ℕ) :
    Bare.signedCheck W B i = InitPass.signedCheck W B i := by
  simp only [Bare.signedCheck,InitPass.signedCheck,Bare.passTotal,InitPass.passTotal,
    adopt_serial,adopt_parts]
  all_goals rfl

theorem adopt_stopped {W B i : ℕ} (h : Bare.signedCheck W B i = true) :
    InitPass.signedCheck W B i = true := (adopt_signed W B i).symm.trans h

theorem adopt_risk : Bare.boundRisk = boundRisk := by rfl

theorem adopt_step : Bare.stepTest = stepTest := by
  funext P w H A k K j q
  rw [Bare.stepTest,stepTest,adopt_risk]
  rfl

theorem adopt_walk : Bare.walk = walk := by
  funext P w H A k K m j q
  induction m generalizing j q with
  | zero => rfl
  | succ m ih =>
    rw [Bare.walk,walk,adopt_step,ih]
    rfl

theorem adopt_row (r : Bare.Record) :
    Bare.rowTest Bare.ringAt r = rowTest Bare.ringAt (liftRow r) := by
  rw [Bare.rowTest,rowTest,adopt_walk]
  rfl

theorem adopt_bill (f : ℕ → ℕ) (b : Bare.Bill) :
    Bare.billTest f b = billTest f (liftBill b) := by
  simp only [Bare.billTest,billTest,adopt_stripe]
  all_goals rfl

theorem adopt_density (i : ℕ) : Bare.smallDens i = smallDens i := by rfl

theorem adopt_pay (M : Bare.Ledger) (t : Bare.Tile) (w : ℕ) :
    Bare.payable t M w = payable (liftTile t) (liftLedger M) w := by rfl

theorem adopt_empty (t : Bare.Tile) : Bare.emptyTile t = emptyTile (liftTile t) := by rfl

theorem adopt_left (t : Bare.Tile) (i : ℕ) :
    liftTile (Bare.halfLeft t i) = halfLeft (liftTile t) i := by
  unfold Bare.halfLeft halfLeft
  split_ifs <;> rfl

theorem adopt_right (t : Bare.Tile) (i : ℕ) :
    liftTile (Bare.halfRight t i) = halfRight (liftTile t) i := by
  unfold Bare.halfRight halfRight
  split_ifs <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem adopt_tree (M : Bare.Ledger) (n : ℕ) (t : Bare.Tile) (w : ℕ) :
    Bare.fitTree M n t w = fitTree (liftLedger M) n (liftTile t) w := by
  induction n generalizing t w with
  | zero => rfl
  | succ n ih =>
    rw [Bare.fitTree,fitTree]
    simp only [adopt_empty,adopt_pay,ih,adopt_left,adopt_right,Bare.nodeSignal,nodeSignal,
      Bare.nodeData,nodeData]

theorem adopt_combined {u v t : Bare.Tile} {i : ℕ} (h : Bare.combined t u v i = true) :
    combined (liftTile t) (liftTile u) (liftTile v) i = true := by
  rw [Bare.combined,decide_eq_true_eq] at h
  rw [combined,decide_eq_true_eq,←adopt_left,←adopt_right,h.1,h.2]
  exact ⟨rfl,rfl⟩

end Wits.Gaussian.V14.Geo

end
end

-- V14GeoAdoptSeed 52144b9b9a1a71a584df13ae4093b99c40220b95a7a7d0ef5884400698290c4c
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

theorem adopt_rowAt (i : ℕ) : liftRow (Bare.rowSet0 i) = rowSet0 i := by
  unfold Bare.rowSet0 rowSet0
  split_ifs <;> rfl

theorem adopt_seed_step (n : ℕ) :
    Bare.inspectAll (fun i => Bare.rowTest Bare.ringAt (Bare.rowSet0 i)) n =
      inspectAll (fun i => rowTest ringAt (rowSet0 i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Bare.inspectAll,inspectAll,ih,adopt_row,adopt_rowAt]
    rfl

theorem adopt_seed : Bare.Start := (adopt_seed_step 8).trans accepted0

theorem adopt_locks : ∀ i < 3220, Bare.ticketOK (Bare.lockAt i) = true := by
  intro i hi
  rw [adopt_ticket]
  exact lockProof3220 i hi

end Wits.Gaussian.V14.Geo

end
end
