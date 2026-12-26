/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpCert
public import WitsBenchmark.CP52Receiver

@[expose] public section

/-! The check against the definitions of the project. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
set_option Elab.async false
noncomputable section
namespace Bp
open Finset
open Wits.Gaussian.V13.FixedPath (phaseCut phaseLength cellSeries nodeSignal nodePoint nodeWeight ruleNode ruleCoeff pointW spanW cheb arcSeries coeffRow phaseVar gridFit gridDensity singleDensity mesh135 grid135 rowPart retained135 pinned nodes_checked shortRow val430 row430 arcColumns atIndex initial)
abbrev uF' := Wits.Gaussian.unitFactor
variable {θ : ℝ} {Zs : List (List ℕ)} {qs : List ℕ} {Cs : List (List ℕ)} {cs ks : List ℕ} {gs es : List (List ℕ)} {zr : ℕ → ℝ}
/-- table of Chebyshev values at the points `zr` -/
structure ZOk (Zs : List (List ℕ)) (qs : List ℕ) (zr : ℕ → ℝ) : Prop where
  h48 : 48 ≤ Zs.length
  hqs : qs.length = 48
  hz : ∀ r < Zs.length, |zr r| ≤ 1.15
  node : ∀ j : Fin 48, zr j = ruleNode j
  len : ∀ r < Zs.length, (Zs.getD r []).length = 11
  hZ : ∀ r < Zs.length, ∀ k < 11, |((Zs.getD r []).getD k 0:ℝ)-(cheb k (zr r)+128)*2^224| ≤ 1 ∧ |cheb k (zr r)| ≤ 128
  hq : ∀ j : Fin 48, |(qF qs j:ℝ)-ruleCoeff j/2*2^224| ≤ 2
/-- coefficients of a phase -/
structure COk (θ : ℝ) (Cs : List (List ℕ)) (cs : List ℕ) : Prop where
  hCs : Cs.length = 13
  hc : ∀ i : Fin 14, |(cs.getD i 0:ℝ)-(phaseCut θ i+64)*2^224| ≤ 1
  len : ∀ i : Fin 13, (Cs.getD i []).length = 11
  hC : ∀ i : Fin 13, ∀ k : Fin 11, |((Cs.getD i []).getD k 0:ℝ)-(arcSeries (coeffRow i k) (phaseVar θ)+64)*2^224| ≤ 1 ∧ |arcSeries (coeffRow i k) (phaseVar θ)| ≤ 64
def XR (θ : ℝ) (zr : ℕ → ℝ) (i r : ℕ) : ℝ := if h : i < 13 then pointW (phaseCut θ) ⟨i,h⟩ (zr r) else 0
def UR (θ : ℝ) (zr : ℕ → ℝ) (i r : ℕ) : ℝ := if h : i < 13 then cellSeries θ ⟨i,h⟩ (zr r) else 0
def lR (θ : ℝ) (i : ℕ) : ℝ := if h : i < 13 then phaseLength θ ⟨i,h⟩ else 0
def kR (j : ℕ) : ℝ := if h : j < 48 then ruleCoeff ⟨j,h⟩/2 else 0
theorem dotL_sum (a b : List ℕ) (h : b.length = a.length) : dotL a b = ∑ k ∈ range a.length, a.getD k 0*b.getD k 0 := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      rw [List.length_cons,sum_range_succ',show dotL (x::a) (y::b) = dotL a b+x*y from rfl,ih b (by simpa using h)]
      rfl
theorem sumL_sum (a : List ℕ) : sumL a = ∑ k ∈ range a.length, a.getD k 0 := by
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.length_cons,sum_range_succ',show sumL (x::a) = sumL a+x from rfl,ih];rfl
theorem fin_div {W D : ℕ} {S v B : ℝ} (hS : 0 < S) (hD : 0 < D) {m : ℝ} (hm : (D:ℝ) = m*S) (hm1 : 1 ≤ m) (h : |(W:ℝ)-m*S*(v*S)| ≤ B*S) : |((W/D:ℕ):ℝ)-v*S| ≤ B+1 := by
  have h1 := fdiv W hD
  have hp : 0 < m*S := by positivity
  rw [hm] at h1
  have h2 : |(W:ℝ)/(m*S)-v*S| ≤ B := by
    rw [show (W:ℝ)/(m*S)-v*S = (W-m*S*(v*S))/(m*S) by field_simp,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    refine h.trans ?_
    have hB : 0 ≤ B*S := (abs_nonneg _).trans h
    nlinarith
  rw [abs_le] at h2 ⊢
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
theorem coor_nat (c0 c1 : ℕ) (Z : List ℕ) : coor c0 c1 Z = (c1*Z.getD 1 0+c0*(2^232-Z.getD 1 0)-127*((c0+c1)*2^224))/2^225 := by
  have e : hd (tl Z) = Z.getD 1 0 := by
    cases Z with
    | nil => rfl
    | cons a Z => cases Z <;> rfl
  have e2 : two = 2^232 := by decide +kernel
  rw [coor,e,e2]
  rw [shr,shl]
  rfl
set_option maxHeartbeats 1000000 in
theorem coor_err {c0 c1 : ℕ} {Z : List ℕ} {t0 t1 z : ℝ} (h0 : |(c0:ℝ)-(t0+64)*2^224| ≤ 1) (h1 : |(c1:ℝ)-(t1+64)*2^224| ≤ 1) (hZ : |(Z.getD 1 0:ℝ)-(z+128)*2^224| ≤ 1)
    (hz : |z| ≤ 1.15) (b0 : |t0| ≤ 50) (b1 : |t1| ≤ 50) : |(coor c0 c1 Z:ℝ)-(t1*(1+z)/2+t0*(1-z)/2+64)*2^224| ≤ 1000 := by
  rw [coor_nat]
  set ζ := Z.getD 1 0
  have hS : (0:ℝ) < 2^224 := by positivity
  have big : (1000000:ℝ) ≤ 2^224 := by norm_num
  have c232 : ((2^232:ℕ):ℝ) = 256*2^224 := by rw [castQ];norm_num
  have c225 : ((2^225:ℕ):ℝ) = 2*2^224 := by rw [castQ];norm_num
  have c224 := castQ 224
  obtain ⟨z1,z2⟩ := abs_le.mp hz
  have hZ' := abs_le.mp hZ
  have t00 := abs_le.mp b0
  have t10 := abs_le.mp b1
  have hle : ζ ≤ 2^232 := by
    have : (ζ:ℝ) ≤ ((2^232:ℕ):ℝ) := by
      rw [c232]
      have := mul_le_mul_of_nonneg_right z2 hS.le
      linarith [hZ'.2]
    exact_mod_cast this
  generalize hP : (2:ℝ)^224 = S at *
  have key : |((c1:ℝ)*ζ+c0*(256*S-ζ)-127*((c0+c1)*S))-2*S*((t1*(1+z)/2+t0*(1-z)/2+64)*S)| ≤ 200*S := by
    set e0 := (c0:ℝ)-(t0+64)*S with he0
    set e1 := (c1:ℝ)-(t1+64)*S with he1
    set f := (ζ:ℝ)-(z+128)*S with hf
    have e : ((c1:ℝ)*ζ+c0*(256*S-ζ)-127*((c0+c1)*S))-2*S*((t1*(1+z)/2+t0*(1-z)/2+64)*S) = e1*((1+z)*S+f)+e0*((1-z)*S-f)+(t1-t0)*S*f := by
      rw [show (c0:ℝ) = (t0+64)*S+e0 by rw [he0];ring,show (c1:ℝ) = (t1+64)*S+e1 by rw [he1];ring,show (ζ:ℝ) = (z+128)*S+f by rw [hf];ring]
      ring
    have zS1 := mul_le_mul_of_nonneg_right z1 hS.le
    have zS2 := mul_le_mul_of_nonneg_right z2 hS.le
    have q1 : |(1+z)*S+f| ≤ 3*S := by rw [abs_le];constructor <;> linarith [hZ'.1,hZ'.2]
    have q2 : |(1-z)*S-f| ≤ 3*S := by rw [abs_le];constructor <;> linarith [hZ'.1,hZ'.2]
    have q3 : |(t1-t0)*S| ≤ 100*S := by
      rw [abs_mul,abs_of_pos hS]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) hS.le
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul e1,abs_mul e0,abs_mul ((t1-t0)*S)]
    have r1 := mul_le_mul h1 q1 (abs_nonneg _) (by norm_num)
    have r2 := mul_le_mul h0 q2 (abs_nonneg _) (by norm_num)
    have r3 := mul_le_mul q3 hZ (abs_nonneg _) (by positivity)
    linarith
  have hv : 6 ≤ t1*(1+z)/2+t0*(1-z)/2+64 := by
    rcases le_total z (-1) with h|h
    · have p1 := mul_nonneg (sub_nonneg.mpr t10.2) (by linarith : 0 ≤ -(1+z))
      have p2 := mul_nonneg (by linarith [t00.1] : 0 ≤ t0+50) (by linarith : 0 ≤ 1-z)
      linarith
    · have p1 := mul_nonneg (by linarith [t10.1] : 0 ≤ t1+50) (by linarith : 0 ≤ 1+z)
      rcases le_total z 1 with h'|h'
      · have p2 := mul_nonneg (by linarith [t00.1] : 0 ≤ t0+50) (by linarith : 0 ≤ 1-z)
        linarith
      · have p2 := mul_nonneg (sub_nonneg.mpr t00.2) (by linarith : 0 ≤ z-1)
        linarith
  have hsub : 127*((c0+c1)*2^224) ≤ c1*ζ+c0*(2^232-ζ) := by
    have : ((127*((c0+c1)*2^224):ℕ):ℝ) ≤ ((c1*ζ+c0*(2^232-ζ):ℕ):ℝ) := by
      rw [Nat.cast_add,Nat.cast_mul c0,Nat.cast_sub hle,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,c224,c232]
      push_cast
      have := (abs_le.mp key).1
      have h3 : 200*S ≤ 2*S*(6*S) := by
        have := mul_le_mul_of_nonneg_left big hS.le
        linarith
      have h4 : 2*S*(6*S) ≤ 2*S*((t1*(1+z)/2+t0*(1-z)/2+64)*S) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv hS.le) (by positivity)
      linarith
    exact_mod_cast this
  refine (fin_div (B:=200) hS (by positivity) c225 (by norm_num) ?_).trans (by norm_num)
  rw [Nat.cast_sub hsub,Nat.cast_add,Nat.cast_mul c0,Nat.cast_sub hle,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,c224,c232]
  push_cast
  exact key
theorem sig_nat {C Z : List ℕ} (hC : C.length = 11) (hZ : Z.length = 11) : sig C Z = (∑ k ∈ range 11, C.getD k 0*Z.getD k 0+90176*(2^224*2^224)-((∑ k ∈ range 11, C.getD k 0)*(128*2^224)+
    (∑ k ∈ range 11, Z.getD k 0)*(64*2^224)))/2^224 := by
  have e : K1 = 90176*(2^224*2^224) := by decide +kernel
  have e1 : (2:ℕ)^231 = 128*2^224 := by norm_num
  have e2 : (2:ℕ)^230 = 64*2^224 := by norm_num
  rw [sig,dotL_sum C Z (by rw [hC,hZ]),sumL_sum,sumL_sum,hC,hZ,e,shr,shl,shl,e1,e2]
  rfl
theorem sig_err {C Z : List ℕ} {a t : ℕ → ℝ} (hC : C.length = 11) (hZ : Z.length = 11) (h1 : ∀ k < 11, |(C.getD k 0:ℝ)-(a k+64)*2^224| ≤ 1 ∧ |a k| ≤ 64)
    (h2 : ∀ k < 11, |(Z.getD k 0:ℝ)-(t k+128)*2^224| ≤ 1 ∧ |t k| ≤ 128) (h : |∑ k ∈ range 11, a k*t k| ≤ 45) :
    |(sig C Z:ℝ)-(∑ k ∈ range 11, a k*t k+64)*2^224| ≤ 20000 := by
  rw [sig_nat hC hZ]
  have hS : (0:ℝ) < 2^224 := by positivity
  have big : (1000000:ℝ) ≤ 2^224 := by norm_num
  have c224 := castQ 224
  generalize hP : (2:ℝ)^224 = S at *
  set A := ∑ k ∈ range 11, a k*t k
  have key : |(∑ k ∈ range 11, (C.getD k 0:ℝ)*Z.getD k 0+90176*(S*S)-((∑ k ∈ range 11, (C.getD k 0:ℝ))*(128*S)+(∑ k ∈ range 11, (Z.getD k 0:ℝ))*(64*S)))-1*S*((A+64)*S)| ≤ 2200*S := by
    have e : (∑ k ∈ range 11, (C.getD k 0:ℝ)*Z.getD k 0+90176*(S*S)-((∑ k ∈ range 11, (C.getD k 0:ℝ))*(128*S)+(∑ k ∈ range 11, (Z.getD k 0:ℝ))*(64*S)))-1*S*((A+64)*S) =
        ∑ k ∈ range 11, (((C.getD k 0:ℝ)-64*S)*(Z.getD k 0-128*S)-S*S*(a k*t k)) := by
      have e3 : ∑ k ∈ range 11, (((C.getD k 0:ℝ)-64*S)*(Z.getD k 0-128*S)-S*S*(a k*t k)) = ∑ k ∈ range 11, ((C.getD k 0:ℝ)*Z.getD k 0-(C.getD k 0:ℝ)*(128*S)-(Z.getD k 0:ℝ)*(64*S)+8192*(S*S)-S*S*(a k*t k)) :=
        sum_congr rfl fun k _ => by ring
      have e4 : ∑ k ∈ range 11, S*S*(a k*t k) = S*S*A := (mul_sum _ _ _).symm
      rw [e3,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←sum_mul,←sum_mul,e4,sum_const,card_range,nsmul_eq_mul]
      push_cast
      ring
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (200*S) fun k hk => ?_).trans ?_)
    · obtain ⟨c1,c2⟩ := h1 k (mem_range.mp hk)
      obtain ⟨d1,d2⟩ := h2 k (mem_range.mp hk)
      set u := (C.getD k 0:ℝ)-(a k+64)*S with hu
      set v := (Z.getD k 0:ℝ)-(t k+128)*S with hv
      rw [show ((C.getD k 0:ℝ)-64*S)*(Z.getD k 0-128*S)-S*S*(a k*t k) = u*(t k*S)+a k*S*v+u*v by rw [hu,hv];ring]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul u,abs_mul (a k*S),abs_mul u,abs_mul (t k),abs_mul (a k),abs_of_pos hS]
      have r1 := mul_le_mul c1 (mul_le_mul_of_nonneg_right d2 hS.le) (by positivity) (by norm_num)
      have r2 := mul_le_mul (mul_le_mul_of_nonneg_right c2 hS.le) d1 (abs_nonneg _) (by positivity)
      have r3 := mul_le_mul c1 d1 (abs_nonneg _) (by norm_num)
      linarith
    · rw [card_range,nsmul_eq_mul]
      push_cast
      linarith
  have hsub : (∑ k ∈ range 11, C.getD k 0)*(128*2^224)+(∑ k ∈ range 11, Z.getD k 0)*(64*2^224) ≤ ∑ k ∈ range 11, C.getD k 0*Z.getD k 0+90176*(2^224*2^224) := by
    have : (((∑ k ∈ range 11, C.getD k 0)*(128*2^224)+(∑ k ∈ range 11, Z.getD k 0)*(64*2^224):ℕ):ℝ) ≤ ((∑ k ∈ range 11, C.getD k 0*Z.getD k 0+90176*(2^224*2^224):ℕ):ℝ) := by
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,c224]
      have := (abs_le.mp key).1
      have h5 := (abs_le.mp h).1
      have h3 : 2200*S ≤ 1*S*((A+64)*S) := by
        have h6 : 1*S*(19*S) ≤ 1*S*((A+64)*S) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hS.le) (by positivity)
        have := mul_le_mul_of_nonneg_left big hS.le
        linarith
      push_cast
      linarith
    exact_mod_cast this
  refine (fin_div (B:=2200) (m:=1) hS (by positivity) (by rw [c224,one_mul]) le_rfl ?_).trans (by norm_num)
  rw [Nat.cast_sub hsub]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,c224]
  push_cast
  exact key
theorem CC_unit : CC uF' := by
  have h := Wits.Gaussian.V13.FixedPath.phase_constant.2
  rw [Wits.Gaussian.V13.FixedPath.normalizer430_eq] at h
  have h2 := Wits.Gaussian.V13.FixedPath.normal_hull
  refine ⟨by linarith [h2.1],by linarith [h2.2],by linarith [h2.1],?_⟩
  have h3 := fdiv (Wits.Gaussian.V13.FixedPath.c430*2^264) (b:=2^430) (by positivity)
  have e : F0 = Wits.Gaussian.V13.FixedPath.c430*2^264/2^430 := F0_eq
  rw [←e,Nat.cast_mul,castQ,castQ] at h3
  rw [val430,Wits.Gaussian.V13.FixedPath.eps430,Wits.Gaussian.V13.FixedPath.d430,castQ] at h
  change |(((Wits.Gaussian.V13.FixedPath.c430:ℕ):ℤ):ℝ)/2^430-_| ≤ _ at h
  rw [Int.cast_natCast] at h
  generalize (Wits.Gaussian.V13.FixedPath.c430:ℝ) = C at h h3
  have h4 := abs_le.mp h
  rw [mul_div_right_comm] at h3
  have hq : 0 < (2:ℝ)^264 := by positivity
  have h5 : (2:ℝ)*(1/2^430)*2^264 ≤ 1 := by norm_num
  rw [abs_le]
  constructor <;> nlinarith [h3.1,h3.2,h4.1,h4.2]
/-! ### The structures -/
open Wits.Gaussian.V13.FixedPath.WideSample in
theorem inp_of (ht : |θ-pinned| ≤ 0.004) (Z : ZOk Zs qs zr) (C : COk θ Cs cs) : Inp Zs qs Cs cs uF' (XR θ zr) (UR θ zr) (lR θ) kR := by
  have near (i : Fin 13) {z : ℝ} (hz : |z| ≤ 1.15) := Wits.Gaussian.V14.Outer.Debit.Common.Shell.extended_node_near ht i hz
  have cut (k : Fin 14) : |phaseCut θ k| ≤ 50 := by
    have h := wide_phase_switch_motion ht k
    rw [Wits.Gaussian.V13.FixedPath.switch_zero] at h
    linarith [(abs_sub_abs_le_abs_sub (phaseCut θ k) (Wits.Gaussian.V13.FixedPath.cutRef k)).trans h,Wits.Gaussian.V13.FixedPath.cut_radius k]
  have t (j : ℕ) (hj : j < 48) : j < Zs.length := hj.trans_le Z.h48
  have nx (i : Fin 13) (j : Fin 48) : XR θ zr i j = nodePoint θ i j := by rw [XR,dif_pos i.2,Z.node];rfl
  have nu (i : Fin 13) (j : Fin 48) : UR θ zr i j = nodeSignal θ i j := by
    rw [UR,dif_pos i.2,Z.node,nodeSignal,nodePoint,wide_from_cell ht]
  have nw (i : Fin 13) (j : Fin 48) : wR uF' (XR θ zr i j) (lR θ i) (kR j) = nodeWeight θ i j := by
    rw [nx,lR,dif_pos i.2,kR,dif_pos j.2,wR,nodeWeight,Wits.Gaussian.V13.FixedPath.sourcePdf,Wits.Gaussian.V13.FixedPath.sourceShape]
    ring
  refine ⟨CC_unit,Z.h48,Z.hqs,C.hCs,fun i hi j hj => ?_,fun i hi j hj => ?_,fun i hi => ?_,fun j hj => ?_,fun i hi j hj => ?_,fun i hi r hr => ?_,fun i hi j hj => ?_,fun i hi j hj => ?_,fun i hi => ?_,fun j hj => ?_⟩
  · rw [nx ⟨i,hi⟩ ⟨j,hj⟩]
    exact (wide_cell_radius ht (wide_phase_point ht _ (nodes_checked _).2.le)).le
  · rw [UR,dif_pos hi]
    exact (near _ (Z.hz j hj)).1
  · rw [lR,dif_pos hi]
    have := Wits.Gaussian.V13.FixedPath.length_full ht ⟨i,hi⟩
    constructor <;> linarith [this.1,this.2]
  · rw [kR,dif_pos hj]
    have h1 := (nodes_checked ⟨j,hj⟩).1
    have h2 : ruleCoeff ⟨j,hj⟩ ≤ 2.01 := (le_abs_self _).trans ((single_le_sum (f:=fun k => |ruleCoeff k|) (fun k _ => abs_nonneg _) (mem_univ _)).trans Wits.Gaussian.V13.FixedPath.weights_norm)
    constructor <;> linarith
  · rw [nw ⟨i,hi⟩ ⟨j,hj⟩]
    exact ⟨Wits.Gaussian.V14.Outer.Debit.Common.Shell.weight_floor ht _ _,(wide_small_weight ht _ _).2⟩
  · obtain ⟨j,hj⟩ := (near ⟨i,hi⟩ (Z.hz r hr)).2
    refine ⟨j,j.2,?_⟩
    rw [nu ⟨i,hi⟩ j,UR,dif_pos hi]
    exact hj
  · rw [XR,dif_pos hi,xF]
    have h := coor_err (C.hc (Fin.castSucc ⟨i,hi⟩)) (C.hc (Fin.succ ⟨i,hi⟩)) (Z.hZ j hj 1 (by norm_num)).1 (Z.hz j hj) (cut _) (cut _)
    have e : pointW (phaseCut θ) ⟨i,hi⟩ (zr j) = phaseCut θ (Fin.succ ⟨i,hi⟩)*(1+zr j)/2+phaseCut θ (Fin.castSucc ⟨i,hi⟩)*(1-zr j)/2 := by
      rw [pointW,spanW]
      ring
    rw [e]
    exact h.trans (by norm_num)
  · rw [UR,dif_pos hi,uF]
    have n0 := (near ⟨i,hi⟩ (Z.hz j hj)).1
    have e : cellSeries θ ⟨i,hi⟩ (zr j) = ∑ k ∈ range 11, (if h : k < 11 then arcSeries (coeffRow ⟨i,hi⟩ ⟨k,h⟩) (phaseVar θ) else 0)*cheb k (zr j) := by
      rw [cellSeries,←Fin.sum_univ_eq_sum_range (fun k => (if h : k < 11 then arcSeries (coeffRow ⟨i,hi⟩ ⟨k,h⟩) (phaseVar θ) else 0)*cheb k (zr j)) 11]
      exact sum_congr rfl fun k _ => by rw [dif_pos k.2]
    rw [e] at n0 ⊢
    refine sig_err (C.len ⟨i,hi⟩) (Z.len j hj) (fun k hk => ?_) (fun k hk => Z.hZ j hj k hk) n0
    rw [dif_pos hk]
    exact C.hC ⟨i,hi⟩ ⟨k,hk⟩
  · rw [lR,dif_pos hi,LF]
    have h := sub_err (C.hc (Fin.succ ⟨i,hi⟩)) (C.hc (Fin.castSucc ⟨i,hi⟩)) (by
      have := (Wits.Gaussian.V13.FixedPath.length_full ht ⟨i,hi⟩).1
      rw [phaseLength] at this
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rw [←sub_mul,add_sub_add_right_eq_sub] at h
    exact h.trans (by norm_num)
  · rw [kR,dif_pos hj]
    exact Z.hq ⟨j,hj⟩
end Bp
