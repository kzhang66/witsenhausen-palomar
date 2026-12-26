/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpRow

@[expose] public section

/-! One side of a row as a real sum over lattice points. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
/-- `n` at scale `2^224` is `x` up to `e` -/
def Ap (n : ℕ) (x e : ℝ) : Prop := |(n:ℝ)/2^224-x| ≤ e
theorem Ap.mono {n : ℕ} {x e f : ℝ} (h : Ap n x e) (hf : e ≤ f) : Ap n x f := le_trans h hf
theorem Ap.nonneg {n : ℕ} {x e : ℝ} (h : Ap n x e) : 0 ≤ e := (abs_nonneg _).trans h
theorem tiny : (1:ℝ)/2^224 ≤ 1e-60 := by norm_num
theorem Ap.mu {a b : ℕ} {x y e f X Y : ℝ} (ha : Ap a x e) (hb : Ap b y f) (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    Ap (Bp.mu a b) (x*y) (e*(Y+f)+X*f+1e-60) := by
  have hs : (0:ℝ) < 2^224 := by positivity
  have h := fdiv (a*b) (b:=2^224) (by positivity)
  rw [castQ,←mu_eq,Nat.cast_mul] at h
  unfold Ap at *
  set A := (a:ℝ)/2^224
  set B := (b:ℝ)/2^224
  have hB : |B| ≤ Y+f := by
    have := abs_add_le y (B-y)
    rw [add_sub_cancel] at this
    linarith
  have e1 : (a:ℝ)*b/2^224/2^224 = A*B := by simp only [A,B];ring
  have h1 : |(Bp.mu a b:ℝ)/2^224-A*B| ≤ 1/2^224 := by
    rw [←e1,←sub_div,abs_div,abs_of_pos hs]
    refine div_le_div_of_nonneg_right ?_ hs.le
    rw [abs_le]
    constructor <;> linarith [h.1,h.2]
  have h2 : |(A-x)*B| ≤ e*(Y+f) := by
    rw [abs_mul]
    exact mul_le_mul ha hB (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h3 : |x*(B-y)| ≤ X*f := by
    rw [abs_mul]
    exact mul_le_mul hx hb (abs_nonneg _) ((abs_nonneg _).trans hx)
  have e2 : (Bp.mu a b:ℝ)/2^224-x*y = ((Bp.mu a b:ℝ)/2^224-A*B)+(A-x)*B+x*(B-y) := by ring
  rw [e2]
  refine (abs_add_three _ _ _).trans ?_
  linarith [tiny]
theorem Ap.add {a b : ℕ} {x y e f : ℝ} (ha : Ap a x e) (hb : Ap b y f) : Ap (a+b) (x+y) (e+f) := by
  unfold Ap at *
  rw [Nat.cast_add,add_div,show (a:ℝ)/2^224+b/2^224-(x+y) = (a/2^224-x)+(b/2^224-y) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)
theorem Ap.two {a : ℕ} {x e : ℝ} (ha : Ap a x e) : Ap (a*2) (2*x) (2*e) := by
  unfold Ap at *
  rw [Nat.cast_mul,show (a:ℝ)*(2:ℕ)/2^224-2*x = 2*(a/2^224-x) by push_cast;ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ha (by norm_num)
theorem Ap.sub {a b : ℕ} {x y e f : ℝ} (ha : Ap a x e) (hb : Ap b y f) (h : y ≤ x) : Ap (a-b) (x-y) (e+f) := by
  unfold Ap at *
  rw [abs_le] at ha hb ⊢
  rcases le_total b a with hh|hh
  · rw [Nat.cast_sub hh,sub_div]
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  · rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero,zero_div]
    have : (a:ℝ)/2^224 ≤ b/2^224 := div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
theorem Ap.div {a q : ℕ} {x e : ℝ} (ha : Ap a x e) (hq : 0 < q) : Ap (a/q) (x/q) (e/q+1e-60) := by
  have hs : (0:ℝ) < 2^224 := by positivity
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h := fdiv a hq
  unfold Ap at *
  have h1 : |((a/q:ℕ):ℝ)/2^224-(a:ℝ)/2^224/q| ≤ 1/2^224 := by
    rw [div_right_comm,←sub_div,abs_div,abs_of_pos hs]
    refine div_le_div_of_nonneg_right ?_ hs.le
    rw [abs_le]
    constructor <;> linarith [h.1,h.2]
  have h2 : |(a:ℝ)/2^224/q-x/q| ≤ e/q := by
    rw [←sub_div,abs_div,abs_of_pos hq']
    exact div_le_div_of_nonneg_right ha hq'.le
  have := abs_add_le (((a/q:ℕ):ℝ)/2^224-(a:ℝ)/2^224/q) ((a:ℝ)/2^224/q-x/q)
  rw [sub_add_sub_cancel] at this
  linarith [tiny]
/-! ### Digits of the six sums -/
def fR (J : Finset ℕ) (m : ℕ) (f : ℕ → ℕ) (r : ℕ) : ℕ := (∑ j ∈ J, t2 j r*f j)/2^m
theorem vs_ext {n m : ℕ} (h : n ≤ m) (f : ℕ → ℕ) : vs n f = vs m fun r => if r < n then f r else 0 := by
  rw [vs,vs,←sum_subset (range_subset_range.mpr h) fun r _ hr => by rw [if_neg (by simpa using hr),zero_mul]]
  exact sum_congr rfl fun r hr => by rw [if_pos (mem_range.mp hr)]
theorem t2_le {c : ℝ} (hc : CC c) (j r : ℕ) : t2 j r ≤ 2^108 := by
  refine Nat.div_le_of_le_mul ((tau_lt hc j r).le.trans ?_)
  norm_num
theorem ds_eq {A : ℕ → ℕ} (hA : ∀ r < 32, A r ≤ 2^276) {d : ℕ} (hd : d ≤ 2^224) : ds (vs 32 A) (dvec 52 d one 0) = dv A d := by
  rw [ds,vs_ext (by norm_num : 32 ≤ 52),dvec_eq,dot_eq (A:=2^276) (B:=2^224) (by rw [Xb_eq];norm_num) (fun r _ => ?_) (fun r _ => dp_le hd r),shr,dv]
  · refine congrArg (·/2^108) ?_
    rw [show range 52 = range (32+20) by rfl,sum_range_add]
    rw [sum_congr rfl fun r hr => by rw [if_pos (mem_range.mp hr)],sum_eq_zero (s:=range 20) fun r _ => by rw [if_neg (by omega),zero_mul],add_zero]
  · (try dsimp only)
    split
    · next h => exact hA r h
    · exact Nat.zero_le _
theorem fR_le {c : ℝ} (hc : CC c) {J : Finset ℕ} (hJ : ∀ j ∈ J, j < 1600) (m : ℕ) {f : ℕ → ℕ} (hf : ∀ j ∈ J, f j ≤ 2^150) (r : ℕ) : fR J m f r ≤ 2^276 := by
  have hJ' : J.card ≤ 1600 := by
    have : J ⊆ range 1600 := fun j hj => mem_range.mpr (hJ j hj)
    simpa using card_le_card this
  refine (Nat.div_le_self _ _).trans ((sum_le_card_nsmul _ _ (2^108*2^150) fun j hj => Nat.mul_le_mul (t2_le hc j r) (hf j hj)).trans ?_)
  rw [smul_eq_mul]
  refine (Nat.mul_le_mul_right _ hJ').trans (by norm_num)
theorem fR_ap {c : ℝ} (hc : CC c) {J : Finset ℕ} (hJ : ∀ j ∈ J, j < 1600) {d : ℕ} (hd : (d:ℝ) ≤ 0.35*2^224) (m : ℕ) {f : ℕ → ℕ} (hf : ∀ j ∈ J, f j ≤ 2^150) {F : ℝ}
    (hF : ∀ j ∈ J, (f j:ℝ)/2^m ≤ F) (hF1 : 1 ≤ F) :
    Ap (ds (vs 32 (fR J m f)) (dvec 52 d one 0)) (∑ j ∈ J, kap c j ((d:ℝ)/2^224)*((f j:ℝ)/2^m)) (4.4e-29*F) := by
  rw [ds_eq (fun r _ => fR_le hc hJ m hf r) (small_d hd)]
  exact dv_err hc hJ hd f m hF hF1
noncomputable def SX (J : Finset ℕ) (L : ℕ → ℕ) : S6 :=
  .mk (vs 32 (fR J 0 fun _ => 1)) (vs 32 (fR J 96 L)) (vs 32 (fR J 96 fun j => L j*L j/2^96))
    (vs 32 (fR J 0 fun j => j)) (vs 32 (fR J 96 fun j => j*L j)) (vs 32 (fR J 96 fun j => j*(L j*L j/2^96)))
section
variable {c : ℝ} {J : Finset ℕ} {L : ℕ → ℕ} {d : ℕ}
theorem kap_range (hc : CC c) (j : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 0.35) : 0 ≤ kap c j δ ∧ kap c j δ ≤ 0.45 := by
  have hk0 : 0 ≤ kap c j δ := mul_nonneg (G_pos hc _).le (Real.exp_pos _).le
  refine ⟨hk0,?_⟩
  have h2 := G_mul c (j/135) δ
  have h3 := G_le hc (j/135-δ)
  rw [←h2] at h3
  have h4 := Real.add_one_le_exp (-(δ^2/2))
  have h5 : 0.9 ≤ Real.exp (-(δ^2/2)) := by nlinarith
  rw [kap] at hk0 ⊢
  nlinarith
theorem ksum (hc : CC c) (hJ : ∀ j ∈ J, j < 1600) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 0.35) {f : ℕ → ℝ} {F : ℝ} (hf : ∀ j ∈ J, 0 ≤ f j ∧ f j ≤ F) (hF : 0 ≤ F) :
    0 ≤ ∑ j ∈ J, kap c j δ*f j ∧ ∑ j ∈ J, kap c j δ*f j ≤ 720*F := by
  have hJ' : J.card ≤ 1600 := by
    have : J ⊆ range 1600 := fun j hj => mem_range.mpr (hJ j hj)
    simpa using card_le_card this
  have hJr : (J.card:ℝ) ≤ 1600 := by exact_mod_cast hJ'
  refine ⟨sum_nonneg fun j hj => mul_nonneg (kap_range hc j h0 h1).1 (hf j hj).1,?_⟩
  refine (sum_le_card_nsmul _ _ (0.45*F) fun j hj => mul_le_mul (kap_range hc j h0 h1).2 (hf j hj).2 (hf j hj).1 (by norm_num)).trans ?_
  rw [nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_right hJr (by positivity : 0 ≤ 0.45*F)
  linarith
/-- the six sums; `h j = L j/2^96` -/
theorem six (hc : CC c) (hJ : ∀ j ∈ J, j < 1600) (hd : (d:ℝ) ≤ 0.35*2^224) (hL : ∀ j ∈ J, L j ≤ 110*2^96) :
    let δ := (d:ℝ)/2^224
    let h : ℕ → ℝ := fun j => (L j:ℝ)/2^96
    let D := dvec 52 d one 0
    Ap (ds (vs 32 (fR J 0 fun _ => 1)) D) (∑ j ∈ J, kap c j δ) 4.4e-29 ∧
    Ap (ds (vs 32 (fR J 96 L)) D) (∑ j ∈ J, kap c j δ*h j) 4.84e-27 ∧
    Ap (ds (vs 32 (fR J 96 fun j => L j*L j/2^96)) D) (∑ j ∈ J, kap c j δ*h j^2) 5.5e-25 ∧
    Ap (ds (vs 32 (fR J 0 fun j => j)) D) (∑ j ∈ J, kap c j δ*j) 7.04e-26 ∧
    Ap (ds (vs 32 (fR J 96 fun j => j*L j)) D) (∑ j ∈ J, kap c j δ*(j*h j)) 7.75e-24 ∧
    Ap (ds (vs 32 (fR J 96 fun j => j*(L j*L j/2^96))) D) (∑ j ∈ J, kap c j δ*(j*h j^2)) 8.7e-22 := by
  intro δ h D
  have hδ1 : δ ≤ 0.35 := (div_le_iff₀ (by positivity)).mpr hd
  have hδ0 : 0 ≤ δ := by positivity
  have p96 : (0:ℝ) < 2^96 := by positivity
  have h1 (j) (hj : j ∈ J) : (L j:ℝ) ≤ 110*2^96 := by exact_mod_cast hL j hj
  have h2 (j) (hj : j ∈ J) : h j ≤ 110 := (div_le_iff₀ p96).mpr (h1 j hj)
  have h20 (j) : 0 ≤ h j := by positivity
  have h3 (j) (hj : j ∈ J) : (j:ℝ) ≤ 1600 := by exact_mod_cast (hJ j hj).le
  -- squares
  have q1 (j) : h j^2-1/2^96 ≤ ((L j*L j/2^96:ℕ):ℝ)/2^96 ∧ ((L j*L j/2^96:ℕ):ℝ)/2^96 ≤ h j^2 := by
    have h4 := fdiv (L j*L j) (b:=2^96) (by positivity)
    rw [castQ,Nat.cast_mul] at h4
    have e : (L j:ℝ)*L j/2^96/2^96 = h j^2 := by simp only [h];ring
    have a1 := div_le_div_of_nonneg_right h4.1 p96.le
    have a2 := div_le_div_of_nonneg_right h4.2 p96.le
    rw [sub_div,e] at a1
    rw [e] at a2
    exact ⟨a1,a2⟩
  have q2 (j) (hj : j ∈ J) : h j^2 ≤ 12100 := by have := pow_le_pow_left₀ (h20 j) (h2 j hj) 2;linarith
  have b2 (j) (hj : j ∈ J) : L j*L j/2^96 ≤ 12100*2^96 := by
    refine Nat.div_le_of_le_mul ((Nat.mul_le_mul (hL j hj) (hL j hj)).trans ?_)
    norm_num
  -- replacing the rounded squares
  have q3 {f g : ℕ → ℝ} {F : ℝ} (hF : 0 ≤ F) (hfg : ∀ j ∈ J, |f j-g j| ≤ F) : |∑ j ∈ J, kap c j δ*f j-∑ j ∈ J, kap c j δ*g j| ≤ 720*F := by
    rw [←sum_sub_distrib]
    have a1 := (ksum hc hJ hδ0 hδ1 (f:=fun j => |f j-g j|) fun j hj => ⟨abs_nonneg _,hfg j hj⟩) hF
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) a1.2)
    refine sum_congr rfl fun j _ => ?_
    rw [←mul_sub,abs_mul,abs_of_nonneg (kap_range hc j hδ0 hδ1).1]
  have fix {n : ℕ} {f g : ℕ → ℝ} {F e E : ℝ} (hF : 0 ≤ F) (hfg : ∀ j ∈ J, |f j-g j| ≤ F) (ha : Ap n (∑ j ∈ J, kap c j δ*f j) e) (hE : e+720*F ≤ E) :
      Ap n (∑ j ∈ J, kap c j δ*g j) E := by
    have := q3 hF hfg
    unfold Ap at *
    have h5 := abs_add_le ((n:ℝ)/2^224-∑ j ∈ J, kap c j δ*f j) (∑ j ∈ J, kap c j δ*f j-∑ j ∈ J, kap c j δ*g j)
    rw [sub_add_sub_cancel] at h5
    linarith
  have zer {f g : ℕ → ℝ} (h : ∀ j ∈ J, f j = g j) : ∀ j ∈ J, |f j-g j| ≤ 0 := fun j hj => by rw [h j hj,sub_self,abs_zero]
  have pw {n : ℕ} (hn : n ≤ 1600*(12100*2^96)) : n ≤ 2^150 := hn.trans (by norm_num)
  have t0 (j) (hj : j ∈ J) (g : ℕ) : j*g ≤ 1600*g := Nat.mul_le_mul_right _ (hJ j hj).le
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have := fR_ap hc hJ hd 0 (f:=fun _ => 1) (fun j _ => by norm_num) (F:=1) (fun j _ => by norm_num) le_rfl
    rw [show ∑ j ∈ J, kap c j δ = ∑ j ∈ J, kap c j δ*1 from sum_congr rfl fun j _ => (mul_one _).symm]
    exact fix le_rfl (zer fun j _ => by norm_num) this (by norm_num)
  · have := fR_ap hc hJ hd 96 (f:=L) (fun j hj => pw ((hL j hj).trans (by norm_num))) (F:=110) h2 (by norm_num)
    exact fix le_rfl (zer fun j _ => rfl) this (by norm_num)
  · have := fR_ap hc hJ hd 96 (f:=fun j => L j*L j/2^96) (fun j hj => pw ((b2 j hj).trans (by norm_num))) (F:=12100) (fun j hj => (q1 j).2.trans (q2 j hj)) (by norm_num)
    refine fix (F:=1/2^96) (by positivity) (fun j hj => ?_) this (by norm_num)
    rw [abs_le]
    constructor <;> linarith [(q1 j).1,(q1 j).2,(by positivity : (0:ℝ) ≤ 1/2^96)]
  · have := fR_ap hc hJ hd 0 (f:=fun j => j) (fun j hj => pw ((hJ j hj).le.trans (by norm_num))) (F:=1600) (fun j hj => by rw [pow_zero,div_one];exact h3 j hj) (by norm_num)
    exact fix le_rfl (zer fun j _ => by rw [pow_zero,div_one]) this (by norm_num)
  · have := fR_ap hc hJ hd 96 (f:=fun j => j*L j) (fun j hj => pw ((Nat.mul_le_mul (hJ j hj).le (hL j hj)).trans (by norm_num))) (F:=1600*110) (fun j hj => by
      rw [Nat.cast_mul,mul_div_assoc]
      exact mul_le_mul (h3 j hj) (h2 j hj) (h20 j) (by norm_num)) (by norm_num)
    exact fix le_rfl (zer fun j _ => by rw [Nat.cast_mul,mul_div_assoc]) this (by norm_num)
  · have := fR_ap hc hJ hd 96 (f:=fun j => j*(L j*L j/2^96)) (fun j hj => pw (Nat.mul_le_mul (hJ j hj).le (b2 j hj))) (F:=1600*12100) (fun j hj => by
      rw [Nat.cast_mul,mul_div_assoc]
      exact mul_le_mul (h3 j hj) ((q1 j).2.trans (q2 j hj)) (by positivity) (by norm_num)) (by norm_num)
    refine fix (F:=1600*(1/2^96)) (by positivity) (fun j hj => ?_) this (by norm_num)
    rw [Nat.cast_mul,mul_div_assoc,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg j)]
    refine mul_le_mul (h3 j hj) ?_ (abs_nonneg _) (by norm_num)
    rw [abs_le]
    constructor <;> linarith [(q1 j).1,(q1 j).2,(by positivity : (0:ℝ) ≤ 1/2^96)]
/-- the exponential factor -/
theorem bex_ap (hd : (d:ℝ) ≤ 0.35*2^224) : Ap (bex (dvec 52 d one 0)) (Real.exp (-(((d:ℝ)/2^224)^2/2))) 1e-54 := by
  have hs : (0:ℝ) < 2^224 := by positivity
  have h := bex_err hd
  have h3 : Real.exp (-(((d:ℝ)/2^224)^2/2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  set b := Real.exp (-(((d:ℝ)/2^224)^2/2))
  have e : (bex (dvec 52 d one 0):ℝ)/2^224-b = ((bex (dvec 52 d one 0):ℝ)-b*2^224)/2^224 := by
    rw [sub_div,mul_div_cancel_right₀ _ hs.ne']
  rw [Ap,e,abs_div,abs_of_pos hs,div_le_iff₀ hs]
  refine h.trans ?_
  have := mul_le_mul_of_nonneg_right h3 hs.le
  linarith
/-- term of the slope row (doubled) and of the cost row; `v = y-u`, `w = u-h` -/
noncomputable def f1 (w v : ℝ) : ℝ := 2*w+w^2*v
set_option maxHeartbeats 2000000 in
theorem side_val (hc : CC c) (hJ : ∀ j ∈ J, j < 1600) (hd : (d:ℝ) ≤ 0.35*2^224) (hL : ∀ j ∈ J, L j ≤ 110*2^96) {U : ℕ} (hU : (U:ℝ) ≤ 110*2^224) (r : Bool) :
    ∃ p n z : ℕ, (∀ k, side r (SX J L) U d (dvec 52 d one 0) k = k p n z) ∧
      |(p:ℝ)/2^224-n/2^224-∑ j ∈ J, G c (j/135-d/2^224)*f1 ((U:ℝ)/2^224-L j/2^96) ((if r then 1 else -1)*(j/135-d/2^224))| ≤ 2.7e-23 ∧
      |(z:ℝ)/2^224-∑ j ∈ J, G c (j/135-d/2^224)*((U:ℝ)/2^224-L j/2^96)^2| ≤ 2.2e-24 := by
  have hs : (0:ℝ) < 2^224 := by positivity
  obtain ⟨A0,A1,A2,B0,B1,B2⟩ := six hc hJ hd hL
  set δ := (d:ℝ)/2^224 with hδ
  set D := dvec 52 d one 0 with hD
  set h : ℕ → ℝ := fun j => (L j:ℝ)/2^96 with hh
  set ν := (U:ℝ)/2^224 with hν
  have hδ1 : δ ≤ 0.35 := (div_le_iff₀ (by positivity)).mpr hd
  have hδ0 : 0 ≤ δ := by positivity
  have hν1 : ν ≤ 110 := (div_le_iff₀ hs).mpr hU
  have hν0 : 0 ≤ ν := by positivity
  have h2 (j) (hj : j ∈ J) : h j ≤ 110 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hL j hj)
  have h20 (j) : 0 ≤ h j := by positivity
  have h3 (j) (hj : j ∈ J) : (j:ℝ) ≤ 1600 := by exact_mod_cast (hJ j hj).le
  have kk {f : ℕ → ℝ} {F : ℝ} (hf : ∀ j ∈ J, 0 ≤ f j ∧ f j ≤ F) (hF : 0 ≤ F) := ksum hc hJ hδ0 hδ1 hf hF
  have n0 := kk (f:=fun _ => 1) (F:=1) (fun j _ => ⟨by norm_num,le_rfl⟩) (by norm_num)
  have n1 := kk (f:=h) (F:=110) (fun j hj => ⟨h20 j,h2 j hj⟩) (by norm_num)
  have n3 := kk (f:=fun j => (j:ℝ)) (F:=1600) (fun j hj => ⟨Nat.cast_nonneg j,h3 j hj⟩) (by norm_num)
  have n4 := kk (f:=fun j => (j:ℝ)*h j) (F:=1600*110) (fun j hj => ⟨mul_nonneg (Nat.cast_nonneg j) (h20 j),mul_le_mul (h3 j hj) (h2 j hj) (h20 j) (by norm_num)⟩) (by norm_num)
  have dif (j) (hj : j ∈ J) : (ν-h j)^2 ≤ 12100 := by
    have a := h2 j hj
    have b := h20 j
    nlinarith
  have nq := kk (f:=fun j => (ν-h j)^2) (F:=12100) (fun j hj => ⟨sq_nonneg _,dif j hj⟩) (by norm_num)
  have nj := kk (f:=fun j => (j:ℝ)*(ν-h j)^2) (F:=1600*12100) (fun j hj => ⟨mul_nonneg (Nat.cast_nonneg j) (sq_nonneg _),mul_le_mul (h3 j hj) (dif j hj) (sq_nonneg _) (by norm_num)⟩) (by norm_num)
  simp only [mul_one] at n0
  set S0 := ∑ j ∈ J, kap c j δ
  set S1 := ∑ j ∈ J, kap c j δ*h j with hS1
  set S2 := ∑ j ∈ J, kap c j δ*h j^2 with hS2
  set M0 := ∑ j ∈ J, kap c j δ*j
  set M1 := ∑ j ∈ J, kap c j δ*(j*h j) with hM1
  set M2 := ∑ j ∈ J, kap c j δ*(j*h j^2) with hM2
  have eq : ν*ν*S0+S2-2*(ν*S1) = ∑ j ∈ J, kap c j δ*(ν-h j)^2 := by
    simp only [S0,S1,S2,mul_sum]
    rw [←sum_add_distrib,←sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have ej : ν*ν*M0+M2-2*(ν*M1) = ∑ j ∈ J, kap c j δ*(j*(ν-h j)^2) := by
    simp only [M0,M1,M2,mul_sum]
    rw [←sum_add_distrib,←sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  set SQ := ∑ j ∈ J, kap c j δ*(ν-h j)^2 with hSQ
  set SJ := ∑ j ∈ J, kap c j δ*(j*(ν-h j)^2) with hSJ
  have aU : Ap U ν 0 := by rw [Ap,←hν,sub_self,abs_zero]
  have ad : Ap d δ 0 := by rw [Ap,←hδ,sub_self,abs_zero]
  have ab := bex_ap hd
  rw [←hδ,←hD] at ab
  set b := Real.exp (-(δ^2/2)) with hb
  have hb0 : |b| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have aν : |ν| ≤ 110 := by rwa [abs_of_nonneg hν0]
  have aUU := (aU.mu aU aν aν).mono (f:=1e-60) (by norm_num)
  have aνν : |ν*ν| ≤ 12100 := by rw [abs_of_nonneg (by positivity)];nlinarith
  have ab0 {x X : ℝ} (hx : 0 ≤ x ∧ x ≤ X) : |x| ≤ X := by rw [abs_of_nonneg hx.1];exact hx.2
  have asq := ((((aUU.mu A0 aνν (ab0 n0)).add A2).sub (aU.mu A1 aν (ab0 n1)).two (by linarith [nq.1])).mono (f:=2.16e-24) (by norm_num))
  have asj := ((((aUU.mu B0 aνν (ab0 n3)).add B2).sub (aU.mu B1 aν (ab0 n4)).two (by linarith [nj.1])).mono (f:=3.44e-21) (by norm_num)).div (q:=135) (by norm_num) |>.mono (f:=2.55e-23) (by norm_num)
  rw [eq] at asq
  rw [ej] at asj
  have aU0 := (aU.mu A0 aν (ab0 n0)).two.mono (f:=9.7e-27) (by norm_num)
  have aA1 := A1.two.mono (f:=9.7e-27) (by norm_num)
  have aδ : |δ| ≤ 0.35 := by rwa [abs_of_nonneg hδ0]
  have ads := (ad.mu asq aδ (ab0 nq)).mono (f:=7.6e-25) (by norm_num)
  have nU0 : 0 ≤ 2*(ν*S0) ∧ 2*(ν*S0) ≤ 158400 := ⟨by have := n0.1;positivity,by nlinarith [n0.1,n0.2]⟩
  have nds : 0 ≤ δ*SQ ∧ δ*SQ ≤ 0.35*(720*12100) := ⟨mul_nonneg hδ0 nq.1,mul_le_mul hδ1 nq.2 nq.1 (by norm_num)⟩
  have nsj : 0 ≤ SJ/135 ∧ SJ/135 ≤ 720*(1600*12100)/135 := ⟨div_nonneg nj.1 (by norm_num),div_le_div_of_nonneg_right nj.2 (by norm_num)⟩
  have az := (ab.mu asq hb0 (ab0 nq)).mono (f:=2.17e-24) (by norm_num)
  have gk (f : ℕ → ℝ) : b*(∑ j ∈ J, kap c j δ*f j) = ∑ j ∈ J, G c (j/135-δ)*f j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [←mul_assoc,kap,hb,G_mul]
  have hz : |((Bp.mu (bex D) (Bp.mu (Bp.mu U U) (ds (vs 32 (fR J 0 fun _ => 1)) D)+ds (vs 32 (fR J 96 fun j => L j*L j/2^96)) D-Bp.mu U (ds (vs 32 (fR J 96 L)) D)*2):ℕ):ℝ)/2^224-
      ∑ j ∈ J, G c (j/135-δ)*(ν-h j)^2| ≤ 2.2e-24 := by
    rw [←gk fun j => (ν-h j)^2]
    exact le_trans az (by norm_num)
  have fin {p n : ℕ} {x y e f : ℝ} (hp : Ap p x e) (hn : Ap n y f) (h : e+f ≤ 2.7e-23) : |(p:ℝ)/2^224-n/2^224-(x-y)| ≤ 2.7e-23 := by
    unfold Ap at *
    rw [abs_le] at hp hn ⊢
    constructor <;> linarith [hp.1,hp.2,hn.1,hn.2]
  cases r with
  | true =>
    have ap := (ab.mu (aU0.add asj) hb0 (ab0 (X:=158400+720*(1600*12100)/135) ⟨add_nonneg nU0.1 nsj.1,add_le_add nU0.2 nsj.2⟩)).mono (f:=2.56e-23) (by norm_num)
    have an := (ab.mu (aA1.add ads) hb0 (ab0 (X:=158400+0.35*(720*12100)) ⟨add_nonneg (by linarith [n1.1]) nds.1,add_le_add (by linarith [n1.2]) nds.2⟩)).mono (f:=8e-25) (by norm_num)
    refine ⟨_,_,_,fun k => rfl,?_,hz⟩
    refine le_trans (le_of_eq ?_) (fin ap an (by norm_num))
    congr 2
    have e : b*(2*(ν*S0)+SJ/135)-b*(2*S1+δ*SQ) = b*∑ j ∈ J, kap c j δ*f1 (ν-h j) (1*(j/135-δ)) := by
      rw [←mul_sub]
      congr 1
      simp only [S0,S1,SJ,SQ,mul_sum,sum_div]
      rw [←sum_add_distrib,←sum_add_distrib,←sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [f1];ring
    rw [if_pos rfl]
    exact ((gk _).symm.trans e.symm)
  | false =>
    have ap := (ab.mu (aU0.add ads) hb0 (ab0 (X:=158400+0.35*(720*12100)) ⟨add_nonneg nU0.1 nds.1,add_le_add nU0.2 nds.2⟩)).mono (f:=8e-25) (by norm_num)
    have an := (ab.mu (aA1.add asj) hb0 (ab0 (X:=158400+720*(1600*12100)/135) ⟨add_nonneg (by linarith [n1.1]) nsj.1,add_le_add (by linarith [n1.2]) nsj.2⟩)).mono (f:=2.56e-23) (by norm_num)
    refine ⟨_,_,_,fun k => rfl,?_,hz⟩
    refine le_trans (le_of_eq ?_) (fin ap an (by norm_num))
    congr 2
    have e : b*(2*(ν*S0)+δ*SQ)-b*(2*S1+SJ/135) = b*∑ j ∈ J, kap c j δ*f1 (ν-h j) (-1*(j/135-δ)) := by
      rw [←mul_sub]
      congr 1
      simp only [S0,S1,SJ,SQ,mul_sum,sum_div]
      rw [←sum_add_distrib,←sum_add_distrib,←sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [f1];ring
    rw [if_neg (by decide)]
    exact ((gk _).symm.trans e.symm)
end
end Bp
