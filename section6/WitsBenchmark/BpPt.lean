/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpKer

@[expose] public section

/-! Powers, exponentials and weights of a node. Errors in units of `2^-224`. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
theorem mu_eq (a b : ℕ) : mu a b = a*b/2^224 := Nat.shiftRight_eq_div_pow _ _
theorem mu_err {a b : ℕ} {x y e f X Y : ℝ} (ha : |(a:ℝ)-x*2^224| ≤ e) (hb : |(b:ℝ)-y*2^224| ≤ f)
    (hx : |x| ≤ X) (hY : (b:ℝ) ≤ Y*2^224) : |(mu a b:ℝ)-x*y*2^224| ≤ e*Y+X*f+1 := by
  have h := mul_floor (Q:=2^224) (by positivity) (a:=a) (b:=b) (x:=x) (y:=y) (e:=e) (f:=f) (X:=X) (Y:=Y) (by rwa [castQ]) (by rwa [castQ]) hx (by rwa [castQ])
  rwa [castQ,←mu_eq] at h
theorem one_eq : one = 2^224 := by decide +kernel
theorem one_real : (one:ℝ) = 2^224 := by rw [one_eq,castQ]
noncomputable def dp (d : ℕ) : ℕ → ℕ | 0 => one | r+1 => mu (dp d r) d
theorem dvec_succ (n d p a : ℕ) : dvec (n+1) d p a = dvec n d (mu p d) (Nat.add (Nat.shiftLeft a (nat_lit 512)) p) := rfl
theorem dvec_gen (d n m a : ℕ) : dvec n d (dp d m) a = a*Xb^n+vs n fun r => dp d (m+(n-1-r)) := by
  induction n generalizing m a with
  | zero => simp [vs];rfl
  | succ n ih =>
    have h : mu (dp d m) d = dp d (m+1) := rfl
    rw [dvec_succ,h,ih,vs_last,shX,addE,pow_succ]
    have e : vs n (fun r => dp d (m+1+(n-1-r))) = vs n fun r => dp d (m+(n+1-1-r)) :=
      vs_congr fun r hr => by rw [show m+1+(n-1-r) = m+(n+1-1-r) by omega]
    rw [e,show n+1-1-n = 0 by omega,add_zero]
    ring
theorem dvec_eq (d : ℕ) : dvec 52 d one 0 = vs 52 fun r => dp d (51-r) := by
  have h := dvec_gen d 52 0 0
  rw [zero_mul,zero_add] at h
  refine h.trans (vs_congr fun r _ => by rw [zero_add])
theorem dp_err {d : ℕ} (hd : d ≤ 2^224) (r : ℕ) :
    ((d:ℝ)/2^224)^r*2^224-r ≤ dp d r ∧ (dp d r:ℝ) ≤ ((d:ℝ)/2^224)^r*2^224 := by
  have h0 : (0:ℝ) ≤ (d:ℝ)/2^224 := by positivity
  have h1 : (d:ℝ)/2^224 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hd
  induction r with
  | zero => rw [dp,one_real];simp
  | succ r ih =>
    have h := fdiv (dp d r*d) (b:=2^224) (by positivity)
    rw [castQ,Nat.cast_mul,mul_div_assoc] at h
    rw [dp,mu_eq,pow_succ]
    have a1 := mul_le_mul_of_nonneg_right ih.1 h0
    have a2 := mul_le_mul_of_nonneg_right ih.2 h0
    have a3 : (r:ℝ)*((d:ℝ)/2^224) ≤ r := mul_le_of_le_one_right (Nat.cast_nonneg _) h1
    constructor
    · refine le_trans ?_ h.1
      push_cast
      linarith
    · refine h.2.trans (a2.trans (le_of_eq (by ring)))
theorem dp_le {d : ℕ} (hd : d ≤ 2^224) (r : ℕ) : dp d r ≤ 2^224 := by
  have h := (dp_err hd r).2
  have h1 : (d:ℝ)/2^224 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hd
  have h2 : ((d:ℝ)/2^224)^r ≤ 1 := pow_le_one₀ (by positivity) h1
  have : (dp d r:ℝ) ≤ 2^224 := h.trans (mul_le_of_le_one_left (by positivity) h2)
  exact_mod_cast this
/-! ### `exp (-d²/2)` -/
def cpd (r : ℕ) : ℕ := if r%4 = 0 then 2^224/(2^(r/2)*(r/2).factorial) else 0
def cmd (r : ℕ) : ℕ := if r%4 = 2 then 2^224/(2^(r/2)*(r/2).factorial) else 0
theorem Cp_eq : Cp = vs 52 cpd := by decide +kernel
theorem Cm_eq : Cm = vs 52 cmd := by decide +kernel
noncomputable def ce (r : ℕ) : ℝ := if r%4 = 0 then 1/(2^(r/2)*(r/2).factorial) else if r%4 = 2 then -(1/(2^(r/2)*(r/2).factorial)) else 0
theorem ce_sum (x : ℝ) : ∑ r ∈ range 52, ce r*x^r = ∑ m ∈ range 26, (-(x^2/2))^m/m.factorial := by
  rw [show range 52 = range (26*2) by rfl]
  have h : ∀ n, ∑ r ∈ range (n*2), ce r*x^r = ∑ m ∈ range n, (-(x^2/2))^m/m.factorial := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (n+1)*2 = n*2+1+1 by ring,sum_range_succ,sum_range_succ,ih,sum_range_succ,add_assoc]
      congr 1
      have h1 : ce (n*2+1) = 0 := by rw [ce,if_neg (by omega),if_neg (by omega)]
      rw [h1,zero_mul,add_zero,ce,Nat.mul_div_cancel _ (by norm_num : 0 < 2),neg_pow,div_pow,←pow_mul,mul_comm n 2]
      have hf : (n.factorial:ℝ) ≠ 0 := by positivity
      rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
      · rw [if_pos (by omega),Even.neg_one_pow ⟨k,hk⟩]
        field_simp
      · rw [if_neg (by omega),if_pos (by omega),Odd.neg_one_pow ⟨k,hk⟩]
        field_simp
  exact h 26
theorem ce_dig (r : ℕ) : |((cpd r:ℝ)-cmd r)-ce r*2^224| ≤ 1 ∧ |ce r| ≤ 1 := by
  have hb : 0 < 2^(r/2)*(r/2).factorial := by positivity
  have hb1 : (1:ℝ) ≤ 2^(r/2)*(r/2).factorial := by exact_mod_cast hb
  have h := fdiv (2^224) hb
  rw [castQ] at h
  push_cast at h
  have k : 1/((2:ℝ)^(r/2)*(r/2).factorial)*2^224 = 2^224/(2^(r/2)*(r/2).factorial) := by ring
  have k1 : |1/((2:ℝ)^(r/2)*(r/2).factorial)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr hb1
  unfold cpd cmd ce
  by_cases h0 : r%4 = 0
  · rw [if_pos h0,if_neg (by omega),if_pos h0]
    refine ⟨?_,k1⟩
    rw [k,abs_le]
    push_cast
    constructor <;> linarith [h.1,h.2]
  · by_cases h2 : r%4 = 2
    · rw [if_neg h0,if_pos h2,if_neg h0,if_pos h2,abs_neg]
      refine ⟨?_,k1⟩
      rw [neg_mul,k,abs_le]
      push_cast
      constructor <;> linarith [h.1,h.2]
    · rw [if_neg h0,if_neg h2,if_neg h0,if_neg h2]
      norm_num
theorem sub_err {a b : ℕ} {x y e f : ℝ} (ha : |(a:ℝ)-x| ≤ e) (hb : |(b:ℝ)-y| ≤ f) (h : y ≤ x) : |((a-b:ℕ):ℝ)-(x-y)| ≤ e+f := by
  rw [abs_le] at ha hb ⊢
  rcases le_total b a with hh|hh
  · rw [Nat.cast_sub hh]
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  · rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero]
    have : (a:ℝ) ≤ b := by exact_mod_cast hh
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
/-- a sum of digits times powers -/
theorem dig_sum (n : ℕ) (a : ℕ → ℝ) (c : ℕ → ℝ) {d : ℕ} (hd : d ≤ 2^224) (hc : ∀ r < n, |c r| ≤ 2^224) (ha : ∀ r < n, |a r-c r| ≤ 1) :
    |(∑ r ∈ range n, a r*dp d r)/2^224-∑ r ∈ range n, c r*((d:ℝ)/2^224)^r| ≤ (n:ℝ)*((n:ℝ)+1) := by
  rw [sum_div,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ r ∈ range n, |a r*dp d r/2^224-c r*((d:ℝ)/2^224)^r| ≤ (n:ℝ)+1 := by
    intro r hr
    have hr' := mem_range.mp hr
    have h := dp_err hd r
    have hl : (dp d r:ℝ) ≤ 2^224 := by exact_mod_cast dp_le hd r
    have hrn : (r:ℝ) ≤ n := by exact_mod_cast hr'.le
    have e : a r*dp d r/2^224-c r*((d:ℝ)/2^224)^r = (a r-c r)*(dp d r/2^224)+c r/2^224*(dp d r-((d:ℝ)/2^224)^r*2^224) := by
      field_simp
      (try ring)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (dp d r:ℝ)/2^224),abs_div (c r),abs_of_pos (by positivity : (0:ℝ) < 2^224)]
    have h1 : |a r-c r| * ((dp d r:ℝ)/2^224) ≤ 1*1 := mul_le_mul (ha r hr') ((div_le_one (by positivity)).mpr hl) (by positivity) (by norm_num)
    have h2 : |c r|/2^224 * |(dp d r:ℝ)-((d:ℝ)/2^224)^r*2^224| ≤ 1*r := by
      refine mul_le_mul ((div_le_one (by positivity)).mpr (hc r hr')) ?_ (abs_nonneg _) (by norm_num)
      rw [abs_le]
      constructor <;> linarith [h.1,h.2,Nat.cast_nonneg (α:=ℝ) r]
    linarith
  refine (sum_le_sum this).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
theorem bex_err {d : ℕ} (hd : (d:ℝ) ≤ 0.35*2^224) : |(bex (dvec 52 d one 0):ℝ)-Real.exp (-(((d:ℝ)/2^224)^2/2))*2^224| ≤
    1e-55*(Real.exp (-(((d:ℝ)/2^224)^2/2))*2^224)+5600 := by
  have hdn : d ≤ 2^224 := by
    have : (d:ℝ) ≤ 2^224 := hd.trans (by norm_num)
    exact_mod_cast this
  set x := (d:ℝ)/2^224 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 0.35 := (div_le_iff₀ (by positivity)).mpr hd
  have hAB : 2712*2^224*2^224 < Xb := by unfold Xb;norm_num
  have cl (r : ℕ) (_ : r < 52) : cpd r ≤ 2^224 := by
    unfold cpd
    split
    exacts [Nat.div_le_self _ _,Nat.zero_le _]
  have cl' (r : ℕ) (_ : r < 52) : cmd r ≤ 2^224 := by
    unfold cmd
    split
    exacts [Nat.div_le_self _ _,Nat.zero_le _]
  have e1 : bex (dvec 52 d one 0) = ((∑ r ∈ range 52, cpd r*dp d r)-∑ r ∈ range 52, cmd r*dp d r)/2^224 := by
    rw [bex,Cp_eq,Cm_eq,dvec_eq,dot_eq hAB cl fun r _ => dp_le hdn r,dot_eq hAB cl' fun r _ => dp_le hdn r,shr,subE]
  have hs := dig_sum 52 (fun r => (cpd r:ℝ)-cmd r) (fun r => ce r*2^224) hdn (fun r _ => by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^224)]
    exact mul_le_of_le_one_left (by positivity) (ce_dig r).2) (fun r _ => (ce_dig r).1)
  rw [←hx] at hs
  have e2 : ∑ r ∈ range 52, ce r*2^224*x^r = (∑ m ∈ range 26, (-(x^2/2))^m/m.factorial)*2^224 := by
    rw [←ce_sum,sum_mul]
    exact sum_congr rfl fun r _ => by ring
  have hy : x^2/2 ≤ 0.0613 := by nlinarith
  have hy0 : 0 ≤ x^2/2 := by positivity
  have hb := Real.exp_bound (x:=-(x^2/2)) (by rw [abs_neg,abs_of_nonneg hy0];linarith) (n:=26) (by norm_num)
  rw [abs_neg,abs_of_nonneg hy0] at hb
  have hb2 : (x^2/2)^26*((26:ℕ).succ/((26:ℕ).factorial*(26:ℕ)):ℝ) ≤ 5e-56 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy0 hy 26) (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have hE : 0.5 ≤ Real.exp (-(x^2/2)) := by linarith [Real.add_one_le_exp (-(x^2/2))]
  rw [e2] at hs
  have e3 : ∑ r ∈ range 52, ((cpd r:ℝ)-cmd r)*dp d r = ((∑ r ∈ range 52, cpd r*dp d r:ℕ):ℝ)-((∑ r ∈ range 52, cmd r*dp d r:ℕ):ℝ) := by
    push_cast
    rw [←sum_sub_distrib]
    exact sum_congr rfl fun r _ => by ring
  rw [e3] at hs
  set A := ∑ r ∈ range 52, cpd r*dp d r
  set B := ∑ r ∈ range 52, cmd r*dp d r
  set T := ∑ m ∈ range 26, (-(x^2/2))^m/m.factorial
  set Y := Real.exp (-(x^2/2))
  clear_value A B T Y   -- norm_num looks into the values of `set` variables in 4.36
  have hbb := abs_le.mp (hb.trans hb2)
  have hss := abs_le.mp hs
  norm_num at hss
  have hBA : B ≤ A := by
    by_contra hn
    push_neg at hn
    have : (A:ℝ) < B := by exact_mod_cast hn
    have h1 : ((A:ℝ)-B)/2^224 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    norm_num at h1
    linarith [hss.1]
  have hf := fdiv (A-B) (b:=2^224) (by positivity)
  rw [castQ,Nat.cast_sub hBA] at hf
  rw [e1,abs_le]
  norm_num at hf ⊢
  constructor <;> linarith [hss.1,hss.2,hbb.1,hbb.2,hf.1,hf.2]
/-! ### `exp (-a)` -/
noncomputable def ho (b : ℕ) : ℕ → ℕ | 0 => one | m+1 => one-mu (ho b m) b/(40-m)
noncomputable def sqs (h : ℕ) : ℕ → ℕ | 0 => h | m+1 => mu (sqs h m) (sqs h m)
theorem expo_eq (a : ℕ) : expo a = sqs (ho (a/2^8) 40) 8 := by
  have h1 (b : ℕ) : ∀ m, Nat.rec (motive := fun _ => ℕ) one (fun m ih => Nat.sub one (Nat.div (mu ih b) (Nat.sub (nat_lit 40) m))) m = ho b m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => change Nat.sub one (Nat.div (mu _ b) _) = _;rw [ih];rfl
  have h2 (h : ℕ) : ∀ m, Nat.rec (motive := fun _ => ℕ) h (fun _ ih => mu ih ih) m = sqs h m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => change mu _ _ = _;rw [ih];rfl
  refine (h2 _ 8).trans (congrArg (sqs · 8) ?_)
  exact (h1 _ 40).trans (by rw [shr])
theorem ho_le (b m : ℕ) : ho b m ≤ 2^224 := by
  cases m with
  | zero => exact one_eq.le
  | succ m => exact (Nat.sub_le _ _).trans one_eq.le
theorem ho_err {b : ℕ} (hb : (b:ℝ) ≤ 0.2*2^224) (m : ℕ) (hm : m ≤ 40) : |(ho b m:ℝ)-Ex (-((b:ℝ)/2^224)) (40-m) (m+1)*2^224| ≤ 3 := by
  induction m with
  | zero => rw [ho,one_real];norm_num [Ex]
  | succ m ih =>
    have ih := ih (by omega)
    set x := Ex (-((b:ℝ)/2^224)) (40-m) (m+1)
    have hbb : |(b:ℝ)-(b:ℝ)/2^224*2^224| ≤ 0 := by
      rw [div_mul_cancel₀ _ (by positivity),sub_self,abs_zero]
    have h1 := mu_err ih hbb le_rfl hb
    have hk : 0 < 40-m := by omega
    have h2 := fdiv (mu (ho b m) b) hk
    have hk1 : (1:ℝ) ≤ ((40-m:ℕ):ℝ) := by exact_mod_cast hk
    have e : Ex (-((b:ℝ)/2^224)) (40-(m+1)) (m+1+1) = 1-x*((b:ℝ)/2^224)/((40-m:ℕ):ℝ) := by
      rw [Ex,show 40-(m+1)+1 = 40-m by omega]
      have : (((40-(m+1):ℕ):ℝ)+1) = ((40-m:ℕ):ℝ) := by
        rw [show 40-m = 40-(m+1)+1 by omega]
        push_cast
        ring
      rw [this]
      ring
    have h3 : mu (ho b m) b/(40-m) ≤ one := by
      refine (Nat.div_le_self _ _).trans ?_
      rw [mu_eq,one_eq]
      refine Nat.div_le_of_le_mul (Nat.mul_le_mul (ho_le b m) ?_)
      have : (b:ℝ) ≤ 2^224 := hb.trans (by norm_num)
      exact_mod_cast this
    rw [ho,Nat.cast_sub h3,one_real,e]
    have h4 : |(mu (ho b m) b:ℝ)/((40-m:ℕ):ℝ)-x*((b:ℝ)/2^224)*2^224/((40-m:ℕ):ℝ)| ≤ 1.6 := by
      rw [←sub_div,abs_div,abs_of_pos (by linarith : (0:ℝ) < ((40-m:ℕ):ℝ))]
      exact (div_le_self (abs_nonneg _) hk1).trans (h1.trans (by norm_num))
    rw [abs_le] at h4 ⊢
    have e5 : (1-x*((b:ℝ)/2^224)/((40-m:ℕ):ℝ))*2^224 = 2^224-x*((b:ℝ)/2^224)*2^224/((40-m:ℕ):ℝ) := by ring
    rw [e5]
    constructor <;> linarith [h4.1,h4.2,h2.1,h2.2]
theorem sqs_err {h : ℕ} {x : ℝ} {n : ℕ} (hh : h ≤ 2^224) (hx : 0 ≤ x) (he : |(h:ℝ)-Real.exp (-x)*2^224| ≤ (n:ℝ)) (m : ℕ) :
    sqs h m ≤ 2^224 ∧ |(sqs h m:ℝ)-Real.exp (-(x*2^m))*2^224| ≤ ((n:ℝ)+1)*2^m-1 := by
  induction m with
  | zero => exact ⟨hh,by simpa [sqs] using he⟩
  | succ m ih =>
    obtain ⟨h1,h2⟩ := ih
    have h3 : (sqs h m:ℝ) ≤ 1*2^224 := by rw [one_mul];exact_mod_cast h1
    refine ⟨?_,?_⟩
    · rw [sqs,mu_eq]
      exact Nat.div_le_of_le_mul (Nat.mul_le_mul h1 h1)
    · have h4 := mu_err h2 h2 (X:=1) (by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by have : 0 ≤ x*2^m := by positivity
                                          linarith)) h3
      rw [←Real.exp_add,show -(x*2^m)+-(x*2^m) = -(x*2^(m+1)) by ring] at h4
      refine h4.trans (le_of_eq (by ring))
theorem expo_err {a : ℕ} {z e : ℝ} (hz : 0 ≤ z) (ha : |(a:ℝ)-z*2^224| ≤ e) (hb : (a:ℝ) ≤ 51*2^224) :
    expo a ≤ 2^224 ∧ |(expo a:ℝ)-Real.exp (-z)*2^224| ≤ e+1600 := by
  have hf := fdiv a (b:=2^8) (by norm_num)
  set b := a/2^8
  norm_num at hf
  have hb' : (b:ℝ) ≤ 0.2*2^224 := by linarith [hf.2]
  have h1 := ho_err hb' 40 le_rfl
  rw [Nat.sub_self,Ex_zero] at h1
  have hx0 : 0 ≤ (b:ℝ)/2^224 := by positivity
  have hx1 : (b:ℝ)/2^224 ≤ 0.2 := (div_le_iff₀ (by positivity)).mpr hb'
  have h2 := Real.exp_bound (x:=-((b:ℝ)/2^224)) (by rw [abs_neg,abs_of_nonneg hx0];linarith) (n:=41) (by norm_num)
  rw [abs_neg,abs_of_nonneg hx0] at h2
  have h3 : ((b:ℝ)/2^224)^41*((41:ℕ).succ/((41:ℕ).factorial*(41:ℕ)):ℝ) ≤ 1/2^224 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx1 41) (by positivity)).trans ?_
    norm_num [Nat.factorial]
  have h4 : |(ho b 40:ℝ)-Real.exp (-((b:ℝ)/2^224))*2^224| ≤ ((4:ℕ):ℝ) := by
    have h5 := abs_le.mp (h2.trans h3)
    have h6 := mul_le_mul_of_nonneg_right h5.1 (by positivity : (0:ℝ) ≤ 2^224)
    have h7 := mul_le_mul_of_nonneg_right h5.2 (by positivity : (0:ℝ) ≤ 2^224)
    have e1 : 1/(2:ℝ)^224*2^224 = 1 := by rw [div_mul_cancel₀ _ (by positivity)]
    have e2 : -(1/(2:ℝ)^224)*2^224 = -1 := by rw [neg_mul,e1]
    rw [e1] at h7
    rw [e2] at h6
    rw [abs_le] at h1 ⊢
    push_cast
    constructor <;> linarith [h1.1,h1.2]
  obtain ⟨k1,k2⟩ := sqs_err (ho_le b 40) hx0 h4 8
  rw [expo_eq]
  refine ⟨k1,?_⟩
  have h8 : |Real.exp (-((b:ℝ)/2^224*2^8))-Real.exp (-z)| * 2^224 ≤ e+257 := by
    have hl : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → |Real.exp (-u)-Real.exp (-v)| ≤ |u-v| := by
      have : ∀ u v : ℝ, 0 ≤ u → u ≤ v → |Real.exp (-u)-Real.exp (-v)| ≤ |u-v| := by
        intro u v hu huv
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),abs_sub_comm,abs_of_nonneg (by linarith)]
        have e : Real.exp (-v) = Real.exp (-u)*Real.exp (-(v-u)) := by rw [←Real.exp_add];congr 1;ring
        have h1 := Real.add_one_le_exp (-(v-u))
        have h2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h3 := Real.exp_pos (-u)
        rw [e]
        have : Real.exp (-u)*(1-Real.exp (-(v-u))) ≤ 1*(v-u) := mul_le_mul h2 (by linarith) (by linarith [Real.exp_le_one_iff.mpr (by linarith : -(v-u) ≤ 0)]) (by norm_num)
        linarith
      intro u v hu hv
      rcases le_total u v with h|h
      · exact this u v hu h
      · rw [abs_sub_comm,abs_sub_comm u v]
        exact this v u hv h
    refine (mul_le_mul_of_nonneg_right (hl _ _ (by positivity) hz) (by positivity)).trans ?_
    rw [←abs_of_pos (by positivity : (0:ℝ) < 2^224),←abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^224),sub_mul,mul_right_comm,div_mul_cancel₀ _ (by positivity)]
    rw [abs_le] at ha ⊢
    norm_num at ha ⊢
    constructor <;> linarith [hf.1,hf.2,ha.1,ha.2]
  rw [abs_le] at k2 ⊢
  rw [←abs_of_pos (by positivity : (0:ℝ) < 2^224),←abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^224),abs_le,sub_mul] at h8
  change _ ≤ (sqs (ho b 40) 8:ℝ)-_ ∧ (sqs (ho b 40) 8:ℝ)-_ ≤ _
  generalize (sqs (ho b 40) 8:ℝ) = S at *
  norm_num at k2 h8 ⊢
  constructor <;> linarith [k2.1,k2.2,h8.1,h8.2]
end Bp
