/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PanA1
public import WitsBenchmark.PanA2
public import WitsBenchmark.V14OuterProfile

public import Mathlib.Data.List.GetD

@[expose] public section

/-! Lane A, file 3: Chebyshev values at the phase, combinations with the trial coefficients, derivatives, one site. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan.A
open Real Finset
open Pan (Is Runs RC Pol N0 one e0 ep mrd chebs comb combC combs SC ic ia pkz)
open Wits.Gaussian.V14.Outer (cheb evaluate ordinate recur cheb_majorant cheb_progress)

/-- `U` holds `T_n(X v)` up to `e` units -/
def CT (X : ℝ → ℝ) (U n : ℕ) (e : ℝ) : Prop := ∃ c, Is U n c ∧ ∀ v : ℝ, |v| ≤ 1 → |cheb n (X v)-c v| ≤ e/2^104
def E5 : ℕ → ℝ := fun n => ([0,2,35,107,195,390,660,1014,1512,2497,3958,5997,8968,12961,18660,26616,37887,57146,85424,126140,185261].getD n 0)
theorem E5_nn {n : ℕ} (hn : n < 21) : 0 ≤ E5 n := by interval_cases n <;> simp [E5]
theorem F5_nn {n : ℕ} (hn : n < 21) : 0 ≤ F5 n := (abs_nonneg _).trans (cheb5 (x := 0) (by norm_num) hn)

theorem e0_eq : e0 = 24/2^104 := rfl

theorem affine_is {U : ℕ} {a h : ℤ} (hU : (U:ℤ) = N0+a+h*2^256) (ha : |a| < 2^124) (hh : |h| < 2^124) :
    Is U 1 (fun v => (a:ℝ)/2^104+(h:ℝ)/2^104*v) := by
  have ha' := abs_lt.mp ha
  have hh' := abs_lt.mp hh
  have hc : ∀ k, (Polynomial.C a+Polynomial.C h*Polynomial.X).coeff k = if k = 0 then a else if k = 1 then h else 0 := fun k => by
    rw [Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul,Polynomial.coeff_X]
    rcases k with _|_|k <;> simp
  refine ⟨Polynomial.C a+Polynomial.C h*Polynomial.X,⟨fun k hk => ?_,fun k => ?_,fun k => ?_,?_⟩,fun k hk => ?_,fun v => ?_⟩
  · rw [hc,if_neg (by omega),if_neg (by omega)]
  · rw [hc]; split_ifs
    · exact ha'.1.le
    · exact hh'.1.le
    · norm_num
  · rw [hc]; split_ifs
    · exact ha'.2
    · exact hh'.2
    · norm_num
  · rw [hU]; simp only [pkz,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]; ring
  · rw [hc,if_neg (by omega),if_neg (by omega)]
  · rw [map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_C,Polynomial.aeval_X]; simp only [algebraMap_int_eq,eq_intCast]; ring
theorem one_is : Is one 0 (fun _ => 1) := by
  have h : ∀ k, (Polynomial.C (2^104:ℤ)).coeff k = if k = 0 then 2^104 else 0 := fun k => Polynomial.coeff_C
  refine ⟨Polynomial.C (2^104),⟨fun k hk => ?_,fun k => ?_,fun k => ?_,?_⟩,fun k hk => ?_,fun v => ?_⟩
  · rw [h,if_neg (by omega)]
  · rw [h]; split_ifs <;> norm_num
  · rw [h]; split_ifs <;> norm_num
  · rw [pkz,Polynomial.eval_C]; exact_mod_cast (show one = 2^104+N0 by decide +kernel)
  · rw [h,if_neg (by omega)]
  · rw [Polynomial.aeval_C,algebraMap_int_eq,eq_intCast,Int.cast_pow,Int.cast_ofNat,div_self (by positivity)]
theorem zero_is : Is N0 0 (fun _ => 0) :=
  ⟨0,⟨fun _ _ => rfl,fun _ => by simp,fun _ => by simp,by simp [pkz]⟩,fun _ _ => rfl,fun v => by simp⟩

variable {X : ℝ → ℝ}
theorem ct_step (hX : ∀ v : ℝ, |v| ≤ 1 → |X v| ≤ 1.05) {U V W : ℕ} (m d : ℕ) {ea eb ew : ℝ} (e : ℝ) (hU : CT X U m ea) (hV : CT X V (m+d) eb) (hW : CT X W d ew)
    (hn : m+(m+d) ≤ 20) (ha : 0 ≤ ea ∧ ea ≤ 2^20) (hb : 0 ≤ eb ∧ eb ≤ 2^20) (he : 2*(F5 m*eb+F5 (m+d)*ea+1)+ew+24 ≤ e) :
    Runs (fun _ z k => mrd z U V W k) fun Y => CT X Y (m+(m+d)) e := by
  obtain ⟨a,ha1,ha2⟩ := hU
  obtain ⟨b,hb1,hb2⟩ := hV
  obtain ⟨w,hw1,hw2⟩ := hW
  refine (Pan.mrd_is (m+(m+d)) ha1 hb1 hw1 le_rfl (by omega) (by omega)).imp fun Y ⟨c,h1,h2⟩ => ⟨c,h1,fun v hv => ?_⟩
  have p := Pan.prod_err (ha2 v hv) (hb2 v hv) (cheb5 (n := m) (hX v hv) (by omega)) (cheb5 (n := m+d) (hX v hv) (by omega))
  have q := h2 v hv
  have r := hw2 v hv
  have s : ea/2^104*(eb/2^104) ≤ 1/2^104 := by
    rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul ha.2 hb.2 hb.1 (by positivity); linarith [show (2:ℝ)^20*2^20*2^104 ≤ 1*(2^104*2^104) by norm_num,mul_le_mul_of_nonneg_right this (show (0:ℝ) ≤ 2^104 by positivity)]
  rw [cheb_mul]
  have t : |2*(cheb m (X v)*cheb (m+d) (X v))-cheb d (X v)-c v| ≤ 2*|cheb m (X v)*cheb (m+d) (X v)-a v*b v|+|cheb d (X v)-w v|+|c v-(2*(a v*b v)-w v)| := by
    rw [show 2*(cheb m (X v)*cheb (m+d) (X v))-cheb d (X v)-c v = 2*(cheb m (X v)*cheb (m+d) (X v)-a v*b v)-(cheb d (X v)-w v)-(c v-(2*(a v*b v)-w v)) by ring]
    refine (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans (le_of_eq ?_)) _)
    rw [abs_mul,abs_two]
  refine t.trans ?_
  rw [e0_eq] at q
  calc _ ≤ 2*(F5 m*(eb/2^104)+F5 (m+d)*(ea/2^104)+1/2^104)+ew/2^104+24/2^104 := by linarith
    _ = (2*(F5 m*eb+F5 (m+d)*ea+1)+ew+24)/2^104 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right he (by positivity)

theorem chebs_is (hX : ∀ v : ℝ, |v| ≤ 1 → |X v| ≤ 1.05) {x : ℕ} (hx : CT X x 1 2) :
    Runs (fun _ z k => chebs z x k) fun Ts : List ℕ => Ts.length = 21 ∧ ∀ n < 21, CT X (Ts.getD n 0) n (E5 n) := by
  have h0 : CT X one 0 0 := ⟨_,one_is,fun v _ => by simp [cheb]⟩
  unfold chebs
  refine (ct_step hX 1 0 35 hx hx h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t2 h2 => ?_
  refine (ct_step hX 1 1 107 hx h2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t3 h3 => ?_
  refine (ct_step hX 2 0 195 h2 h2 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t4 h4 => ?_
  refine (ct_step hX 2 1 390 h2 h3 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t5 h5 => ?_
  refine (ct_step hX 3 0 660 h3 h3 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t6 h6 => ?_
  refine (ct_step hX 3 1 1014 h3 h4 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t7 h7 => ?_
  refine (ct_step hX 4 0 1512 h4 h4 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t8 h8 => ?_
  refine (ct_step hX 4 1 2497 h4 h5 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t9 h9 => ?_
  refine (ct_step hX 5 0 3958 h5 h5 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t10 h10 => ?_
  refine (ct_step hX 5 1 5997 h5 h6 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t11 h11 => ?_
  refine (ct_step hX 6 0 8968 h6 h6 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t12 h12 => ?_
  refine (ct_step hX 6 1 12961 h6 h7 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t13 h13 => ?_
  refine (ct_step hX 7 0 18660 h7 h7 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t14 h14 => ?_
  refine (ct_step hX 7 1 26616 h7 h8 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t15 h15 => ?_
  refine (ct_step hX 8 0 37887 h8 h8 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t16 h16 => ?_
  refine (ct_step hX 8 1 57146 h8 h9 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t17 h17 => ?_
  refine (ct_step hX 9 0 85424 h9 h9 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t18 h18 => ?_
  refine (ct_step hX 9 1 126140 h9 h10 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t19 h19 => ?_
  refine (ct_step hX 10 0 185261 h10 h10 h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num [F5])).bind fun t20 h20 => ?_
  refine Runs.ret ⟨rfl,fun n hn => ?_⟩
  interval_cases n
  exacts [h0,hx,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20]

/-! ### Combinations with the trial coefficients -/
theorem SC_eq : ((SC:ℕ):ℝ) = (Wits.Gaussian.V14.Outer.scale:ℝ) := by
  have : SC = Wits.Gaussian.V14.Outer.scale := rfl
  rw [this]
theorem ord_err (c : ℤ) : |ordinate c-(ic SC c:ℝ)/2^104| ≤ 1/2^104 := by
  have := Pan.ic_err SC (by decide +kernel) c; rwa [SC_eq] at this
theorem ia_cons (d : ℕ) (c : ℤ) (cs : List ℤ) : ia d (c::cs) = |ic d c|+ia d cs := by simp [ia]
theorem ia_le {d : ℕ} {B : ℤ} (hB : 0 ≤ B) : ∀ {cs : List ℤ}, (∀ c ∈ cs, |ic d c| ≤ B) → ia d cs ≤ cs.length*B
  | [], _ => by simp [ia]
  | c::cs, h => by
    rw [ia_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add (ia_le hB fun c hc => h c (List.mem_cons_of_mem _ hc)) (h c List.mem_cons_self)
theorem ia_ord {cs : List ℤ} (hl : cs.length ≤ 21) (hC : ∀ c ∈ cs, |ordinate c| ≤ 200) : ia SC cs ≤ 2^129 := by
  have h : ∀ c ∈ cs, |ic SC c| ≤ 201*2^104 := fun c hc => by
    have h1 := ord_err c; have h2 := hC c hc
    have h3 : |(ic SC c:ℝ)/2^104| ≤ 201 := by
      have := abs_sub_abs_le_abs_sub ((ic SC c:ℝ)/2^104) (ordinate c); rw [abs_sub_comm] at this
      linarith [show (1:ℝ)/2^104 ≤ 1 by norm_num]
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity),div_le_iff₀ (by positivity)] at h3
    exact_mod_cast h3
  have h5 : (cs.length:ℤ) ≤ 21 := by exact_mod_cast hl
  exact (ia_le (by norm_num) h).trans ((mul_le_mul_of_nonneg_right h5 (by norm_num)).trans (by norm_num))

theorem sumE : ∑ n ∈ range 21, E5 n ≤ 575430 := by norm_num [sum_range_succ,E5]
theorem sumF : ∑ n ∈ range 21, (F5 n+1) ≤ 1040 := by norm_num [sum_range_succ,F5]

/-- the error of a combination -/
theorem cmb_err (hX : ∀ v : ℝ, |v| ≤ 1 → |X v| ≤ 1.05) {t : ℕ → ℝ → ℝ} (ht : ∀ n < 21, ∀ v : ℝ, |v| ≤ 1 → |cheb n (X v)-t n v| ≤ E5 n/2^104) {cs : List ℤ} (hl : cs.length ≤ 21)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ c ∈ cs, |ordinate c| ≤ C) {v : ℝ} (hv : |v| ≤ 1) :
    |evaluate (X v) ordinate 0 cs-∑ n ∈ range (min cs.length 21), (ic SC (cs.getD n 0):ℝ)/2^104*t n v| ≤ (C*575430+1040)/2^104 := by
  rw [evaluate_sum _ _ 0,min_eq_left hl,← sum_sub_distrib]
  have key : ∀ n ∈ range cs.length, |cheb (0+n) (X v)*ordinate (cs.getD n 0)-(ic SC (cs.getD n 0):ℝ)/2^104*t n v| ≤ (C*E5 n+(F5 n+1))/2^104 := fun n hn => by
    have hn := mem_range.mp hn
    have hm : cs.getD n 0 ∈ cs := by rw [List.getD_eq_getElem _ _ hn]; exact List.getElem_mem hn
    have h1 := ht n (by omega) v hv
    have h2 := cheb5 (hX v hv) (n := n) (by omega)
    have h3 := ord_err (cs.getD n 0)
    have h4 := hC _ hm
    have h5 : |t n v| ≤ F5 n+1 := by
      have := abs_sub_abs_le_abs_sub (t n v) (cheb n (X v)); rw [abs_sub_comm] at this
      have : E5 n/2^104 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have := (single_le_sum (f := E5) (s := range 21) (fun i hi => E5_nn (mem_range.mp hi)) (mem_range.mpr (show n < 21 by omega))).trans sumE
        linarith [show (575430:ℝ) ≤ 2^104 by norm_num]
      linarith
    generalize ordinate (cs.getD n 0) = o at *
    generalize (ic SC (cs.getD n 0):ℝ)/2^104 = i at *
    rw [zero_add,show cheb n (X v)*o-i*t n v = o*(cheb n (X v)-t n v)+(o-i)*t n v by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,add_div]
    refine add_le_add ((mul_le_mul h4 h1 (abs_nonneg _) hC0).trans (le_of_eq (by ring))) ((mul_le_mul h3 h5 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring)))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum key).trans ?_)
  refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hl) fun n hn _ => ?_).trans ?_
  · have h1 := E5_nn (mem_range.mp hn); have h2 := F5_nn (mem_range.mp hn); positivity
  · rw [← sum_div,sum_add_distrib,← mul_sum]
    exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left sumE hC0) sumF) (by positivity)

/-- the list of the Chebyshev values -/
def TsOk (X : ℝ → ℝ) (Ts : List ℕ) : Prop := Ts.length = 21 ∧ ∀ n < 21, CT X (Ts.getD n 0) n (E5 n)
theorem TsOk.fns {Ts : List ℕ} (h : TsOk X Ts) : ∃ t : ℕ → ℝ → ℝ, (∀ n < 21, Is (Ts.getD n 0) 20 (t n)) ∧
    ∀ n < 21, ∀ v : ℝ, |v| ≤ 1 → |cheb n (X v)-t n v| ≤ E5 n/2^104 := by
  have : ∀ n, ∃ c, n < 21 → Is (Ts.getD n 0) 20 c ∧ ∀ v : ℝ, |v| ≤ 1 → |cheb n (X v)-c v| ≤ E5 n/2^104 := fun n => by
    by_cases hn : n < 21
    · obtain ⟨c,h1,h2⟩ := h.2 n hn; exact ⟨c,fun _ => ⟨h1.mono (by omega),h2⟩⟩
    · exact ⟨0,fun hh => absurd hh hn⟩
  choose t ht using this
  exact ⟨t,fun n hn => (ht n hn).1,fun n hn => (ht n hn).2⟩

/-- `U` holds the function `f` up to `e` units, degree 20 -/
def Near (U : ℕ) (f : ℝ → ℝ) (e : ℝ) : Prop := ∃ c, Is U 20 c ∧ ∀ v : ℝ, |v| ≤ 1 → |f v-c v| ≤ e/2^104

theorem comb_near (hX : ∀ v : ℝ, |v| ≤ 1 → |X v| ≤ 1.05) {Ts : List ℕ} (hT : TsOk X Ts) {cs : List ℤ} (hl : cs.length ≤ 21) {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C ≤ 200)
    (hC : ∀ c ∈ cs, |ordinate c| ≤ C) : Runs (fun _ z k => comb z Ts 0 0 cs k) fun Y => Near Y (fun v => evaluate (X v) ordinate 0 cs) (C*575430+1064) := by
  obtain ⟨t,h1,h2⟩ := hT.fns
  refine (Pan.comb_is (by norm_num) cs (Us := Ts) (a := t) (D := 20) (fun n hn => h1 n (by rwa [hT.1] at hn)) (ia_ord hl fun c hc => (hC c hc).trans hC1)).imp
    fun Y ⟨c,h3,h4⟩ => ⟨c,h3,fun v hv => ?_⟩
  have h5 := cmb_err hX h2 hl hC0 hC hv
  have h6 := h4 v hv
  rw [hT.1] at h6; rw [abs_sub_comm,e0_eq] at h6
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ _ := add_le_add h5 h6
    _ = _ := by ring

set_option maxRecDepth 20000 in
/-- the first coefficient: with the shift and the centre -/
theorem comb0_near (hX : ∀ v : ℝ, |v| ≤ 1 → |X v| ≤ 1.05) {Ts : List ℕ} (hT : TsOk X Ts) {cs : List ℤ} (hl : cs.length ≤ 21) {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C ≤ 200)
    (hC : ∀ c ∈ cs, |ordinate c| ≤ C) {shift c : ℕ} {σ : ℝ → ℝ} {es : ℝ} (hs : Near shift σ es) (hc : c ≤ 2^20) :
    Runs (fun _ z k => comb z Ts Pan.P0c (Nat.add (Nat.shiftLeft shift 104) (Nat.div (Nat.shiftLeft c 208) 135)) cs k)
      fun Y => Near Y (fun v => evaluate (X v) ordinate 0 cs-σ v-((c:ℝ)-8100)/135) (C*575430+1065+es) := by
  obtain ⟨t,h1,h2⟩ := hT.fns
  obtain ⟨s,⟨p,hp,hpd,hpa⟩,hs2⟩ := hs
  set j : ℕ := c*2^208/135 with hj
  have hj1 : (j:ℤ) ≤ 2^250 := by
    have : j ≤ c*2^208 := Nat.div_le_self _ _
    have h' : c*2^208 ≤ 2^20*2^208 := Nat.mul_le_mul_right _ hc
    exact_mod_cast (this.trans h').trans (by norm_num)
  have hj2 : |(c:ℝ)/135-(j:ℝ)/2^208| ≤ 1/2^104 := by
    have h1 := Nat.div_add_mod (c*2^208) 135
    have h2 := Nat.mod_lt (c*2^208) (show 0 < 135 by norm_num)
    have h3 : (135:ℝ)*(j:ℝ)+((c*2^208%135:ℕ):ℝ) = c*2^208 := by exact_mod_cast h1
    have h4 : ((c*2^208%135:ℕ):ℝ) ≤ 135 := by exact_mod_cast h2.le
    have h5 : (0:ℝ) ≤ ((c*2^208%135:ℕ):ℝ) := Nat.cast_nonneg _
    generalize ((c*2^208%135:ℕ):ℝ) = r at *
    have h6 : (c:ℝ)/135-(j:ℝ)/2^208 = r/135/2^208 := by field_simp; (try linarith)
    rw [h6,abs_of_nonneg (by positivity)]
    calc r/135/2^208 ≤ 1/2^208 := div_le_div_of_nonneg_right ((div_le_one (by norm_num)).mpr h4) (by positivity)
      _ ≤ _ := by norm_num
  clear_value j
  have cC : ∀ (M : ℤ) k, (Polynomial.C M).coeff k = if k = 0 then M else 0 := fun M k => Polynomial.coeff_C
  have hP : (Pan.P0c:ℤ) = N0*2^104+60*2^208 := by
    have q : Pan.P0c = N0*2^104+60*2^208 := by decide +kernel
    rw [q,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  have hj0 : (0:ℤ) ≤ j := Int.natCast_nonneg _
  have H := Pan.dot_is SC (D := 20) (by norm_num) cs (Us := Ts) (a := t) (fun n hn => h1 n (by rwa [hT.1] at hn)) (P := Pan.P0c) (N := shift*2^104+j)
    (q0 := Polynomial.C (60*2^208-(j:ℤ))-Polynomial.C (2^104)*p) ?_ (fun k hk => ?_) (fun k => ?_) (ia_ord hl fun c hc => (hC c hc).trans hC1)
  · have e : Nat.add (Nat.shiftLeft shift 104) (Nat.div (Nat.shiftLeft c 208) 135) = shift*2^104+j := by
      rw [hj]; show shift <<< 104+c <<< 208/135 = _; rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
    rw [e]
    refine H.imp fun Y ⟨w,h3,h4⟩ => ⟨w,h3,fun v hv => ?_⟩
    have h5 := cmb_err hX h2 hl hC0 hC hv
    have h6 := h4 v hv
    have h7 := hs2 v hv
    have h8 : Polynomial.aeval v (Polynomial.C (60*2^208-(j:ℤ))-Polynomial.C (2^104)*p)/(2:ℝ)^(104+104) = 60-(j:ℝ)/2^208-s v := by
      rw [hpa,map_sub,map_mul,Polynomial.aeval_C,Polynomial.aeval_C]; simp only [algebraMap_int_eq,eq_intCast]; push_cast; field_simp; (try ring)
    rw [hT.1,h8,e0_eq] at h6
    generalize ∑ n ∈ range (min cs.length 21), (ic SC (cs.getD n 0):ℝ)/2^104*t n v = S at *
    show |evaluate (X v) ordinate 0 cs-σ v-((c:ℝ)-8100)/135-w v| ≤ _
    have h9 : evaluate (X v) ordinate 0 cs-σ v-((c:ℝ)-8100)/135-w v
      = (evaluate (X v) ordinate 0 cs-S)-(σ v-s v)-((c:ℝ)/135-(j:ℝ)/2^208)-(w v-(60-(j:ℝ)/2^208-s v+S)) := by ring
    rw [h9]
    calc _ ≤ |evaluate (X v) ordinate 0 cs-S|+|σ v-s v|+|(c:ℝ)/135-(j:ℝ)/2^208|+|w v-(60-(j:ℝ)/2^208-s v+S)| :=
          (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)) _)
      _ ≤ (C*575430+1040)/2^104+es/2^104+1/2^104+24/2^104 := add_le_add (add_le_add (add_le_add h5 h7) hj2) h6
      _ = _ := by ring
  · rw [show pkz (Polynomial.C (60*2^208-(j:ℤ))-Polynomial.C (2^104)*p) = (60*2^208-(j:ℤ))-2^104*pkz p by
      simp only [pkz,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C]]
    push_cast; rw [hP,hp.eq]; ring
  · rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul,cC,if_neg (by omega),hpd k hk]; simp
  · rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul]
    refine (Pan.abs_coeff_sub (A := 2^251) (B := 2^104*2^124) ?_ ?_).trans (by norm_num)
    · rw [cC]; split_ifs
      · rw [abs_le]; constructor <;> norm_num at hj1 ⊢ <;> linarith
      · norm_num
    · rw [abs_mul,abs_of_pos (show (0:ℤ) < 2^104 by positivity)]; exact mul_le_mul_of_nonneg_left (hp.coeff_abs k) (by positivity)

/-- all combinations of a list, when none is missing -/
theorem combs_all (Ts : List ℕ) : ∀ (l : List (List ℤ)), (combs Ts l).length ≤ l.length ∧ ((combs Ts l).length = l.length →
    ∀ n < l.length, ∀ (β : Type) (z : β) (k : ℕ → β), comb z Ts 0 0 (l.getD n []) k = k ((combs Ts l).getD n 0))
  | [] => ⟨le_rfl,fun _ n hn => absurd hn (by simp)⟩
  | c::l => by
    have ih := combs_all Ts l
    have e : combs Ts (c::l) = comb [] Ts 0 0 c fun U => U::combs Ts l := rfl
    have R : Runs (fun _ z k => comb z Ts 0 0 c k) fun _ => True := by
      obtain ⟨P,N,h⟩ : ∃ P N, ∀ (β : Type) (k : ℕ → ℕ → β), Pan.dotI SC c Ts 0 0 k = k P N := by
        have : ∀ (cs : List ℤ) (Us : List ℕ) (P N : ℕ), ∃ P' N', ∀ (β : Type) (k : ℕ → ℕ → β), Pan.dotI SC cs Us P N k = k P' N' := by
          intro cs
          induction cs with
          | nil => exact fun Us P N => ⟨P,N,fun _ _ => rfl⟩
          | cons c cs ih =>
            intro Us P N
            cases Us with
            | nil => exact ⟨P,N,fun _ _ => rfl⟩
            | cons U Us =>
              cases c with
              | ofNat c =>
                obtain ⟨P',N',h⟩ := ih Us (P+U*(c <<< 104/SC)) (N+N0*(c <<< 104/SC))
                exact ⟨P',N',fun β k => (Pan.fc3 (c <<< 104/SC) (fun c => P+U*c) (fun c => N+N0*c) fun P N => Pan.dotI SC cs Us P N k).trans (h β k)⟩
              | negSucc c =>
                obtain ⟨P',N',h⟩ := ih Us (P+N0*((c+1) <<< 104/SC)) (N+U*((c+1) <<< 104/SC))
                exact ⟨P',N',fun β k => (Pan.fc3 ((c+1) <<< 104/SC) (fun c => P+N0*c) (fun c => N+U*c) fun P N => Pan.dotI SC cs Us P N k).trans (h β k)⟩
        exact this c Ts 0 0
      rcases Pan.red_all Pan.T4 Pan.M4 104 (Nat.sub (Nat.add P Pan.B4) N) with h' | h'
      · exact Or.inl fun β z k => (h β _).trans (h' β z k)
      · exact Or.inr ⟨_,fun β z k => (h β _).trans (h' β z k),trivial⟩
    rcases R with h | ⟨U,h,-⟩ <;> simp only at h
    · rw [e,h]; exact ⟨by simp,fun hh => absurd hh (by simp)⟩
    · rw [e,h]; refine ⟨by simpa using ih.1,fun hh n hn => ?_⟩
      cases n with
      | zero => intro β z k; simpa using h β z k
      | succ n => intro β z k; simpa using ih.2 (by simpa using hh) n (by simpa using hn) β z k
theorem sameLen_eq : ∀ {V : List ℕ} {l : List (List ℤ)}, Pan.sameLen V l = true → V.length = l.length
  | [], [], _ => rfl
  | [], _::_, h => absurd h Bool.false_ne_true
  | _::_, [], h => absurd h Bool.false_ne_true
  | _::V, _::l, h => by rw [List.length_cons,List.length_cons,sameLen_eq (V := V) (l := l) h]
theorem fL_eq {β : Type} (z : β) (l : List ℕ) (k : List ℕ → β) : Pan.fL z l k = k l := by
  have h1 : ∀ (l acc : List ℕ) (k : List ℕ → β), List.rec (motive := fun _ => List ℕ → (List ℕ → β) → β) (fun acc k => k acc) (fun a _ ih acc k => ih (a::acc) k) l acc k = k (l.reverse++acc) := by
    intro l; induction l with
    | nil => intro acc k; rfl
    | cons a l ih => intro acc k; exact (ih (a::acc) k).trans (by simp)
  have h2 : ∀ (l acc : List ℕ) (k : List ℕ → β), List.rec (motive := fun _ => List ℕ → (List ℕ → β) → β) (fun acc k => k acc) (fun a _ ih acc k => Pan.fc a fun a => ih (a::acc) k) l acc k = k (l.reverse++acc) := by
    intro l; induction l with
    | nil => intro acc k; rfl
    | cons a l ih => intro acc k; exact (Pan.fc_eq a _).trans ((ih (a::acc) k).trans (by simp))
  exact (h1 l [] _).trans ((h2 _ [] k).trans (by simp))
end PanPlan.A
end
