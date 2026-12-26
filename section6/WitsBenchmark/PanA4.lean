/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PanA3

@[expose] public section

/-! Lane A, file 4: derivatives of the Chebyshev values; sizes from the digits (`nrm`, `low`, `offN`). -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan.A
open Real Finset
open Pan (Is Runs RC Pol N0 one e0 ep SC ic ia pkz ders nrm low offN nthL)
open Wits.Gaussian.V14.Outer (cheb evaluate ordinate recur cheb_majorant cheb_progress)

/-! ### Derivatives -/
theorem cheb_diff (n : ℕ) : Differentiable ℝ (cheb n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact differentiable_const _
  | one => exact differentiable_id
  | more n ih ik => rw [show cheb (n+2) = fun x => 2*x*cheb (n+1) x-cheb n x from funext (recur n)]; fun_prop
theorem cheb_deriv (n : ℕ) (x : ℝ) : deriv (cheb (n+2)) x = 2*(x*deriv (cheb (n+1)) x+cheb (n+1) x)-deriv (cheb n) x := by
  have h1 := (cheb_diff (n+1) x).hasDerivAt
  have h0 := (cheb_diff n x).hasDerivAt
  have h := ((((hasDerivAt_id x).const_mul 2).mul h1).sub h0).deriv
  rw [show cheb (n+2) = (fun x => (2*id x)*cheb (n+1) x)-cheb n from funext fun x => recur n x]
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · simp only [id]; ring

theorem CE_eq : Pan.CE+N0*2^104 = 2*(N0*N0)+Pan.B4w := by decide +kernel
theorem der_is {x d1 T d0 e : ℕ} {a b t c : ℝ → ℝ} (hx : Is x 1 a) (h1 : Is d1 e b) (hT : Is T (e+1) t) (h0 : Is d0 (e+1) c) (he : e+1 ≤ 23) :
    Runs (fun _ z k => Pan.red Pan.T4w Pan.M4 104 z (Nat.sub (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul x d1) (Nat.shiftLeft T 104)) 1) Pan.CE)
      (Nat.add (Nat.mul N0 (Nat.shiftLeft (Nat.add x d1) 1)) (Nat.shiftLeft d0 104))) k)
      fun Y => ∃ w, Is Y (e+1) w ∧ ∀ v : ℝ, |v| ≤ 1 → |w v-(2*(a v*b v+t v)-c v)| ≤ e0 := by
  obtain ⟨p,hp,hpd,hpa⟩ := hx
  obtain ⟨q,hq,hqd,hqa⟩ := h1
  obtain ⟨r,hr,hrd,hra⟩ := hT
  obtain ⟨s,hs,hsd,hsa⟩ := h0
  have cf : ∀ k, (Polynomial.C 2*(p*q)+Polynomial.C (2^105)*r-Polynomial.C (2^104)*s).coeff k = 2*(p*q).coeff k+2^105*r.coeff k-2^104*s.coeff k := fun k => by
    rw [Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]
  have h0 : ∀ k, e+1 < k → (Polynomial.C 2*(p*q)+Polynomial.C (2^105)*r-Polynomial.C (2^104)*s).coeff k = 0 := fun k hk => by
    rw [cf,Pan.mul_deg hpd hqd k (by omega),hrd k hk,hsd k hk]; simp
  have e1 : ∀ v : ℝ, Polynomial.aeval v (Polynomial.C 2*(p*q)+Polynomial.C (2^105)*r-Polynomial.C (2^104)*s)/(2:ℝ)^(104+104) = 2*(a v*b v+t v)-c v := fun v => by
    rw [hpa,hqa,hra,hsa,map_sub,map_add,map_mul,map_mul,map_mul,map_mul,Polynomial.aeval_C,Polynomial.aeval_C,Polynomial.aeval_C,pow_add]
    simp only [algebraMap_int_eq,eq_intCast]; push_cast; field_simp; (try ring)
  refine (Pan.red_is Pan.rc4w (q := Polynomial.C 2*(p*q)+Polynomial.C (2^105)*r-Polynomial.C (2^104)*s) (fun k hk => h0 k (by omega)) (fun k => ?_) ?_).imp fun Y => ?_
  · rw [cf]
    have b1 := abs_le.mp (Pan.mul_coeff_abs hp.deg hp.coeff_abs hq.coeff_abs k)
    have b2 := abs_le.mp (hr.coeff_abs k)
    have b3 := abs_le.mp (hs.coeff_abs k)
    rw [abs_le]; constructor <;> norm_num at b1 b2 b3 ⊢ <;> linarith [b1.1,b1.2,b2.1,b2.2,b3.1,b3.2]
  · show ((((x*d1+T <<< 104) <<< 1)+Pan.CE : ℕ) : ℤ)-((N0*((x+d1) <<< 1)+d0 <<< 104 : ℕ) : ℤ) = _
    have h4 : pkz (Polynomial.C 2*(p*q)+Polynomial.C (2^105)*r-Polynomial.C (2^104)*s) = 2*(pkz p*pkz q)+2^105*pkz r-2^104*pkz s := by
      simp only [pkz,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
    have h5 : (Pan.CE:ℤ) = 2*(N0*N0)+Pan.B4w-N0*2^104 := by
      have := congrArg (Nat.cast : ℕ → ℤ) CE_eq; push_cast at this; linarith
    rw [h4,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq]; push_cast; rw [h5,hp.eq,hq.eq,hr.eq,hs.eq]; ring
  · rintro ⟨w,_,_,h5⟩
    simp only [e1] at h5
    exact ⟨w,h5 _ he h0⟩

variable {X : ℝ → ℝ}
/-- `U` holds `T_n' (X v)` -/
def DT (X : ℝ → ℝ) (U n : ℕ) : Prop := ∃ c, Is U (n-1) c ∧ ∀ v : ℝ, |v| ≤ 1 → |deriv (cheb n) (X v)-c v| ≤ 2^20*3^n/2^104
theorem deriv_le {x : ℝ} (hx : |x| ≤ 1.05) (n : ℕ) (hn : n+1 ≤ 21) : |deriv (cheb n) x| ≤ 2*3^n ∧ |deriv (cheb (n+1)) x| ≤ 2*3^(n+1) := by
  have F : ∀ k < 21, 1 ≤ k → F5 k ≤ 0.56*3^k := fun k hk h1 => by interval_cases k <;> norm_num [F5]
  induction n with
  | zero =>
    have e0 : cheb 0 = fun _ => (1:ℝ) := rfl
    have e1 : cheb 1 = fun x => (x:ℝ) := rfl
    rw [zero_add,e0,e1]; simp; norm_num
  | succ n ih =>
    have ih := ih (by omega)
    refine ⟨ih.2,?_⟩
    rw [cheb_deriv]
    have h := cheb5 hx (n := n+1) (by omega)
    have h' := F (n+1) (by omega) (by omega)
    have h2 : |x*deriv (cheb (n+1)) x| ≤ 1.05*(2*3^(n+1)) := by rw [abs_mul]; exact mul_le_mul hx ih.2 (abs_nonneg _) (by norm_num)
    have g1 := abs_le.mp ih.1
    have g2 := abs_le.mp h
    have g3 := abs_le.mp h2
    have p : (3:ℝ)^(n+1) = 3*3^n := by ring
    have p' : (3:ℝ)^(n+1+1) = 9*3^n := by ring
    have p0 : (0:ℝ) < 3^n := by positivity
    rw [p] at h' g3; rw [p',abs_le]
    constructor <;> linarith [g1.1,g1.2,g2.1,g2.2,g3.1,g3.2]

theorem ders_ok (hX : ∀ v : ℝ, |v| ≤ 1 → |X v| ≤ 1.05) {x : ℕ} (hx : CT X x 1 2) (L : List ℕ) : ∀ (n d1 d0 : ℕ) (acc : List ℕ), n+1+L.length ≤ 21 →
    (∀ j < L.length, CT X (L.getD j 0) (n+1+j) (E5 (n+1+j))) → DT X d1 (n+1) → DT X d0 n →
    ders x L d1 d0 acc = [] ∨ ∃ M : List ℕ, ders x L d1 d0 acc = acc.reverse++M ∧ M.length = L.length ∧ ∀ j < L.length, DT X (M.getD j 0) (n+2+j) := by
  have rv : ∀ (l a : List ℕ), Pan.revL l a = l.reverse++a := by
    intro l; induction l with
    | nil => intro a; rfl
    | cons h l ih => intro a; show Pan.revL l (h::a) = _; rw [ih]; simp
  induction L with
  | nil => intro n d1 d0 acc _ _ _ _; exact Or.inr ⟨[],by show Pan.revL acc [] = _; rw [rv],rfl,fun j hj => absurd hj (by simp)⟩
  | cons T L ih =>
    intro n d1 d0 acc hn hL h1 h0
    rw [List.length_cons] at hn
    have hT : CT X T (n+1) (E5 (n+1)) := by simpa using hL 0 (by simp)
    obtain ⟨a,ha,ha'⟩ := hx
    obtain ⟨b,hb,hb'⟩ := h1
    obtain ⟨t,ht,ht'⟩ := hT
    obtain ⟨c,hc,hc'⟩ := h0
    have R := (der_is (e := n) ha hb ht (hc.mono (by omega)) (by omega)).imp (Q := fun Y => DT X Y (n+2)) fun Y ⟨w,hw,hw'⟩ => ⟨w,hw,fun v hv => by
      have g0 := hw' v hv
      have g1 := ha' v hv
      have g2 := hb' v hv
      have g3 := ht' v hv
      have g4 := hc' v hv
      have g5 := (deriv_le (hX v hv) n (by omega)).2
      have g6 := Pan.prod_err g1 g2 (cheb5 (n := 1) (hX v hv) (by norm_num)) g5
      have g7 : E5 (n+1) ≤ 185261*3^n := by
        have : ∀ k < 21, E5 k ≤ 185261 := fun k hk => by interval_cases k <;> norm_num [E5]
        have h3 : (1:ℝ) ≤ 3^n := one_le_pow₀ (by norm_num)
        exact (this (n+1) (by omega)).trans (by linarith)
      have h3 : (1:ℝ) ≤ 3^n := one_le_pow₀ (by norm_num)
      rw [cheb_deriv]
      have c1 : cheb 1 (X v) = X v := rfl
      rw [c1] at g6
      have p : (3:ℝ)^(n+1) = 3*3^n := by ring
      have p' : (3:ℝ)^(n+2) = 9*3^n := by ring
      rw [p] at g6; rw [p']
      have F1 : F5 1 = 1.05 := by norm_num [F5]
      rw [F1] at g6; rw [e0_eq] at g0
      have g8 : 2/2^104*(2^20*(3*(3:ℝ)^n)/2^104) ≤ 3^n/2^104 := by
        rw [show 2/2^104*(2^20*(3*(3:ℝ)^n)/2^104) = 3^n/2^104*(6*2^20/2^104) by ring]
        exact mul_le_of_le_one_right (by positivity) (by norm_num)
      have t1 : |2*(X v*deriv (cheb (n+1)) (X v)+cheb (n+1) (X v))-deriv (cheb n) (X v)-w v| ≤
          2*|X v*deriv (cheb (n+1)) (X v)-a v*b v|+2*|cheb (n+1) (X v)-t v|+|deriv (cheb n) (X v)-c v|+|w v-(2*(a v*b v+t v)-c v)| := by
        rw [show 2*(X v*deriv (cheb (n+1)) (X v)+cheb (n+1) (X v))-deriv (cheb n) (X v)-w v = 2*(X v*deriv (cheb (n+1)) (X v)-a v*b v)+2*(cheb (n+1) (X v)-t v)
          -(deriv (cheb n) (X v)-c v)-(w v-(2*(a v*b v+t v)-c v)) by ring]
        refine (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add_left ((abs_add_le _ _).trans (le_of_eq ?_)) _)) _)
        rw [abs_mul,abs_mul,abs_two]
      refine t1.trans ?_
      have g9 : 2*|cheb (n+1) (X v)-t v| ≤ 370522*3^n/2^104 := by
        refine (mul_le_mul_of_nonneg_left (g3.trans (div_le_div_of_nonneg_right g7 (by positivity))) (by norm_num)).trans (le_of_eq (by ring))
      have g10 : (24:ℝ)/2^104 ≤ 24*3^n/2^104 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      calc _ ≤ (2:ℝ)*(1.05*(2^20*(3*(3:ℝ)^n)/2^104)+2*(3*3^n)*(2/2^104)+3^n/2^104)+370522*3^n/2^104+2^20*3^n/2^104+24*3^n/2^104 := by linarith
        _ = (2*(1.05*(2^20*3)+12+1)+370522+2^20+24)*(3:ℝ)^n/2^104 := by ring
        _ ≤ (2^20*9)*(3:ℝ)^n/2^104 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
        _ = _ := by ring⟩
    have e : ∀ acc, ders x (T::L) d1 d0 acc = Pan.red Pan.T4w Pan.M4 104 [] (Nat.sub (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul x d1) (Nat.shiftLeft T 104)) 1) Pan.CE)
      (Nat.add (Nat.mul N0 (Nat.shiftLeft (Nat.add x d1) 1)) (Nat.shiftLeft d0 104))) fun d => ders x L d d1 (d::acc) := fun _ => rfl
    rcases R with h | ⟨Y,h,hY⟩
    · exact Or.inl ((e acc).trans (h _ _ _))
    · rw [e]; simp only at h; rw [h]
      rcases ih (n+1) Y d1 (Y::acc) (by omega) (fun j hj => by have := hL (j+1) (by simpa using hj); rw [List.getD_cons_succ] at this; rwa [show n+1+1+j = n+1+(j+1) by omega]) hY ⟨b,hb,hb'⟩ with h' | ⟨M,h1,h2,h3⟩
      · exact Or.inl h'
      · refine Or.inr ⟨Y::M,by rw [h1]; simp,by simp [h2],fun j hj => ?_⟩
        cases j with
        | zero => exact hY
        | succ j => rw [List.getD_cons_succ,show n+2+(j+1) = n+1+2+j by omega]; exact h3 j (by simpa using hj)

/-! ### Sizes from the digits -/
theorem X1_eq : Pan.X1 = 2^256-1 := by decide +kernel
def nrmN (n : ℕ) : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ a => a)
    (fun _ ih U a => Pan.fc (Nat.land U Pan.X1) fun d =>
      Pan.fc (Nat.add a (Nat.add (Nat.sub d (nat_lit 21267647932558653966460912964485513216)) (Nat.sub (nat_lit 21267647932558653966460912964485513216) d))) fun a =>
      Pan.fc (Nat.shiftRight U 256) fun U => ih U a) n
theorem step_dig {f : ℕ → ℕ} (n : ℕ) (h : f 0 < 2^256) : Nat.land (Pan.pf 256 (n+1) f) Pan.X1 = f 0 ∧ Nat.shiftRight (Pan.pf 256 (n+1) f) 256 = Pan.pf 256 n fun k => f (k+1) := by
  constructor
  · rw [X1_eq]; show Pan.pf 256 (n+1) f &&& (2^256-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Pan.pf,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  · show Pan.pf 256 (n+1) f >>> 256 = _
    rw [Nat.shiftRight_eq_div_pow,Pan.pf,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt h,zero_add]
theorem lit124 : (nat_lit 21267647932558653966460912964485513216) = 2^124 := by norm_num
theorem nrmN_eq (n : ℕ) : ∀ (f : ℕ → ℕ) (a : ℕ), (∀ k < n, f k < 2^256) → nrmN n (Pan.pf 256 n f) a = a+∑ k ∈ range n, ((f k-2^124)+(2^124-f k)) := by
  induction n with
  | zero => intro f a _; simp [nrmN]
  | succ n ih =>
    intro f a hf
    have e : ∀ U a, nrmN (n+1) U a = nrmN n (Nat.shiftRight U 256) (Nat.add a (Nat.add (Nat.sub (Nat.land U Pan.X1) (nat_lit 21267647932558653966460912964485513216))
        (Nat.sub (nat_lit 21267647932558653966460912964485513216) (Nat.land U Pan.X1)))) := fun U a => by
      have s : nrmN (n+1) U a = Pan.fc (Nat.land U Pan.X1) fun d => Pan.fc (Nat.add a (Nat.add (Nat.sub d (nat_lit 21267647932558653966460912964485513216))
        (Nat.sub (nat_lit 21267647932558653966460912964485513216) d))) fun a => Pan.fc (Nat.shiftRight U 256) fun U => nrmN n U a := rfl
      rw [s,Pan.fc_eq,Pan.fc_eq,Pan.fc_eq]
    obtain ⟨h1,h2⟩ := step_dig (f := f) n (hf 0 (by omega))
    rw [e,h1,h2,ih _ _ fun k hk => hf (k+1) (by omega),sum_range_succ',lit124]
    show a+((f 0-2^124)+(2^124-f 0))+_ = _
    ring
theorem pol_pf {U : ℕ} {p : Polynomial ℤ} (h : Pol U p) : U = Pan.pf 256 24 (fun k => (p.coeff k+(2^124:ℕ)).toNat) := by
  have := Pan.pk_eq (n := 24) (by norm_num) h.deg (b := fun _ => 2^124) fun k _ => by have := h.lo k; push_cast; linarith
  rw [← Pan.N0_eq,← h.eq] at this; exact_mod_cast this.symm
theorem dig_facts {U : ℕ} {p : Polynomial ℤ} (h : Pol U p) (k : ℕ) : (((p.coeff k+(2^124:ℕ)).toNat:ℕ):ℤ) = p.coeff k+2^124 ∧ (p.coeff k+(2^124:ℕ)).toNat < 2^256 := by
  have h1 := h.lo k; have h2 := h.hi k
  have e : (((p.coeff k+(2^124:ℕ)).toNat:ℕ):ℤ) = p.coeff k+2^124 := by rw [Int.toNat_of_nonneg (by push_cast; linarith)]; push_cast; rfl
  refine ⟨e,?_⟩
  have : (((p.coeff k+(2^124:ℕ)).toNat:ℕ):ℤ) < 2^256 := by rw [e]; norm_num at h2 ⊢; linarith
  exact_mod_cast this
set_option maxRecDepth 20000 in
theorem nrm_eq {U : ℕ} {p : Polynomial ℤ} (h : Pol U p) : (nrm U:ℤ) = ∑ k ∈ range 24, |p.coeff k| := by
  have h1 : nrm U = nrmN 24 U 0 := rfl
  rw [h1]; conv_lhs => rw [pol_pf h]
  rw [nrmN_eq _ _ _ fun k _ => (dig_facts h k).2]
  push_cast; rw [zero_add]
  refine sum_congr rfl fun k _ => ?_
  have h2 := (dig_facts h k).1
  generalize (p.coeff k+(2^124:ℕ)).toNat = d at *
  generalize p.coeff k = c at *
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]; omega
  · rw [abs_of_nonpos hc]; omega
theorem Is.le_nrm {U d : ℕ} {a : ℝ → ℝ} (h : Is U d a) {v : ℝ} (hv : |v| ≤ 1) : |a v| ≤ (nrm U:ℝ)/2^104 := by
  obtain ⟨p,hp,_,ha⟩ := h
  rw [ha,Pan.aeval_eq (n := 24) (by norm_num) hp.deg,abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : ((nrm U:ℕ):ℝ) = ∑ k ∈ range 24, |(p.coeff k:ℝ)| := by exact_mod_cast nrm_eq hp
  rw [this]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul,abs_pow]; exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hv)
theorem low_def (U : ℕ) : low U = Nat.sub (Nat.shiftLeft (Nat.sub (Nat.land U Pan.X1) (nat_lit 21267647932558653966460912964485513216)) 1) (nrm U) := rfl
theorem low_eq (U : ℕ) : low U = (Nat.land U Pan.X1-2^124)*2-nrm U := by
  rw [low_def,lit124]; generalize Nat.land U Pan.X1 = d; generalize nrm U = n
  show ((d-2^124) <<< 1)-n = _; rw [Nat.shiftLeft_eq,pow_one]
theorem dig0 {U : ℕ} {p : Polynomial ℤ} (hp : Pol U p) : ((Nat.land U Pan.X1:ℕ):ℤ) = p.coeff 0+2^124 := by
  have h := (step_dig (f := fun k => (p.coeff k+(2^124:ℕ)).toNat) 23 (dig_facts hp 0).2).1
  have h' := pol_pf hp
  rw [← (dig_facts hp 0).1,← h]; exact congrArg (fun U : ℕ => ((Nat.land U Pan.X1:ℕ):ℤ)) h'
theorem low_num {d n : ℕ} {c : ℤ} (h2 : (d:ℤ) = c+2^124) (h0 : 0 < (d-2^124)*2-n) : (((d-2^124)*2-n:ℕ):ℤ) ≤ 2*c-n := by
  norm_num at h2 h0 ⊢; omega
theorem low_int {U : ℕ} {p : Polynomial ℤ} (hp : Pol U p) (h0 : 0 < low U) : (low U:ℤ) ≤ 2*p.coeff 0-nrm U := by
  have h := low_eq U
  generalize low U = l at *
  subst h; exact low_num (dig0 hp) h0
theorem low_real {c : ℕ → ℝ} {v : ℝ} (hv : |v| ≤ 1) : 2*c 0-∑ k ∈ range (23+1), |c k| ≤ ∑ k ∈ range (23+1), c k*v^k := by
  rw [sum_range_succ',sum_range_succ' (fun k => c k*v^k),pow_zero,mul_one]
  have h6 : |∑ k ∈ range 23, c (k+1)*v^(k+1)| ≤ ∑ k ∈ range 23, |c (k+1)| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by rw [abs_mul,abs_pow]; exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hv))
  linarith [(abs_le.mp h6).1,le_abs_self (c 0)]
theorem low_cast {U : ℕ} {p : Polynomial ℤ} (hp : Pol U p) (h0 : 0 < low U) : (low U:ℝ) ≤ 2*(p.coeff 0:ℝ)-∑ k ∈ range 24, |(p.coeff k:ℝ)| := by
  have h4 := low_int hp h0
  rw [nrm_eq hp] at h4
  generalize low U = l at *
  exact_mod_cast h4
theorem Is.low_le {U d : ℕ} {a : ℝ → ℝ} (h : Is U d a) {v : ℝ} (hv : |v| ≤ 1) (h0 : 0 < low U) : (low U:ℝ)/2^104 ≤ a v := by
  obtain ⟨p,hp,_,ha⟩ := h
  have h5 := low_cast hp h0
  generalize low U = l at *
  rw [ha,Pan.aeval_eq (n := 24) (by norm_num) hp.deg]
  exact div_le_div_of_nonneg_right (h5.trans (low_real (c := fun k => (p.coeff k:ℝ)) hv)) (by positivity)

theorem offN_cons (v w : ℕ) (V ws : List ℕ) (a : ℕ) : offN (v::V) (w::ws) a = offN V ws (Nat.add a (Nat.mul (nrm v) w)) := by
  have s : offN (v::V) (w::ws) a = Pan.fc (Nat.add a (Nat.mul (nrm v) w)) fun a => offN V ws a := rfl
  rw [s,Pan.fc_eq]
theorem offN_eq (V : List ℕ) : ∀ (ws : List ℕ) (a : ℕ), V.length ≤ ws.length → offN V ws a = a+∑ k ∈ range V.length, nrm (V.getD k 0)*ws.getD k 0 := by
  induction V with
  | nil => intro ws a _; rw [List.length_nil,sum_range_zero,add_zero]; rfl
  | cons v V ih =>
    intro ws a h
    cases ws with
    | nil => exact absurd h (by rw [List.length_cons,List.length_nil]; omega)
    | cons w ws =>
      rw [offN_cons,ih ws _ (by simpa using h),List.length_cons,sum_range_succ']
      simp only [List.getD_cons_succ,List.getD_cons_zero]
      show a+nrm v*w+_ = _
      ring
theorem nthL_eq : ∀ (l : List ℕ) (n : ℕ), nthL l n = l.getD n 0
  | [], 0 => rfl
  | [], _+1 => rfl
  | _::_, 0 => rfl
  | _::l, n+1 => (nthL_eq l n).trans (by simp)
end PanPlan.A
end
