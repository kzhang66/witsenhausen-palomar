/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V21Lit

@[expose] public section

/-! Exponential and inverse. -/
namespace W21
open W19 Finset
set_option autoImplicit false
variable {L₀ : ℕ} {ι : Type} {h : Sh} {M : Marks L₀} {σ x y : ι → ℝ}

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => show (n+1)*fact n = _; rw [ih,Nat.factorial_succ]
theorem div_up (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ ((a/b:ℕ):ℝ)+1 := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have := (Nat.lt_div_mul_add (a:=a) hb).le
  have h₁ : (a:ℝ) ≤ ((a/b:ℕ):ℝ)*b+b := by exact_mod_cast this
  linarith
theorem div_near (a b : ℕ) (hb : 0 < b) : |(a:ℝ)/b-((a/b:ℕ):ℝ)| ≤ 1 := by
  have h₁ := div_up a b hb
  have h₂ : ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := Nat.cast_div_le
  rw [abs_le]; constructor <;> linarith
theorem inv_fact (hf : h.Fits L₀) (n : ℕ) : |1/(n.factorial:ℝ)*2^h.s-((Nat.div h.u (fact n):ℕ):ℝ)| ≤ ((1:ℕ):ℝ) := by
  rw [fact_eq,←u_real hf,one_div_mul_eq_div,Nat.cast_one]
  exact div_near _ _ (Nat.factorial_pos n)

theorem horn_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {q : T} (hq : In h M σ x q) :
    ∀ (n : ℕ) (o : T) (v : ι → ℝ), In h M σ v o →
      In h M σ (fun i => (∑ j ∈ range n, x i^j/(j.factorial:ℝ))+x i^n*v i) (horn h q n o) := by
  intro n
  induction n with
  | zero => intro o v hv; exact hv.congr fun i => by simp
  | succ n ih =>
    intro o v hv
    have h₁ : In h M σ (fun i => 1/(n.factorial:ℝ)+x i*v i)
        (close h 0 (mulT h false 1 (conT h false (Nat.div h.u (fact n)) 1 (raw 0)) q o)) :=
      close_ok hf hσ (mulT_ok hf hσ false 1 (conT_ok hf false (inv_fact hf n) (raw0 σ)) hq hv) fun i => by simp [sg]
    refine (ih _ _ h₁).congr fun i => ?_
    rw [sum_range_succ,pow_succ]
    ring
theorem sqr_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {o : T} (ho : In h M σ x o) (n : ℕ) :
    In h M σ (fun i => x i^(2^n)) (sqr h n o) := by
  induction n with
  | zero => exact ho.congr fun i => by simp
  | succ n ih => exact (mul_ok hf hσ ih ih).congr fun i => by rw [←pow_add,pow_succ,mul_two]
theorem taylor1 {t : ℝ} (ht : |t| ≤ 1) (n : ℕ) :
    |Real.exp t-∑ j ∈ range (n+1), t^j/(j.factorial:ℝ)| ≤ 2*|t|^(n+1)/((n+1).factorial:ℝ) := by
  refine (Real.exp_bound ht (Nat.succ_pos n)).trans ?_
  have h₁ : (0:ℝ) < (n+1).factorial := by exact_mod_cast Nat.factorial_pos _
  have h₂ : (((n+1).succ:ℕ):ℝ)/(((n+1).factorial:ℝ)*((n+1:ℕ):ℝ)) ≤ 2/((n+1).factorial:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) h₁]
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (le_of_eq (by simp only [Nat.succ_eq_add_one]; ring))
theorem abs_le1 (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {q : T} (hq : In h M σ x q) (hb : Nat.ble (magT q) h.u = true) (i : ι) :
    |x i| *2^h.s ≤ (magT q:ℝ) ∧ |x i| ≤ 1 := by
  have h₀ := ble_true hb
  have h₁ := mag_le hσ hq (N:=h.u) (by rw [u_36 hf]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)) h₀ i
  have h₂ : (magT q:ℝ) ≤ 2^h.s := by rw [←u_real hf]; exact_mod_cast h₀
  exact ⟨h₁,le_of_mul_le_mul_right (by linarith) (by positivity : (0:ℝ) < 2^h.s)⟩

theorem expS_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {q : T} (hq : In h M σ x q) (gn gm : ℕ) :
    In h M σ (fun i => Real.exp (2^gm*x i)) (expS h gn gm q) := by
  unfold expS
  cases hb : Nat.ble (magT q) h.u
  · trivial
  have hx := abs_le1 hf hσ hq hb
  have hu := u_36 hf
  have hl := lim_pos hf
  have h₁ := horn_ok hf hσ hq gn _ _ (con_ok hf (M:=M) (σ:=σ) (c:=Nat.div h.u (fact gn)) (e:=1)
    (lt_of_le_of_lt (Nat.div_le_self _ _) (by rw [hu]; omega)) (inv_fact hf gn))
  refine (sqr_ok hf hσ (x:=fun i => Real.exp (x i)) (padT_ok h₁ fun i => ?_) gm).congr fun i => ?_
  · have h₂ : (∑ j ∈ range gn, x i^j/(j.factorial:ℝ))+x i^gn*(1/(gn.factorial:ℝ)) = ∑ j ∈ range (gn+1), x i^j/(j.factorial:ℝ) := by
      rw [sum_range_succ]; ring
    rw [h₂]
    have hp : (0:ℝ) < 2^h.s := by positivity
    have h₃ := mul_le_mul_of_nonneg_right (taylor1 (hx i).2 gn) hp.le
    refine h₃.trans ?_
    have h₄ : (0:ℝ) < (gn+1).factorial := by exact_mod_cast Nat.factorial_pos _
    have h₅ : |x i|^(gn+1)*2^h.s ≤ (magT q:ℝ)^(gn+1)/2^(h.s*gn) := by
      rw [le_div_iff₀ (by positivity)]
      calc
        _ = (|x i| *2^h.s)^(gn+1) := by rw [mul_pow,←pow_mul,mul_add,pow_add,mul_one]; ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (hx i).1 _
    have h₆ := div_up (2*magT q^(gn+1)) (fact (gn+1) <<< (h.s*gn)) (by rw [Nat.shiftLeft_eq,fact_eq]; positivity)
    refine le_trans ?_ (h₆.trans (le_of_eq (by push_cast; rfl)))
    rw [Nat.shiftLeft_eq,fact_eq]
    push_cast
    calc
      _ = 2/((gn+1).factorial:ℝ)*(|x i|^(gn+1)*2^h.s) := by ring
      _ ≤ 2/((gn+1).factorial:ℝ)*((magT q:ℝ)^(gn+1)/2^(h.s*gn)) := mul_le_mul_of_nonneg_left h₅ (by positivity)
      _ = _ := by field_simp
  · rw [←Real.exp_nat_mul]; push_cast; rfl

theorem half_coef (hf : h.Fits L₀) {m : ℕ} (hm : m ≤ h.s) : (1/2^m:ℝ)*2^h.s = ((h.u >>> m:ℕ):ℝ) := by
  rw [hf.u,Nat.shiftRight_eq_div_pow,Nat.pow_div hm (by norm_num),one_div_mul_eq_div]
  push_cast
  rw [div_eq_iff (by positivity),←pow_add]
  congr 1; omega
theorem two2_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {t : T} (ht : In h M σ x t) (hb : Nat.ble (magT t) h.u = true) :
    In h M σ (fun i => 2*Real.exp (x i)) (two2 h t) := by
  have hx := abs_le1 hf hσ ht hb
  have hu := u_real hf
  have c₂ : (2:ℝ)*2^h.s = ((Nat.mul 2 h.u:ℕ):ℝ) := by rw [FR.nmul,Nat.cast_mul,hu]; push_cast; rfl
  refine close_ok hf hσ (mulT_ok hf hσ false 1 (linT_ok hσ false (coef_ok c₂) (conT_ok hf false (coef_ok c₂) (raw0 σ)) ht) ht ht) fun i => ?_
  simp only [sg,cond_false]
  have h₁ := Real.exp_bound (hx i).2 (n:=3) (by norm_num)
  have h₂ : ∑ m ∈ range 3, x i^m/(m.factorial:ℝ) = 1+x i+x i^2/2 := by simp [sum_range_succ,Nat.factorial]
  rw [h₂] at h₁
  have h₃ : |2*Real.exp (x i)-(0+1*2+1*(2*x i)+1*((1:ℕ)*(x i*x i)))| ≤ |x i|^3/2 := by
    have e : 2*Real.exp (x i)-(0+1*2+1*(2*x i)+1*((1:ℕ)*(x i*x i))) = 2*(Real.exp (x i)-(1+x i+x i^2/2)) := by push_cast; ring
    rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h₅ : |x i|^3*(((3:ℕ).succ:ℕ)/(((3:ℕ).factorial:ℕ)*(3:ℕ)):ℝ) ≤ |x i|^3/4 := by
      have : (((3:ℕ).succ:ℕ)/(((3:ℕ).factorial:ℕ)*(3:ℕ)):ℝ) ≤ 1/4 := by norm_num [Nat.factorial]
      calc
        _ ≤ |x i|^3*(1/4) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    linarith
  refine (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans ?_
  have h₆ := div_up (magT t^3) (2*(h.u*h.u)) (by rw [u_36 hf]; positivity)
  refine le_trans ?_ (h₆.trans (le_of_eq (by push_cast; rfl)))
  push_cast
  rw [hu,le_div_iff₀ (by positivity)]
  calc
    _ = (|x i| *2^h.s)^3 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (hx i).1 _
theorem halv_le (y n : ℕ) : ∀ t, halv y n t ≤ n := by
  induction n with
  | zero => intro t; exact le_rfl
  | succ n ih =>
    intro t
    show cd (Nat.ble y t) 0 (Nat.succ (halv y n (Nat.mul 2 t))) ≤ _
    cases Nat.ble y t
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.zero_le _
theorem gx3_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {o t : T} (ho : In h M σ y o) (ht : In h M σ x t) (m : ℕ) :
    In h M σ (fun i => y i*(2*Real.exp (2^m*x i))) (gx3 h o t m) := by
  unfold gx3
  cases hb : Nat.ble (magT t) h.u
  · trivial
  have h₁ := two2_ok hf hσ ht hb
  cases m with
  | zero => exact (mul_ok hf hσ ho h₁).congr fun i => by simp
  | succ m =>
    have h₂ := smul_ok hf hσ h₁ (half_coef hf (m:=1) (by rw [hf.s]; norm_num))
    refine close_ok hf hσ (mulT_ok hf hσ false 2 (raw0 σ) ho (sqr_ok hf hσ h₂ (m+1))) fun i => ?_
    have e : (1/2^1*(2*Real.exp (x i)))^(2^(m+1)) = Real.exp (2^(m+1)*x i) := by
      rw [pow_one,←mul_assoc,one_div_mul_cancel (by norm_num),one_mul,←Real.exp_nat_mul]
      push_cast; rfl
    simp only [sg,cond_false,e]
    push_cast
    have : y i*(2*Real.exp (2^(m+1)*x i))-(0+1*(2*(y i*Real.exp (2^(m+1)*x i)))) = 0 := by ring
    rw [this]; simp

/-- Exponential of half a value, times a constant. -/
theorem gexp2_ok {S : Sh} (hf : h.Fits L₀) (hS : S.Fits L₀) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1) {gn gm : ℕ} (hgm : gm < h.s)
    {fl fh : ℕ} {F : ℝ} (F₀ : 0 ≤ F) (F₁ : F ≤ 1) (hl : (fl:ℝ) ≤ F*2^62) (hh : F*2^62 ≤ fh) {P : T} (hP : In h M σ x P) :
    In h M σ (fun i => F*Real.exp (x i/2)) (gexp2 h S gn gm fl fh P) := by
  cases P with
  | bad => trivial
  | mk X u w z r =>
  obtain ⟨n₁,n₂⟩ := InX.near0 hf hσ hP
  show In h M σ _ (gx1 h S gn gm fl fh X u w z r (ap h X) (an h X))
  set A := ap h X with hA
  set B := an h X with hB
  have hu := u_36 hf
  have hs36 := hf.s
  have hp : (0:ℝ) < 2^h.s := by positivity
  unfold gx1
  cases c₁ : Nat.ble (Nat.add (Nat.mul 56 h.u) (Nat.add (Nat.add A (Nat.add (Nat.add w z) r)) (Nat.sub u B))) B
  swap
  · have c₁' : 56*h.u+(A+(w+z+r)+(u-B)) ≤ B := ble_true c₁
    refine (con_ok hf (c:=0) (e:=1) (κ:=0) (by have := lim_pos hf; omega) (by simp) : In h M σ (fun _ => (0:ℝ)) (T.mk (h.O+0) 0 0 0 1)) |> fun _ => ?_
    refine ⟨by have := lim_pos hf; show 0+0+0 < h.lim; omega,fun _ => 0,fun _ => 0,fun _ => 0,fun l hl => absurd rfl hl,fun l hl => absurd rfl hl,
      fun l hl => absurd rfl hl,by simp [enc],by simp [norm1],by simp [norm1],by simp [norm1],fun i => ?_⟩
    have h₁ : x i ≤ -56 := by
      have h₂ := (abs_le.mp (n₂ i)).2
      have h₃ : ((56*h.u+(A+(w+z+r)+(u-B)):ℕ):ℝ) ≤ (B:ℝ) := by exact_mod_cast c₁'
      have h₄ : (((u-(A+B)):ℕ):ℝ) ≤ ((u-B:ℕ):ℝ) := by exact_mod_cast (by omega : u-(A+B) ≤ u-B)
      have h₅ := u_real hf
      push_cast at h₂ h₃ h₄
      rw [h₅] at h₃
      have : x i*2^h.s ≤ -56*2^h.s := by
        have h₆ : ((u-(A+B):ℕ):ℝ) ≤ ((u-B:ℕ):ℝ) := by exact_mod_cast (by omega : u-(A+B) ≤ u-B)
        linarith
      exact le_of_mul_le_mul_right this hp
    have h₂ : Real.exp (x i/2) *2^40 ≤ 1 := by
      have h₃ : Real.exp (x i/2) ≤ Real.exp (-28) := Real.exp_le_exp.mpr (by linarith)
      have h₄ : (2:ℝ)^40 ≤ Real.exp 28 := by
        have h₅ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
        have h₆ : (2.7:ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        calc
          (2:ℝ)^40 ≤ 2.7^28 := by norm_num
          _ ≤ Real.exp 1^28 := pow_le_pow_left₀ (by norm_num) h₆ _
          _ = _ := by rw [←Real.exp_nat_mul]; norm_num
      have h₇ : Real.exp (-28:ℝ)*Real.exp 28 = 1 := by rw [←Real.exp_add]; simp
      calc
        _ ≤ Real.exp (-28)*Real.exp 28 := mul_le_mul h₃ h₄ (by positivity) (Real.exp_pos _).le
        _ = 1 := h₇
    simp only [pair_zero,add_zero,sub_zero]
    rw [abs_of_nonneg (by positivity),hs36]
    have h₃ : 0 ≤ Real.exp (x i/2)*2^40 := by positivity
    push_cast
    calc
      F*Real.exp (x i/2)*2^40 = F*(Real.exp (x i/2)*2^40) := by ring
      _ ≤ 1*1 := mul_le_mul F₁ h₂ h₃ (by norm_num)
      _ = 1 := by norm_num
  cases c₂ : Nat.ble (Nat.add A B) (Nat.shiftLeft h.u 7)
  · trivial
  have c₂' : A+B ≤ h.u <<< 7 := ble_true c₂
  show In h M σ _ (gx2 h S gn gm fl fh X (X &&& h.Ma) u w z r A B
      (FR.expI (subZ (A <<< (55-h.s)) (B <<< (55-h.s)))))
  obtain ⟨a,b,c,sa,sb,sc,hX,na,nb,nc,hx⟩ := hP.ex
  obtain ⟨d₁,d₂⟩ := dig0 hf hP.lim na nb nc (fun l hl => (sb l hl).1) (fun l hl => (sc l hl).2) hX
  rw [←hA,←hB] at d₁ d₂
  obtain ⟨hd,hD⟩ := InX.digits hf hP.lim na nb nc hX
  have pA := part_a hf hd hD sa (fun l hl => (sb l hl).1) (fun l hl => (sc l hl).2)
  have hEE : S.E = h.E := by rw [hf.E,hS.E,hs.D]
  have hSL : S.L = h.E := by rw [hS.L,hs.nb,hs.nc,hEE]; ring
  have hLh : h.L = h.E+h.E*(h.nb+h.nc) := by rw [hf.L]; ring
  have hSs : S.s = h.s := by rw [hf.s,hS.s]
  have hSO : S.O = h.Oa := by rw [hS.O,hf.Oa,hSL,hs.K,hs.k]
  have a0 : ∀ l, h.E ≤ l → a l = 0 := fun l hl => z_of fun hn => by have := (sa l hn).1; omega
  have hLp : 0 < h.L := lt_of_lt_of_le hf.E_pos hf.E_le
  -- the scalar polynomial without its constant
  set p : ι → ℝ := fun i => (pair h.L (lane h M (σ i)) a-a 0)/2^h.s with hpd
  have hq : In S M σ p (T.mk (Nat.sub (Nat.add (X &&& h.Ma) B) A) (Nat.sub u (Nat.add A B)) 0 0 0) := by
    set a' : ℕ → ℤ := fun l => if l = 0 then 0 else a l with ha'
    have h₁ : enc S.K S.L a' = enc h.K h.L a-a 0 := by
      rw [hSL,hs.K,enc_rest hf.E_pos a,hLh,enc_ext a0]
    have n' : norm1 S.L a' ≤ ((u-(A+B):ℕ):ℤ) := by
      rw [hSL,norm_rest hf.E_pos a,←d₂]
      have h₂ : norm1 h.E a = norm1 h.L a := by rw [hLh,norm1_ext a0]
      rw [h₂]
      omega
    have h₃ : (0:ℤ) ≤ S.O+enc S.K S.L a' := O_nonneg hS fun l hl => by
      have h₄ := (norm1_digit (f:=a') hl).trans n'
      have h₅ := hP.lim
      rw [hf.lim] at h₅
      have h₆ : ((u-(A+B):ℕ):ℤ) < 2^(h.k-2) := by
        have : u-(A+B) < 2^(h.k-2) := by omega
        exact_mod_cast this
      have h₇ : (2:ℤ)^(h.k-2) ≤ 2^h.k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
      rw [hs.k]; linarith
    refine ⟨?_,a',fun _ => 0,fun _ => 0,fun l hl => ?_,fun l hl => absurd rfl hl,fun l hl => absurd rfl hl,?_,n',(norm1_zero _).le,(norm1_zero _).le,fun i => ?_⟩
    · have h₅ := hP.lim
      rw [hS.lim,hs.k,←hf.lim]
      show u-(A+B)+0+0 < h.lim
      omega
    · have hl0 : l ≠ 0 := fun h0 => hl (if_pos h0)
      have : a l ≠ 0 := fun h0 => hl (by simp only [ha',if_neg hl0,h0])
      have := sa l this
      rw [Sh.pa,hEE,hs.D]
      exact this
    · have e₁ : enc S.K S.L (fun l => a' l+0+0) = enc S.K S.L a' := enc_congr fun l _ => by ring
      rw [e₁]
      rw [h₁,hSO] at h₃ ⊢
      show (((X &&& h.Ma)+B-A:ℕ):ℤ) = _
      omega
    · rw [hSs]
      simp only [hpd]
      rw [div_mul_cancel₀ _ hp.ne',pair_zero,hSL,pair_rest hf.E_pos a (lane_zero S M (σ i))]
      have : pair h.L (lane h M (σ i)) a = pair h.E (lane S M (σ i)) a := by
        rw [hLh,pair_ext a0]
        unfold pair
        refine sum_congr rfl fun l hl => ?_
        unfold lane
        rw [hEE,Nat.div_eq_of_lt (mem_range.mp hl)]
        simp [gam]
      rw [this]; simp
  have hE1 := expS_ok hS hσ (smul_ok hS hσ hq (half_coef hS (m:=gm+1) (by rw [hSs]; omega))) gn gm
  have hu' : S.u = h.u := by rw [hf.u,hS.u,hSs]
  -- the constant
  set κ : ℝ := F*Real.exp ((((A:ℝ)-B)/2^h.s)/2)/2 with hκ
  have hI := expI_ok (a:=subZ (A <<< (55-h.s)) (B <<< (55-h.s))) (by
    rw [subZ_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,hs36]
    rw [hu] at c₂'
    have h₁ : A+B ≤ 2^47 := by simpa using c₂'
    have h₂ : ((A+B:ℕ):ℝ) ≤ 2^47 := by exact_mod_cast h₁
    push_cast at h₂ ⊢
    have h₃ : (0:ℝ) ≤ A := Nat.cast_nonneg _
    have h₄ : (0:ℝ) ≤ B := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> norm_num <;> linarith)
  have earg : (((subZ (A <<< (55-h.s)) (B <<< (55-h.s)):ℤ)):ℝ)/2^56 = (((A:ℝ)-B)/2^h.s)/2 := by
    rw [subZ_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,hs36]
    push_cast; ring
  rw [earg,←FR.expI_eq] at hI
  set I := FR.expI (subZ (A <<< (55-h.s)) (B <<< (55-h.s))) with hId
  set C := Real.exp ((((A:ℝ)-B)/2^h.s)/2) with hC
  have hC0 : 0 < C := Real.exp_pos _
  set cl := (I.lo*fl) >>> (123-h.s) with hcl
  set ch := (I.hi*fh) >>> (123-h.s)+1 with hch
  have k₁ : κ*2^h.s ≤ ch := by
    have h₁ : F*C*2^122 ≤ ((I.hi*fh:ℕ):ℝ) := by
      push_cast
      calc
        F*C*2^122 = (C*2^60)*(F*2^62) := by ring
        _ ≤ _ := mul_le_mul hI.2 hh (by positivity) (Nat.cast_nonneg _)
    have h₂ := shift_nat (I.hi*fh) (123-h.s)
    have h₃ : κ*2^h.s = F*C*2^122/2^(123-h.s) := by rw [hκ,hs36]; ring
    rw [h₃,hch]
    push_cast at h₂ ⊢
    refine le_trans ?_ h₂
    rw [←Nat.cast_mul]
    exact div_le_div_of_nonneg_right h₁ (by positivity)
  have k₂ : (cl:ℝ) ≤ κ*2^h.s := by
    have h₁ : ((I.lo*fl:ℕ):ℝ) ≤ F*C*2^122 := by
      push_cast
      calc
        _ ≤ (C*2^60)*(F*2^62) := mul_le_mul hI.1 hl (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
    have h₂ := shift_le (I.lo*fl) (123-h.s)
    have h₃ : κ*2^h.s = F*C*2^122/2^(123-h.s) := by rw [hκ,hs36]; ring
    rw [h₃]
    exact h₂.trans (div_le_div_of_nonneg_right h₁ (by positivity))
  have hcc : cl ≤ ch := by exact_mod_cast k₂.trans k₁
  have hco : |κ*2^S.s-ch| ≤ ((ch-cl:ℕ):ℝ) := by
    rw [hSs,Nat.cast_sub hcc,abs_le]
    constructor <;> linarith
  -- the rest
  set q : ι → ℝ := fun i => x i-pair h.L (lane h M (σ i)) a/2^h.s with hqd
  have hR : In h M σ q (T.mk (Nat.add (Nat.sub X (X &&& h.Ma)) h.Oa) 0 w z r) := by
    refine ⟨by have := hP.lim; omega,fun _ => 0,b,c,fun l hl => absurd rfl hl,sb,sc,?_,(norm1_zero _).le,nb,nc,fun i => ?_⟩
    · have hXA : X &&& h.Ma ≤ X := Nat.and_le_left
      show ((X-(X &&& h.Ma)+h.Oa:ℕ):ℤ) = _
      have e₁ : enc h.K h.L (fun l => 0+b l+c l) = enc h.K h.L (fun l => a l+b l+c l)-enc h.K h.L a := by
        rw [enc_sub]; exact enc_congr fun l _ => by ring
      rw [e₁,Nat.cast_add,Nat.cast_sub hXA,pA,hX]
      ring
    · simp only [hqd]
      rw [pair_zero]
      have e₁ : (x i-pair h.L (lane h M (σ i)) a/2^h.s)*2^h.s = x i*2^h.s-pair h.L (lane h M (σ i)) a := by field_simp
      rw [e₁]
      have := hx i
      have e₂ : x i*2^h.s-pair h.L (lane h M (σ i)) a-(0+pair h.L (lane h M (σ i)) b+pair h.L (lane h M (σ i)) c) =
        x i*2^h.s-(pair h.L (lane h M (σ i)) a+pair h.L (lane h M (σ i)) b+pair h.L (lane h M (σ i)) c) := by ring
      rw [e₂]; exact this
  have hmm := halv_le (Nat.add (Nat.add w z) r) 7 (Nat.shiftRight h.u 4)
  set m := halv (Nat.add (Nat.add w z) r) 7 (Nat.shiftRight h.u 4) with hm
  have hU := upT_ok hf hS hs (close_ok hS hσ (e:=0) (y:=fun i => κ*Real.exp (2^gm*(1/2^(gm+1)*p i))) (linT_ok hσ false hco (raw0 σ) hE1) fun i => by simp [sg])
  have fin := gx3_ok hf hσ hU (smul_ok hf hσ hR (half_coef hf (m:=m+1) (by rw [hs36]; omega))) m
  rw [hu'] at fin
  refine fin.congr fun i => ?_
  have e₁ : (2:ℝ)^gm*(1/2^(gm+1)*p i) = p i/2 := by rw [pow_succ]; field_simp; (try ring)
  have e₂ : (2:ℝ)^m*(1/2^(m+1)*q i) = q i/2 := by rw [pow_succ]; field_simp; (try ring)
  rw [e₁,e₂,hκ]
  have e₃ : x i/2 = (((A:ℝ)-B)/2^h.s)/2+p i/2+q i/2 := by
    have : (A:ℝ)-B = a 0 := by exact_mod_cast d₁
    simp only [hpd,hqd,this]
    ring
  rw [e₃,Real.exp_add,Real.exp_add]
  ring

/-! ### Inverse -/
theorem rest_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {f P : T} (h₁ : In h M σ y f) (h₂ : In h M σ x P) :
    In h M σ (fun i => 1-y i*x i) (rest h f P) :=
  close_ok hf hσ (mulT_ok hf hσ true 1 (conT_ok hf false (coef_ok (by rw [one_mul,u_real hf]) : |(1:ℝ)*2^h.s-(h.u:ℕ)| ≤ _) (raw0 σ)) h₁ h₂) fun i => by
    simp only [sg,cond_false,cond_true]
    have : 1-y i*x i-(0+1*1+-1*((1:ℕ)*(y i*x i))) = 0 := by push_cast; ring
    rw [this]; simp
theorem u_199 (hf : h.Fits L₀) : h.u ≤ 2^199 := by rw [u_36 hf]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
theorem inv1_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {f P : T} (h₁ : In h M σ y f) (h₂ : In h M σ x P) :
    In h M σ (fun i => 1/x i) (inv1 h f P) := by
  have hd := rest_ok hf hσ h₁ h₂
  show In h M σ _ (cd (Nat.ble (2*magT (rest h f P)) h.u) (padT (((2*magT (rest h f P))*magT f) >>> h.s+1) f) T.bad)
  cases hb : Nat.ble (2*magT (rest h f P)) h.u
  · trivial
  have hb' := ble_true hb
  have hm := mag_le hσ hd (u_199 hf) (by omega)
  have hfb : f ≠ T.bad := by
    rintro rfl
    exact magT_big (P:=rest h T.bad P) (u_199 hf) (by omega) rfl
  have hfm := mag_ok hσ h₁ hfb
  refine padT_ok h₁ fun i => ?_
  have hp : (0:ℝ) < 2^h.s := by positivity
  have h₃ : 2*(magT (rest h f P):ℝ) ≤ 2^h.s := by rw [←u_real hf]; exact_mod_cast hb'
  set d := 1-y i*x i with hdd
  have hm' : |d| *2^h.s ≤ (magT (rest h f P):ℝ) := hm i
  have h₄ : |d| ≤ 1/2 := by
    have : |d| *2^h.s ≤ 1/2*2^h.s := by linarith
    exact le_of_mul_le_mul_right this hp
  have h₅ := (abs_le.mp h₄).2
  have hx0 : x i ≠ 0 := by
    intro h0
    rw [hdd,h0] at h₅
    norm_num at h₅
  have e : 1/x i-y i = d/x i := by rw [hdd]; field_simp; (try ring)
  have h₆ : 1/2 ≤ |y i| *|x i| := by
    rw [←abs_mul]
    refine le_trans ?_ (le_abs_self _)
    linarith
  have h₇ : |1/x i-y i| ≤ 2*|d| *|y i| := by
    rw [e,abs_div,div_le_iff₀ (abs_pos.mpr hx0)]
    nlinarith [abs_nonneg d]
  refine (mul_le_mul_of_nonneg_right h₇ hp.le).trans ?_
  have h₈ := shift_nat (2*magT (rest h f P)*magT f) h.s
  push_cast at h₈ ⊢
  refine le_trans ?_ h₈
  rw [le_div_iff₀ hp]
  have := mul_le_mul hm' (hfm i) (by positivity) (Nat.cast_nonneg _)
  linarith
theorem inv_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {f P : T} (h₁ : In h M σ y f) (h₂ : In h M σ x P) :
    In h M σ (fun i => 1/x i) (inv h f P) ∧ (good (inv h f P) = true → ∀ i, x i ≠ 0) := by
  have hd := rest_ok hf hσ h₁ h₂
  set D := rest h f P with hD
  have e : inv h f P = cd (Nat.ble (Nat.succ (magT D)) h.u)
    (mul h f (close h (magT D^3/(h.u*(h.u-magT D))+1)
      (mulT h false 1 (linT h false h.u 0 (conT h false h.u 0 (raw 0)) D) D D))) T.bad := rfl
  rw [e]
  cases hb : Nat.ble (Nat.succ (magT D)) h.u
  · exact ⟨trivial,fun hg => absurd hg (by simp [good,Tc,cd])⟩
  have hb' : magT D+1 ≤ h.u := ble_true hb
  have hm := mag_le hσ hd (u_199 hf) (by omega : magT D ≤ h.u)
  have hp : (0:ℝ) < 2^h.s := by positivity
  have hu := u_real hf
  have hlt : ∀ i, |1-y i*x i| < 1 := fun i => by
    have h₃ : (magT D:ℝ)+1 ≤ 2^h.s := by rw [←hu]; exact_mod_cast hb'
    have h₄ := hm i
    exact lt_of_mul_lt_mul_right (by linarith : |1-y i*x i| *2^h.s < 1*2^h.s) hp.le
  have hx0 : ∀ i, x i ≠ 0 := fun i h0 => by
    have := hlt i
    rw [h0] at this
    norm_num at this
  refine ⟨?_,fun _ => hx0⟩
  have c₁ : (1:ℝ)*2^h.s = ((h.u:ℕ):ℝ) := by rw [one_mul,hu]
  have h₃ : In h M σ (fun i => 1/(y i*x i)) (close h (magT D^3/(h.u*(h.u-magT D))+1)
      (mulT h false 1 (linT h false h.u 0 (conT h false h.u 0 (raw 0)) D) D D)) := by
    refine close_ok hf hσ (mulT_ok hf hσ false 1 (linT_ok hσ false (coef_ok c₁) (conT_ok hf false (coef_ok c₁) (raw0 σ)) hd) hd hd) fun i => ?_
    simp only [sg,cond_false]
    set d := 1-y i*x i with hdd
    have h₄ := hlt i
    have h₅ : 0 < 1-|d| := by linarith
    have h₆ : 1-|d| ≤ |1-d| := by
      have := abs_sub_abs_le_abs_sub (1:ℝ) d
      rwa [abs_one] at this
    have h₇ : (1:ℝ)-d ≠ 0 := by
      intro h0; rw [h0,abs_zero] at h₆; linarith
    have e₁ : y i*x i = 1-d := by rw [hdd]; ring
    have e₂ : 1/(1-d)-(0+1*1+1*(1*d)+1*((1:ℕ)*(d*d))) = d^3/(1-d) := by
      rw [eq_div_iff h₇,sub_mul,one_div_mul_cancel h₇]; push_cast; ring
    rw [e₁,e₂,abs_div,abs_pow]
    have h₈ := div_up (magT D^3) (h.u*(h.u-magT D)) (Nat.mul_pos (by omega) (by omega))
    refine le_trans ?_ (h₈.trans (le_of_eq (by push_cast; rfl)))
    rw [Nat.cast_mul,Nat.cast_sub (by omega),hu,Nat.cast_pow]
    have h₉ : (0:ℝ) < 2^h.s-magT D := by
      have : (magT D:ℝ)+1 ≤ 2^h.s := by rw [←hu]; exact_mod_cast hb'
      linarith
    have hm' : |d| *2^h.s ≤ (magT D:ℝ) := hm i
    calc
      |d|^3/|1-d| *2^h.s ≤ |d|^3/(1-|d|)*2^h.s :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) h₅ h₆) hp.le
      _ = (|d| *2^h.s)^3/(2^h.s*(2^h.s-|d| *2^h.s)) := by
        have : (2:ℝ)^h.s-|d| *2^h.s = 2^h.s*(1-|d|) := by ring
        rw [this]
        field_simp
        (try ring)
      _ ≤ _ := by
        refine div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hm' 3) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  refine (mul_ok hf hσ h₁ h₃).congr fun i => ?_
  have hy0 : y i ≠ 0 := fun h0 => by
    have := hlt i
    rw [h0] at this
    norm_num at this
  have := hx0 i
  field_simp
end W21
