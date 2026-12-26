/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V22Exp
public import WitsBenchmark.V21Far_M

@[expose] public section

/-! The shifted observation points of a block and their derivative. -/
namespace W22
open W19 W19.Cube Finset
set_option autoImplicit false
variable {L₀ : ℕ} {ι : Type} {h S : Sh} {M : Marks L₀} {σ x y : ι → ℝ}

theorem sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]
theorem sg_mul_abs (b : Bool) (x : ℝ) : |sg b*x| = |x| := by rw [abs_mul,sg_abs,one_mul]

/-- `exp (∓ n σ/H)`. -/
theorem mesh1_ok {P : Panel} {g : Blk} (hS : S.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (hH : 0 < P.H) (hn : g.n ≤ 8*P.H) (hgm : g.gm < S.s) (neg : Bool) :
    In S M σ (fun i => Real.exp (sg neg*((g.n:ℝ)*σ i/P.H))) (mesh1 S P g neg) := by
  set hw := (g.n <<< (S.s+1))/P.H with hhw
  have hs36 := hS.s
  have hD := hS.D
  have hE := hS.E
  have hEL := hS.E_le
  have hw0 : hw ≤ 2^53 := by
    rw [hhw,Nat.shiftLeft_eq,hs36]
    refine Nat.div_le_of_le_mul ?_
    calc
      _ ≤ 8*P.H*2^(48+1) := Nat.mul_le_mul_right _ hn
      _ = P.H*2^52 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by norm_num)
  have hlim := lim_pos hS
  have hp : (0:ℝ) < 2^S.s := by positivity
  have h1L : 1 ∈ range S.L := mem_range.mpr (by omega)
  set d : ℤ := sgZ neg*hw with hd
  set f : ℕ → ℤ := fun l => if l = 1 then d else 0 with hf
  have abs_d : |d| = hw := by rw [hd,abs_mul,sgZ_abs,one_mul]; simp
  have enc_f : enc S.K S.L f = d*2^S.K := by
    unfold enc
    rw [sum_eq_single 1 (fun l _ hl => by simp [hf,hl]) fun hn => absurd h1L hn]; simp [hf]
  have nrm : norm1 S.L f = hw := by
    unfold norm1
    rw [sum_eq_single 1 (fun l _ hl => by simp [hf,hl]) fun hn => absurd h1L hn]; simp [hf,abs_d]
  have hq : In S M σ (fun i => sg neg*(2*((g.n:ℝ)*σ i/P.H))) (T.mk (cd neg (Nat.sub S.O (Nat.shiftLeft hw S.K)) (Nat.add S.O (Nat.shiftLeft hw S.K))) hw 0 0 1) := by
    refine ⟨by omega,f,fun _ => 0,fun _ => 0,fun l hl => ?_,fun l hl => absurd rfl hl,fun l hl => absurd rfl hl,?_,nrm.le,(norm1_zero _).le,(norm1_zero _).le,fun i => ?_⟩
    · have : l = 1 := by by_contra hn; exact hl (if_neg hn)
      subst this
      exact ⟨by omega,by rw [Nat.mod_eq_of_lt (by omega)]; exact hD⟩
    · have e₁ : enc S.K S.L (fun l => f l+0+0) = d*2^S.K := by rw [←enc_f]; exact enc_congr fun l _ => by ring
      rw [e₁]
      have h₀ : (0:ℤ) ≤ S.O+enc S.K S.L f := O_nonneg hS fun l hl => by
        have h₁ := (norm1_digit (f:=f) hl).trans nrm.le
        have h₂ : (hw:ℤ) < 2^60 := by
          have : hw < 2^60 := by omega
          exact_mod_cast this
        have h₃ : (2:ℤ)^60 ≤ 2^S.k := pow_le_pow_right₀ (by norm_num) (by have := hS.k; omega)
        linarith
      rw [enc_f] at h₀
      cases neg
      · show ((S.O+hw <<< S.K:ℕ):ℤ) = _
        rw [Nat.shiftLeft_eq,hd]; push_cast; simp [sgZ]
      · show ((S.O-hw <<< S.K:ℕ):ℤ) = _
        have e₂ : d*2^S.K = -((hw <<< S.K:ℕ):ℤ) := by rw [Nat.shiftLeft_eq,hd]; push_cast; simp [sgZ]
        rw [e₂] at h₀ ⊢
        omega
    · have e₁ : pair S.L (lane S M (σ i)) f = d*σ i := by
        unfold pair
        rw [sum_eq_single 1 (fun l _ hl => by simp [hf,hl]) fun hn => absurd h1L hn]
        simp only [hf,if_true]
        unfold lane
        rw [Nat.mod_eq_of_lt (by omega),Nat.div_eq_of_lt (by omega)]
        simp [gam]
      rw [e₁,pair_zero]
      have h₁ := div_near (g.n <<< (S.s+1)) P.H hH
      have h₂ : (d:ℝ) = sg neg*hw := by rw [hd]; push_cast; rw [sg_cast]
      have e₂ : sg neg*(2*((g.n:ℝ)*σ i/P.H))*2^S.s-(d*σ i+0+0) = sg neg*((((g.n <<< (S.s+1):ℕ):ℝ)/P.H-hw)*σ i) := by
        rw [h₂,Nat.shiftLeft_eq]; push_cast; ring
      rw [e₂,sg_mul_abs,abs_mul]
      simpa using mul_le_one₀ h₁ (abs_nonneg _) (hσ i)
  have h₁ := expS_ok hS hσ (smul_ok hS hσ hq (half_coef hS (m:=g.gm+1) (by omega))) g.gn g.gm
  refine (h₁ : In S M σ _ (mesh1 S P g neg)).congr fun i => ?_
  congr 1
  rw [pow_succ]; field_simp; (try ring)

/-- One logistic step. -/
theorem stepV_ok (hS : S.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {E f : T} {e : ι → ℝ} (hE : In S M σ e E) (hf : ∃ v, In S M σ v f)
    {t : ℤ} (ht₀ : t ≤ 0) (ht₁ : -(2:ℝ)^62 ≤ t) {v : ℝ} (hv : |v*2^56-t| ≤ 1) :
    In S M σ (fun i => 1/(1+Real.exp v*e i)) (stepV S E f (FR.expI t)) := by
  obtain ⟨w,hw⟩ := hf
  have hI := expI_ok (a:=t) (by rw [abs_le]; exact ⟨ht₁,(by exact_mod_cast ht₀ : (t:ℝ) ≤ 0).trans (by norm_num)⟩)
  rw [←FR.expI_eq] at hI
  set I := FR.expI t
  set ch := I.hi >>> (60-S.s)+2 with hch
  set cl := Nat.pred (I.lo >>> (60-S.s)) with hcl
  have hs36 := hS.s
  set A := Real.exp ((t:ℝ)/2^56) with hA
  have hA0 : 0 < A := Real.exp_pos _
  have hA1 : A ≤ 1 := by
    rw [hA]; apply Real.exp_le_one_iff.mpr
    have : (t:ℝ) ≤ 0 := by exact_mod_cast ht₀
    exact div_nonpos_of_nonpos_of_nonneg this (by positivity)
  have hd : |v-(t:ℝ)/2^56| ≤ 1/2^56 := by
    have e₁ : v-(t:ℝ)/2^56 = (v*2^56-t)/2^56 := by field_simp
    rw [e₁,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^56)]
    exact div_le_div_of_nonneg_right hv (by positivity)
  have hdiff : |Real.exp v-A| *2^48 ≤ 1 := by
    have e₁ : Real.exp v-A = A*(Real.exp (v-(t:ℝ)/2^56)-1) := by
      rw [mul_sub,hA,←Real.exp_add]; ring_nf
    have h₁ := Real.abs_exp_sub_one_le (x:=v-(t:ℝ)/2^56) (hd.trans (by norm_num))
    rw [e₁,abs_mul,abs_of_pos hA0]
    have h₂ : |Real.exp (v-(t:ℝ)/2^56)-1| ≤ 2*(1/2^56) := h₁.trans (by linarith)
    have h₃ : A*|Real.exp (v-(t:ℝ)/2^56)-1| ≤ 1*(2*(1/2^56)) := mul_le_mul hA1 h₂ (abs_nonneg _) (by norm_num)
    exact (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans (by norm_num)
  have k₁ : A*2^48 ≤ ((I.hi >>> (60-S.s):ℕ):ℝ)+1 := by
    have := shift_nat I.hi (60-S.s)
    refine le_trans ?_ this
    rw [le_div_iff₀ (by positivity),hs36]
    calc
      _ = A*2^60 := by ring
      _ ≤ _ := hI.2
  have k₂ : ((I.lo >>> (60-S.s):ℕ):ℝ) ≤ A*2^48 := by
    refine (shift_le _ _).trans ?_
    rw [div_le_iff₀ (by positivity),hs36]
    calc
      _ ≤ A*2^60 := hI.1
      _ = _ := by ring
  have hdiff' : |Real.exp v*2^48-A*2^48| ≤ 1 := by
    rw [←sub_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^48)]; exact hdiff
  have k₃ : (cl:ℝ) ≤ Real.exp v*2^48 := by
    have h₁ := (abs_le.mp hdiff').1
    rcases Nat.eq_zero_or_pos (I.lo >>> (60-S.s)) with h0 | h0
    · rw [hcl,h0]; simp; positivity
    · have : (cl:ℝ)+1 ≤ ((I.lo >>> (60-S.s):ℕ):ℝ) := by
        have : cl+1 ≤ I.lo >>> (60-S.s) := by rw [hcl]; exact (Nat.succ_pred_eq_of_pos h0).le
        exact_mod_cast this
      linarith
  have k₄ : Real.exp v*2^48 ≤ ch := by
    have h₁ := (abs_le.mp hdiff').2
    rw [hch]; push_cast; linarith
  have hcc : cl ≤ ch := by exact_mod_cast k₃.trans k₄
  have hco : |Real.exp v*2^S.s-ch| ≤ ((ch-cl:ℕ):ℝ) := by
    rw [hs36,Nat.cast_sub hcc,abs_le]
    constructor <;> linarith
  refine inv1_ok hS hσ hw (close_ok hS hσ (linT_ok hσ false hco (conT_ok hS false (coef_ok (κ:=1) (by rw [one_mul,u_real hS])) (raw0 σ)) hE) fun i => ?_)
  simp [sg]

theorem lg_eq (u : ℝ) : 1/(1+Real.exp (-u)) = lg u := rfl
theorem lg_eq' (u : ℝ) : 1/(1+Real.exp u) = 1-lg u := by rw [←lg_neg,←lg_eq,neg_neg]

theorem step2_ok (hf : h.Fits L₀) (hS : S.Fits L₀) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1) (neg : Bool) {b q : T} {δ : ℝ} {g u : ι → ℝ}
    (hb : In h M σ (fun _ => δ) b) (hq : In S M σ g q) (hg : ∀ i, (bif neg then 1-g i else g i) = lg (u i))
    {Y J : W} {a₁ a₂ : ι → ℝ} (h₁ : Raw h M σ a₁ Y) (h₂ : Raw h M σ a₂ J) :
    Raw h M σ (fun i => a₁ i+δ*lg (u i)) (step3 h S neg b q Y J).1 ∧ Raw h M σ (fun i => a₂ i+δ*bell (u i)) (step3 h S neg b q Y J).2 := by
  have hq' : In S M σ (fun i => 1-g i) (close S 0 (linT S true S.u 0 (conT S false S.u 0 (raw 0)) q)) :=
    close_ok hS hσ (linT_ok hσ true (coef_ok (κ:=1) (by rw [one_mul,u_real hS])) (conT_ok hS false (coef_ok (κ:=1) (by rw [one_mul,u_real hS])) (raw0 σ)) hq) fun i => by
      simp only [sg,cond_false,cond_true]
      have : 1-g i-(0+1*1+-1*(1*g i)) = 0 := by ring
      rw [this]; simp
  constructor
  · have h₃ : In S M σ (fun i => lg (u i)) (cd neg (close S 0 (linT S true S.u 0 (conT S false S.u 0 (raw 0)) q)) q) := by
      cases neg
      · exact hq.congr hg
      · exact hq'.congr hg
    exact (mulT_ok hf hσ false 1 h₁ (upT_ok hf hS hs h₃) hb).congr fun i => by simp [sg]; ring
  · have h₃ : In S M σ (fun i => bell (u i)) (close S 0 (mulT S false 2 (raw 0) q (close S 0 (linT S true S.u 0 (conT S false S.u 0 (raw 0)) q)))) :=
      close_ok hS hσ (mulT_ok hS hσ false 2 (raw0 σ) hq hq') fun i => by
        have : bell (u i) = 2*(g i*(1-g i)) := by
          unfold bell
          rw [←hg i]
          cases neg <;> simp <;> ring
        rw [this]; simp [sg]
    exact (mulT_ok hf hσ false 1 h₂ (upT_ok hf hS hs h₃) hb).congr fun i => by simp [sg]; ring

theorem exp32 {u : ℝ} (hu : 35 ≤ u) : Real.exp (-u)*2^48 ≤ 1/2 := by
  have h₁ : Real.exp (-u) ≤ Real.exp (-35) := Real.exp_le_exp.mpr (by linarith)
  have h₂ : (2:ℝ)^49 ≤ Real.exp 35 := by
    have h₆ : (2.7:ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    calc
      (2:ℝ)^49 ≤ 2.7^35 := by norm_num
      _ ≤ Real.exp 1^35 := pow_le_pow_left₀ (by norm_num) h₆ _
      _ = _ := by rw [←Real.exp_nat_mul]; norm_num
  have h₇ : Real.exp (-35:ℝ)*Real.exp 35 = 1 := by rw [←Real.exp_add]; simp
  have h₈ := Real.exp_pos (-31)
  nlinarith
theorem lg_big {u : ℝ} (hu : 35 ≤ u) : |lg u-1| *2^48 ≤ 1 ∧ |bell u| *2^48 ≤ 1 := by
  have h₁ := exp32 hu
  have h₂ := lg_pos u
  have h₃ := lg_le u
  have h₄ : 1-lg u ≤ Real.exp (-u) := by
    rw [←lg_neg,←lg_eq,neg_neg,div_le_iff₀ (by positivity)]
    have : Real.exp (-u)*Real.exp u = 1 := by rw [←Real.exp_add]; simp
    nlinarith [Real.exp_pos (-u)]
  constructor
  · rw [abs_sub_comm,abs_of_nonneg (by linarith)]; linarith
  · unfold bell
    rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    nlinarith
theorem lg_small {u : ℝ} (hu : u ≤ -35) : |lg u| *2^48 ≤ 1 ∧ |bell u| *2^48 ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := lg_big (u:=-u) (by linarith)
  rw [lg_neg] at h₁
  have e : bell (-u) = bell u := by unfold bell; rw [lg_neg]; ring
  rw [e] at h₂
  refine ⟨?_,h₂⟩
  have : 1-lg u-1 = -lg u := by ring
  rwa [this,abs_neg] at h₁

/-- What the exponentials of the row part are. -/
structure MeshOK (S : Sh) (M : Marks L₀) (σ ρ : ι → ℝ) (em ep : T) : Prop where
  em : In S M σ (fun i => Real.exp (-ρ i)) em
  ep : In S M σ (fun i => Real.exp (ρ i)) ep
  small : ∀ i, |ρ i| ≤ 8

theorem step1_ok {ρ : ι → ℝ} (hf : h.Fits L₀) (hS : S.Fits L₀) (hs : Scal h S) (hσ : ∀ i, |σ i| ≤ 1) {em ep b : T} (hm : MeshOK S M σ ρ em ep) {δ : ℝ}
    (hb : In h M σ (fun _ => δ) b) (f : List ℤ) {t : ℤ} {v : ℝ} (hv : |v*2^56-t| ≤ 1)
    {Y J : W} {a₁ a₂ : ι → ℝ} (h₁ : Raw h M σ a₁ Y) (h₂ : Raw h M σ a₂ J) :
    Raw h M σ (fun i => a₁ i+δ*lg (v+ρ i)) (step1 h S em ep b f Y J t).1 ∧
      Raw h M σ (fun i => a₂ i+δ*bell (v+ρ i)) (step1 h S em ep b f Y J t).2 := by
  have hs36 := hf.s
  have hu := u_real hf
  have key : ∀ {r : ι → ℝ} {A : W} {a : ι → ℝ} (c : ℕ) (_ : Raw h M σ a A) (_ : ∀ i, |r i*2^h.s-c| ≤ 1),
      Raw h M σ (fun i => a i+δ*r i) (linT h false c 1 A b) := by
    intro r A a c hA hr
    cases A with
    | bad => trivial
    | mk p n mm rm =>
    cases b with
    | bad => trivial
    | mk X u w z r' =>
    -- the coefficient depends on the row; the digits do not
    obtain ⟨t,s₀,s₁,s₂,s₃⟩ := hA.ex
    obtain ⟨a',b',d',sa,sb,sd,hX,na,nb,nd,hx⟩ := hb.ex
    have hmag := InX.mag hσ hb
    refine (put_ok (neg:=false) (x₀:=a) (t:=t) (t':=fun l => (c:ℤ)*(a' l+b' l+d' l)) (v:=fun i => r i*δ) (P:=c*X) (N:=c*h.O) (p:=p) (n:=n)
      (m:=mm+c*(u+w+z)) (r:=rm+(c*r'+1*((u+w+z)+r'))) s₀ s₁ (fun l hl => ?_) ?_ ?_ fun i => ?_ : Raw h M σ _ (linT h false c 1 (W.mk p n mm rm) (T.mk X u w z r'))).congr
      fun i => by simp [sg]; ring
    · have h₀ := right_ne_zero_of_mul hl
      intro h₁ h₂
      by_cases hb : b' l = 0
      · by_cases ha : a' l = 0
        · have := (sd l fun h₃ => h₀ (by rw [ha,hb,h₃]; rfl)).2.1
          omega
        · have := (sa l ha).1
          omega
      · exact (sb l hb).2 h₁ h₂
    · rw [enc_smul]; push_cast; rw [hX]; ring
    · rw [norm1_smul,abs_of_nonneg (Int.natCast_nonneg c)]
      have : norm1 h.L (fun l => a' l+b' l+d' l) ≤ (u:ℤ)+w+z :=
        (norm1_add.trans (add_le_add norm1_add le_rfl)).trans (by linarith)
      push_cast
      exact add_le_add s₂ (mul_le_mul_of_nonneg_left this (Int.natCast_nonneg c))
    · push_cast
      refine add_le_add (s₃ i) ?_
      rw [pair_smul,pair_add,pair_add,Int.cast_natCast]
      have e₁ : r i*δ*2^(2*h.s)-c*(pair h.L (lane h M (σ i)) a'+pair h.L (lane h M (σ i)) b'+pair h.L (lane h M (σ i)) d') =
          c*(δ*2^h.s-(pair h.L (lane h M (σ i)) a'+pair h.L (lane h M (σ i)) b'+pair h.L (lane h M (σ i)) d'))+
          (r i*2^h.s-c)*(δ*2^h.s) := by rw [two_mul,pow_add]; ring
      rw [e₁]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg c)]
        exact mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg c)
      · rw [abs_mul]
        have h₃ := hmag i
        rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^h.s)]
        push_cast at h₃
        exact mul_le_mul (hr i) h₃ (by positivity) (by norm_num)
  have hv' := abs_le.mp hv
  have h40 : (3170534137668829184:ℝ) = 44*2^56 := by norm_num
  cases t with
  | ofNat n =>
    show Raw h M σ _ (cd (Nat.ble n 3170534137668829184) (step3 h S false b (stepV S em (lit S f) (FR.expI (negZ n))) Y J) _).1 ∧
      Raw h M σ _ (cd (Nat.ble n 3170534137668829184) (step3 h S false b (stepV S em (lit S f) (FR.expI (negZ n))) Y J) _).2
    cases hc : Nat.ble n 3170534137668829184
    · have hn : 3170534137668829184 < n := Nat.lt_of_not_ge fun hq => absurd (Nat.ble_eq.mpr hq) (by simp [hc])
      have hn' : (44:ℝ)*2^56 ≤ n := by rw [←h40]; exact_mod_cast hn.le
      have hbig : ∀ i, 35 ≤ v+ρ i := fun i => by
        have := (abs_le.mp (hm.small i)).1
        have h₃ := hv'.1
        simp only [Int.ofNat_eq_coe,Int.cast_natCast] at h₃
        have : 43 ≤ v := by
          have : 43*2^56 ≤ v*2^56 := by linarith
          exact le_of_mul_le_mul_right this (by positivity)
        linarith
      refine ⟨key h.u h₁ fun i => ?_,key 0 h₂ fun i => ?_⟩
      · rw [hu,hs36,←sub_one_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^48)]
        exact (lg_big (hbig i)).1
      · rw [hs36,Nat.cast_zero,sub_zero,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^48)]
        exact (lg_big (hbig i)).2
    · have hn : n ≤ 3170534137668829184 := ble_true hc
      have hn' : (n:ℝ) ≤ 44*2^56 := by rw [←h40]; exact_mod_cast hn
      rw [negZ_eq]
      have hq := stepV_ok hS hσ hm.em ⟨_,lit_ok (M:=M) (σ:=σ) hS f⟩ (t:=-(n:ℤ)) (by simp) (by push_cast; linarith [hn']) (v:=-v) (by
        have e : -v*2^56-((-(n:ℤ):ℤ):ℝ) = -(v*2^56-((Int.ofNat n:ℤ):ℝ)) := by push_cast; simp only [Int.ofNat_eq_coe,Int.cast_natCast]; ring
        rw [e,abs_neg]; exact hv)
      refine step2_ok hf hS hs hσ false hb hq (u:=fun i => v+ρ i) (fun i => ?_) h₁ h₂
      simp only [cond_false]
      have e₁ : -v+-ρ i = -(v+ρ i) := by ring
      rw [←Real.exp_add,←lg_eq,e₁]
  | negSucc n =>
    show Raw h M σ _ (cd (Nat.ble (Nat.succ n) 3170534137668829184) (step3 h S true b (stepV S ep (lit S f) (FR.expI (negZ (Nat.succ n)))) Y J) _).1 ∧
      Raw h M σ _ (cd (Nat.ble (Nat.succ n) 3170534137668829184) (step3 h S true b (stepV S ep (lit S f) (FR.expI (negZ (Nat.succ n)))) Y J) _).2
    have ecast : ((Int.negSucc n:ℤ):ℝ) = -((n:ℝ)+1) := by rw [Int.negSucc_eq]; push_cast; ring
    cases hc : Nat.ble (Nat.succ n) 3170534137668829184
    · have hn : 3170534137668829184 < n+1 := Nat.lt_of_not_ge fun hq => absurd (Nat.ble_eq.mpr hq) (by simp [hc])
      have hn' : (44:ℝ)*2^56 ≤ n+1 := by rw [←h40]; exact_mod_cast hn.le
      have hbig : ∀ i, v+ρ i ≤ -35 := fun i => by
        have := (abs_le.mp (hm.small i)).2
        have h₃ := hv'.2
        rw [ecast] at h₃
        have : v ≤ -43 := by
          have : v*2^56 ≤ -43*2^56 := by linarith
          exact le_of_mul_le_mul_right this (by positivity)
        linarith
      refine ⟨key 0 h₁ fun i => ?_,key 0 h₂ fun i => ?_⟩
      · rw [hs36,Nat.cast_zero,sub_zero,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^48)]
        exact (lg_small (hbig i)).1
      · rw [hs36,Nat.cast_zero,sub_zero,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^48)]
        exact (lg_small (hbig i)).2
    · have hn : n+1 ≤ 3170534137668829184 := ble_true hc
      have hn' : (n:ℝ)+1 ≤ 44*2^56 := by rw [←h40]; exact_mod_cast hn
      have e : negZ (Nat.succ n) = Int.negSucc n := rfl
      rw [e]
      have hq := stepV_ok hS hσ hm.ep ⟨_,lit_ok (M:=M) (σ:=σ) hS f⟩ (t:=Int.negSucc n) (Int.negSucc_lt_zero n).le (by rw [ecast]; linarith) (v:=v) hv
      refine step2_ok hf hS hs hσ true hb hq (u:=fun i => v+ρ i) (fun i => ?_) h₁ h₂
      simp only [cond_true]
      rw [←Real.exp_add,lg_eq']
      ring

theorem steps_ok {S₀ : Shape} {M : Marks S₀.L} {ρ : ι → ℝ} (hf : h.Fits S₀.L) (hnb : h.nb ≠ 0) (hS : S.Fits S₀.L) (hs : Scal h S) (hS₀ : S₀.Fits) {f : Fm} (hF : FmFits h f S₀)
    (hσ : ∀ i, |σ i| ≤ 1) {em ep : T} (hm : MeshOK S M σ ρ em ep) {c : ℤ} {v₀ : ℝ} (hc : |v₀*2^56-c| ≤ 1) (l : List (ℤ × Q)) :
    ∀ {δ : ℕ → ℝ} (_ : HasS S₀ M δ l) (fs : List (List ℤ)) {Y J : W} {a₁ a₂ : ι → ℝ} (_ : Raw h M σ a₁ Y) (_ : Raw h M σ a₂ J),
      Raw h M σ (fun i => a₁ i+stepSum lg ((v₀+ρ i)/2) δ l) (steps h S em ep c (mapL (fun s => (s.1,ofQ h f S₀ s.2)) l) fs Y J).1 ∧
      Raw h M σ (fun i => a₂ i+stepSum bell ((v₀+ρ i)/2) δ l) (steps h S em ep c (mapL (fun s => (s.1,ofQ h f S₀ s.2)) l) fs Y J).2 := by
  induction l with
  | nil => intro δ _ fs Y J a₁ a₂ h₁ h₂; exact ⟨h₁.congr fun i => by simp [stepSum],h₂.congr fun i => by simp [stepSum]⟩
  | cons s l ih =>
    intro δ hδ fs Y J a₁ a₂ h₁ h₂
    have hv : |(v₀-(s.1:ℝ)/2^56)*2^56-(FR.sub c s.1:ℤ)| ≤ 1 := by
      rw [FR.sub_eq]
      have : (v₀-(s.1:ℝ)/2^56)*2^56-((c-s.1:ℤ):ℝ) = v₀*2^56-c := by push_cast; field_simp; ring
      rw [this]; exact hc
    obtain ⟨h₃,h₄⟩ := step1_ok hf hS hs hσ hm (ofQ_ok hf hnb hS₀ hF hδ.1) (fs.headD []) hv h₁ h₂
    obtain ⟨h₅,h₆⟩ := ih hδ.2 fs.tail h₃ h₄
    have e : ∀ i, 2*((v₀+ρ i)/2)-(s.1:ℝ)/2^56 = v₀-(s.1:ℝ)/2^56+ρ i := fun i => by ring
    refine ⟨h₅.congr fun i => ?_,h₆.congr fun i => ?_⟩
    · simp only [stepSum]; rw [e i]; ring
    · simp only [stepSum]; rw [e i]; ring

/-- All rows of a block. -/
theorem shiftT_ok {P : Panel} {M : Marks P.S.L} {f : Fm} {g : Blk} (hf : h.Fits P.S.L) (hnb : h.nb ≠ 0) (hS : S.Fits P.S.L) (hs : Scal h S) (hS₀ : P.S.Fits)
    (hF : FmFits h f P.S) (hσ : ∀ i, |σ i| ≤ 1) (hH : 0 < P.H) (hn : g.n ≤ 8*P.H) (hgm : g.gm < h.s) {j : ι → ℤ}
    (hj : ∀ i, 2*(j i:ℝ) = (2*g.j0+g.n-1)+g.n*σ i) {e₀ : ℝ} {δ : ℕ → ℝ} (h₀ : Mem P.S M 56 e₀ P.base) (hδ : HasS P.S M δ P.steps) :
    Raw h M σ (fun i => shiftY P e₀ δ (j i)) (shiftT h S P (panT h f P) g).1 ∧
    Raw h M σ (fun i => shiftJ P δ (j i)) (shiftT h S P (panT h f P) g).2 := by
  have hsS : S.s = h.s := by rw [hf.s,hS.s]
  have hu := u_real hf
  have hHr : (0:ℝ) < P.H := by exact_mod_cast hH
  have e2 : ((c2 g:ℤ):ℝ) = 2*g.j0+g.n-1 := by
    unfold c2
    rw [FR.sub_eq,addZ_eq,mulZ_eq]
    push_cast
    simp
  have hm : MeshOK S M σ (fun i => (g.n:ℝ)*σ i/P.H) (mesh1 S P g true) (mesh1 S P g false) := by
    refine ⟨(mesh1_ok hS hσ hH hn (by omega) true).congr fun i => ?_,(mesh1_ok hS hσ hH hn (by omega) false).congr fun i => ?_,fun i => ?_⟩
    · simp [sg]
    · simp [sg]
    · rw [abs_div,abs_mul,abs_of_pos hHr,div_le_iff₀ hHr,abs_of_nonneg (Nat.cast_nonneg _)]
      have h₁ : (g.n:ℝ) ≤ 8*P.H := by exact_mod_cast hn
      have := mul_le_mul h₁ (hσ i) (abs_nonneg _) (by positivity)
      linarith
  have hx : In h M σ (fun i => (j i:ℝ)/P.H) (upT h S (rowX S P g)) := by
    refine upT_ok hf hS hs (padT_ok (lit_ok hS _) fun i => ?_)
    set l := [FR.div (mulZ (c2 g) (Int.ofNat S.u)) (Int.ofNat (Nat.mul 2 P.H)),Int.ofNat (Nat.div (Nat.shiftLeft g.n S.s) (Nat.mul 2 P.H))] with hl
    have e₁ : litV l (σ i) = (((c2 g*(S.u:ℤ))/((2*P.H:ℕ):ℤ):ℤ):ℝ)+((g.n <<< S.s/(2*P.H):ℕ):ℝ)*σ i := by
      rw [hl]
      unfold litV
      simp only [List.length_cons,List.length_nil,sum_range_succ,range_zero,sum_empty]
      rw [FR.div_eq,mulZ_eq]
      simp
      exact Or.inl rfl
    have h₁ := floor_div (c2 g*(S.u:ℤ)) (N:=2*P.H) (by omega)
    have h₂ := div_near (g.n <<< S.s) (2*P.H) (by omega)
    rw [e₁]
    have hp : (0:ℝ) < 2^S.s := by positivity
    have e₂ : ((j i:ℝ)/P.H-((((c2 g*(S.u:ℤ))/((2*P.H:ℕ):ℤ):ℤ):ℝ)+((g.n <<< S.s/(2*P.H):ℕ):ℝ)*σ i)/2^S.s)*2^S.s =
        (((c2 g*(S.u:ℤ):ℤ):ℝ)/((2*P.H:ℕ):ℝ)-(((c2 g*(S.u:ℤ))/((2*P.H:ℕ):ℤ):ℤ):ℝ))+
        (((g.n <<< S.s:ℕ):ℝ)/((2*P.H:ℕ):ℝ)-((g.n <<< S.s/(2*P.H):ℕ):ℝ))*σ i := by
      have h₃ : (j i:ℝ) = ((c2 g:ℤ):ℝ)/2+g.n*σ i/2 := by rw [e2]; linarith [hj i]
      have h₄ : ((S.u:ℕ):ℝ) = 2^S.s := u_real hS
      rw [h₃,Nat.shiftLeft_eq]
      generalize (((c2 g*(S.u:ℤ))/((2*P.H:ℕ):ℤ):ℤ):ℝ) = A
      generalize ((g.n*2^S.s/(2*P.H):ℕ):ℝ) = B
      push_cast
      rw [h₄]
      field_simp
      (try ring)
    rw [←abs_of_pos hp,←abs_mul,abs_of_pos hp,e₂]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_one₀ h₂ (abs_nonneg _) (hσ i)
    push_cast at h₁ this ⊢
    linarith
  have c₁ : (1:ℝ)*2^h.s = ((h.u:ℕ):ℝ) := by rw [one_mul,hu]
  have hA := linT_ok hσ false (coef_ok c₁) (linT_ok hσ false (coef_ok c₁) (raw0 σ) hx) (ofQ_ok (f:=f) hf hnb hS₀ hF h₀)
  have hB := conT_ok (σ:=σ) (M:=M) hf false (coef_ok c₁) (raw0 σ)
  have hc : |((c2 g:ℤ):ℝ)/P.H*2^56-(FR.div (mulZ (c2 g) (Int.ofNat 72057594037927936)) (Int.ofNat P.H):ℤ)| ≤ 1 := by
    rw [FR.div_eq,mulZ_eq]
    have h₁ := floor_div (c2 g*72057594037927936) hH
    have e : ((c2 g:ℤ):ℝ)/P.H*2^56 = ((c2 g*72057594037927936:ℤ):ℝ)/P.H := by push_cast; ring
    rw [e]
    exact h₁
  obtain ⟨h₁,h₂⟩ := steps_ok hf hnb hS hs hS₀ hF hσ hm hc P.steps hδ g.fs hA hB
  have ej : ∀ i, (((c2 g:ℤ):ℝ)/P.H+(g.n:ℝ)*σ i/P.H)/2 = (j i:ℝ)/P.H := fun i => by
    rw [e2,←add_div,←hj i]; ring
  refine ⟨h₁.congr fun i => ?_,h₂.congr fun i => ?_⟩
  · unfold shiftY; rw [ej i]; simp [sg]; ring
  · unfold shiftJ; rw [ej i]; simp [sg]
end W22
