/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.N17B

@[expose] public section

/-! Fast E.17: the losses and the source part in natural numbers. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Col (seqN seqN_eq BT colV claim)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {G : Book} {TT : ℝ → ℝ} {a p q κ : ℝ} {C : FN} {x : Env} {c₁ c₂ : ℕ}

theorem rn_mul_up (a b : ℕ) : rn a*rn b ≤ rn ((a*b+2097151999)/2097152000) := by
  have h : ((a*b:ℕ):ℝ)/(2097152000:ℕ) ≤ (((a*b+2097151999)/2097152000:ℕ):ℝ) := div_up (by norm_num)
  push_cast at h
  unfold rn
  calc _ = (a:ℝ)*b/2097152000/2097152000 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
theorem rn_mul_dn (a b : ℕ) : rn (a*b/2097152000) ≤ rn a*rn b := by
  have h : ((a*b/2097152000:ℕ):ℝ) ≤ ((a*b:ℕ):ℝ)/(2097152000:ℕ) := div_dn _ _
  push_cast at h
  unfold rn
  calc _ ≤ (a:ℝ)*b/2097152000/2097152000 := div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
    _ = _ := by ring
theorem rn_frac_up (a : ℕ) {d : ℕ} (hd : 0 < d) : (a:ℝ)/d ≤ rn ((a*2097152000+(d-1))/d) := by
  have h := div_up (n:=a*2097152000) hd
  unfold rn
  rw [le_div_iff₀ (by norm_num)]
  refine le_trans (le_of_eq ?_) h
  push_cast;ring
theorem rn_frac_dn (a d : ℕ) : rn (a*2097152000/d) ≤ (a:ℝ)/d := by
  have h := div_dn (a*2097152000) d
  unfold rn
  rw [div_le_iff₀ (by norm_num)]
  refine h.trans (le_of_eq ?_)
  push_cast;ring
theorem rn_sub_le {a b : ℕ} {y : ℝ} (h : rn a-rn b ≤ y) (h₀ : 0 ≤ y) : rn (a-b) ≤ y := by
  rcases le_total b a with hh|hh
  · rw [rn_sub hh];exact h
  rw [Nat.sub_eq_zero_of_le hh]
  exact (by norm_num [rn] : rn 0 ≤ 0).trans h₀
theorem rn_half_up (g : ℕ) : rn g/2 ≤ rn ((g+1)/2) := by
  have : (g:ℝ) ≤ 2*(((g+1)/2:ℕ):ℝ) := by exact_mod_cast (by omega : g ≤ 2*((g+1)/2))
  unfold rn;linarith
theorem rn_half_dn (g : ℕ) : rn (g/2) ≤ rn g/2 := by
  have : 2*((g/2:ℕ):ℝ) ≤ g := by exact_mod_cast (by omega : 2*(g/2) ≤ g)
  unfold rn;linarith
theorem Qp (x : ℝ) : 0 < Q₀ x := Geo.tpos _ _

/-! ### The survival numbers of the interval -/
theorem FB.hQa (f : FB C x c₁ c₂) (t : Tail κ) : κ*Q₀ (rn c₁) ≤ C.Qa := by rw [f.Qa];exact t.hi c₁
theorem FB.hQb (f : FB C x c₁ c₂) (t : Tail κ) : (C.Qb:ℝ) ≤ κ*Q₀ (rn c₁) := by rw [f.Qb];exact t.lo c₁
theorem FB.hQc (f : FB C x c₁ c₂) (t : Tail κ) : κ*Q₀ (rn c₂) ≤ C.Qc := by rw [f.Qc];exact t.hi c₂
theorem FB.hQd (f : FB C x c₁ c₂) (t : Tail κ) : (C.Qd:ℝ) ≤ κ*Q₀ (rn c₂) := by rw [f.Qd];exact t.lo c₂
theorem FB.lo (f : FB C x c₁ c₂) : rd x.k.c.lo = rn c₁ := by rw [f.c₁e,rn_rd]
theorem FB.hi (f : FB C x c₁ c₂) : rd x.k.c.hi = rn c₂ := by rw [f.c₂e,rn_rd]
theorem FB.pos (f : FB C x c₁ c₂) {s : Spot G TT a p q} (kn : Known s x.k) : p ∈ Icc (rn c₁) (rn c₂) := by
  have := kn.pos
  rw [←f.lo,←f.hi];exact this
theorem FB.prior (f : FB C x c₁ c₂) (t : Tail κ) {L : ℕ} (h : L ≤ C.m₂) : priorRatio (rn c₂-rn L) (rn c₂) ≤ rn C.Bm := by
  have h₁ := t.hiB c₂ C.m₂ (by have := f.n₂;omega)
  have h₂ : (qhB ((C.cx-C.m₂)/1048576):ℝ)*2097152000 ≤ (C.Bm+2097152000)*C.Qd := by exact_mod_cast f.pr
  rw [f.cx] at h₂
  have h₃ := f.hQd t
  have h₄ : Q₀ (rn c₂-rn L) ≤ Q₀ (rn c₂-rn C.m₂) := tail_anti (by linarith only [rn_mono h])
  have h₅ := Qp (rn c₂)
  have h₆ : (0:ℝ) ≤ C.Bm := Nat.cast_nonneg _
  unfold priorRatio
  rw [div_le_iff₀ h₅]
  have h₇ : κ*(Q₀ (rn c₂-rn C.m₂)*2097152000) ≤ κ*((C.Bm+2097152000)*Q₀ (rn c₂)) := by
    have := mul_le_mul_of_nonneg_left h₃ (by linarith only [h₆] : (0:ℝ) ≤ C.Bm+2097152000)
    linarith only [this,h₂,h₁]
  have h₈ := le_of_mul_le_mul_left h₇ t.pos
  have e : rn C.Bm*Q₀ (rn c₂) = C.Bm*Q₀ (rn c₂)/2097152000 := by unfold rn;ring
  rw [e,le_div_iff₀ (by norm_num)]
  linarith only [h₈,mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 2097152000)]
theorem FB.Bs' (f : FB C x c₁ c₂) : rn C.Bm ≤ 7*10^6 := (rn_mono f.Bs).trans (by unfold rn;norm_num)

/-! ### Losses -/
theorem gridL {g : ℕ} (h : 8808038400 ≤ g) : 4194304*(g/4194304) ≤ g ∧ 8808038400 ≤ 4194304*(g/4194304) := by omega
theorem sepN_ok {g s : ℕ} {z : ℤ} (h : (s:ℤ) = max 8808038400 (z-1048576000)-1048576000) {y : ℝ} (hy : rn g ≤ y) :
    rn (sepN g s) ≤ separation y (rd z) := by
  have e : ((sepN g s:ℕ):ℤ) = sep g z := by
    unfold sepN sep
    change ((17616076800+(g+s-17616076800):ℕ):ℤ) = _
    rw [nmax,Nat.cast_max,Nat.cast_add,h]
    congr 1
    ring
  rw [←rn_rd,e,sep_ok]
  refine separation_le ?_ le_rfl
  rw [rn_rd];exact hy
theorem sep_big (y z : ℝ) : 8.4 ≤ separation y z := le_max_left _ _
theorem jump_nat (f : FB C x c₁ c₂) {g : ℕ} (hg : 8808038400 ≤ g) {y : ℝ} (hy : rn g ≤ y) :
    rn (C.j₁+(g-C.j₂-C.j₁)-545259520) ≤ baseJump (rn c₁) y-0.26 := by
  have h₁ := f.j₁
  have h₂ := f.j₂
  have h₃ : 8808038400 ≤ C.j₁ := by split_ifs at h₁ <;> omega
  have h₄ : C.j₂ ≤ g := by split_ifs at h₂ <;> omega
  have e : ((C.j₁+(g-C.j₂-C.j₁):ℕ):ℤ) = jump x.k.c.lo g := by
    rw [nmax,Nat.cast_max,Nat.cast_sub h₄,h₁,h₂];rfl
  have k : rn 545259520 = 0.26 := by norm_num [rn]
  rw [rn_sub (by rw [nmax];exact (by omega : 545259520 ≤ C.j₁).trans (le_max_left _ _)),k,←rn_rd,e,jump_ok,f.lo]
  refine sub_le_sub_right (jump_le le_rfl ?_) _
  rw [rn_rd];exact hy
theorem jump_big (l g : ℝ) : 4.2 ≤ baseJump l g := le_max_of_le_left (by split <;> norm_num)
theorem eps_le : (10:ℝ)^(-11:ℤ) ≤ rn 1 := by norm_num [rn]

/-- The prior mass of the box. -/
theorem FB.mBd_ok (f : FB C x c₁ c₂) (t : Tail κ) {L qx : ℕ} (h : L ≤ C.m₂) (hq : qx = qhB ((c₂+137438953472-L)/1048576)) :
    priorRatio (rn c₂-rn L) (rn c₂) ≤ rn (mBd C qx) := by
  unfold mBd
  change _ ≤ rn (C.Bm-(C.Bm-(ce₁ (qx*2097152000) C.Qd-2097152000)))
  rw [nmin,rn_min]
  refine le_min (f.prior t h) ?_
  have h₁ := t.hiB c₂ L (by have := f.n₂;omega)
  rw [←hq] at h₁
  have pd : (0:ℝ) < C.Qd := by exact_mod_cast f.pd
  have h₂ : Q₀ (rn c₂-rn L)/Q₀ (rn c₂) ≤ (qx:ℝ)/C.Qd := by
    rw [←mul_div_mul_left (Q₀ (rn c₂-rn L)) _ t.pos.ne']
    exact div_le_div₀ (Nat.cast_nonneg _) h₁ pd (f.hQd t)
  have h₃ : (qx:ℝ)/C.Qd ≤ rn (ce₁ (qx*2097152000) C.Qd) := rn_frac_up qx f.pd
  have h₄ := rn_sub_ge (ce₁ (qx*2097152000) C.Qd) 2097152000
  have h₅ : rn 2097152000 = 1 := by norm_num [rn]
  unfold priorRatio
  rw [sub_div,div_self (Qp _).ne']
  linarith only [h₂,h₃,h₄,h₅]
theorem mBd_le (qx : ℕ) : mBd C qx ≤ C.Bm := Nat.sub_le _ _
theorem ded_ok (f : FB C x c₁ c₂) (num : x.k.Num) {Bn g₁ g₂ : ℕ} (hg : 8808038400 ≤ g₁) {b j : ℝ} (b₀ : 0 ≤ b) (j₀ : 0 ≤ j)
    (b₁ : b ≤ rn Bn) (j₁ : j ≤ 1) :
    contactLoss (rn g₂) (rn Bn) 1 (baseJump (rn c₁) (rn g₁))+
      exteriorLoss (rn c₂) (min (separation (rn g₁) (rd x.k.gl)) (separation (rn g₁) (rd x.k.gr)))+
      outsideBox j (rn g₁) (rn g₂)+outsideBox b (rn g₁) (rn g₂)+10^(-11:ℤ) ≤
    rn ((g₂+2097152000)*((Bn+2097152000)*lsA C (g₁/4194304))/202824096036516704239472512860160000+lsB C (g₁/4194304)) := by
  obtain ⟨h₁,h₂⟩ := gridL hg
  set g := 4194304*(g₁/4194304) with hgd
  have hy := rn_mono h₁
  -- the three tables
  have k₁ := kap_le (by linarith only [jump_big (rn c₁) (rn g₁)]) (jump_nat f h₂ hy)
  have g4 : 4.2 ≤ rn g₁ := le_trans (by norm_num [rn]) (rn_mono hg)
  have k₂ := cap_le g4 hy
  have sL := sepN_ok f.sl hy
  have sR := sepN_ok f.sr hy
  have k₃ : 25*((min (separation (rn g₁) (rd x.k.gl)) (separation (rn g₁) (rd x.k.gr))-0.131)^2+3)*
      bell (min (separation (rn g₁) (rd x.k.gl)) (separation (rn g₁) (rd x.k.gr))-0.131) ≤
      (extN (mnE (sepN g C.sl) (sepN g C.sr)):ℝ)/2^80 := by
    refine ext_le (le_min (sep_big _ _) (sep_big _ _)) ?_
    unfold mnE
    change rn (sepN g C.sl-(sepN g C.sl-sepN g C.sr)) ≤ _
    rw [nmin,rn_min]
    exact min_le_min sL sR
  have hE := num.E
  rw [f.hi,f.E,rn_rd] at hE
  -- numbers
  have eA : lsA C (g₁/4194304) = (1000*kapN (C.j₁+(g-C.j₂-C.j₁)-545259520)+1451*capN g) := rfl
  have eB : lsB C (g₁/4194304) = (C.E*extN (mnE (sepN g C.sl) (sepN g C.sr))+1208925819614629174706175)/1208925819614629174706176+2 := rfl
  rw [eA,eB]
  set K := kapN (C.j₁+(g-C.j₂-C.j₁)-545259520)
  set P := capN g
  set X := extN (mnE (sepN g C.sl) (sepN g C.sr))
  have n₁ := div_lt (n:=(g₂+2097152000)*((Bn+2097152000)*(1000*K+1451*P))) (d:=202824096036516704239472512860160000) (by norm_num)
  have n₂ : ((C.E*X:ℕ):ℝ)/(1208925819614629174706176:ℕ) ≤ (((C.E*X+1208925819614629174706175)/1208925819614629174706176:ℕ):ℝ) := div_up (by norm_num)
  generalize (g₂+2097152000)*((Bn+2097152000)*(1000*K+1451*P))/202824096036516704239472512860160000 = N₁ at n₁ ⊢
  generalize (C.E*X+1208925819614629174706175)/1208925819614629174706176 = N₂ at n₂ ⊢
  have hA : 0 ≤ rn g₂+1 := by have := rn_nn g₂;linarith only [this]
  have hB : 0 ≤ rn Bn+1 := by have := rn_nn Bn;linarith only [this]
  have hq : 0 < Q₀ (rn c₂) := Qp _
  -- the three real bounds
  have r₁ : contactLoss (rn g₂) (rn Bn) 1 (baseJump (rn c₁) (rn g₁)) ≤ (rn g₂+1)*(rn Bn+1)/0.08*((K:ℝ)/2^80) := by
    rw [contactLoss,mul_assoc (_/0.08)]
    exact mul_le_mul_of_nonneg_left k₁ (by positivity)
  have r₂ : exteriorLoss (rn c₂) (min (separation (rn g₁) (rd x.k.gl)) (separation (rn g₁) (rd x.k.gr))) ≤ (X:ℝ)/2^80*rn C.E := by
    rw [exteriorLoss,div_eq_mul_one_div]
    exact mul_le_mul k₃ hE (by positivity) (by positivity)
  have r₃ : outsideBox j (rn g₁) (rn g₂)+outsideBox b (rn g₁) (rn g₂) ≤ (rn Bn+1)*(rn g₂+1)*1.451/0.08*((P:ℝ)/2^80) := by
    rw [outsideBox,outsideBox,←add_mul,show j*(rn g₂+1)*1.451/0.08+b*(rn g₂+1)*1.451/0.08 =
      (b+j)*(rn g₂+1)*1.451/0.08 by ring]
    refine (mul_le_mul_of_nonneg_left k₂ (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add b₁ j₁) hA)
      (by norm_num)) (by norm_num)
  have e₁ : (rn g₂+1)*(rn Bn+1)/0.08*((K:ℝ)/2^80)+(rn Bn+1)*(rn g₂+1)*1.451/0.08*((P:ℝ)/2^80) =
      (((g₂+2097152000)*((Bn+2097152000)*(1000*K+1451*P)):ℕ):ℝ)/(202824096036516704239472512860160000:ℕ)/2097152000 := by
    unfold rn;push_cast;ring
  have e₂ : (X:ℝ)/2^80*rn C.E = ((C.E*X:ℕ):ℝ)/(1208925819614629174706176:ℕ)/2097152000 := by
    unfold rn;push_cast;ring
  have e₃ : rn (N₁+(N₂+2)) = ((N₁:ℝ)+1)/2097152000+(N₂:ℝ)/2097152000+rn 1 := by unfold rn;push_cast;ring
  have h₃ := div_le_div_of_nonneg_right n₁ (by norm_num : (0:ℝ) ≤ 2097152000)
  have h₄ := div_le_div_of_nonneg_right n₂ (by norm_num : (0:ℝ) ≤ 2097152000)
  rw [e₃]
  rw [←e₁] at h₃
  rw [←e₂] at h₄
  have k := add_le_add (add_le_add (add_le_add r₁ r₂) r₃) eps_le
  exact le_trans (le_of_eq (by ring)) (k.trans ((le_of_eq (by ring)).trans (add_le_add (add_le_add h₃ h₄) (le_refl (rn 1)))))

theorem far_real {R D : ℝ} {q d : ℕ} (hD : 8.4 ≤ D) (hd : rn d ≤ D) (hq : √R ≤ rn q) : omittedMass R D ≤ rn (far₁ q d) := by
  have h₁ := far_le hD hd
  have hp : 0 ≤ 8.84*Real.exp (-D^2/8)*farPolynomial (D+1) := by
    have : 0 ≤ D := by linarith only [hD]
    unfold farPolynomial;positivity
  have h₂ : ((q*farN d:ℕ):ℝ)/(1208925819614629174706176:ℕ) ≤ ((far₁ q d:ℕ):ℝ) := div_up (by norm_num)
  have h₃ := div_le_div_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 2097152000)
  rw [omittedMass,show 8.84*√R*Real.exp (-D^2/8)*farPolynomial (D+1) = √R*(8.84*Real.exp (-D^2/8)*farPolynomial (D+1)) by ring]
  refine (mul_le_mul hq h₁ hp ((Real.sqrt_nonneg _).trans hq)).trans (le_trans (le_of_eq ?_) h₃)
  unfold rn;push_cast;ring

theorem add_ok (f : FB C x c₁ c₂) (num : x.k.Num) (hK : 0 ≤ rd x.k.K) {g₁ g₂ L₁ R₁ : ℕ} (hg : 8808038400 ≤ g₁) (hL : C.m₁ ≤ L₁) (hR : C.m₃ ≤ R₁)
    {B J : ℝ} (B₀ : 0 ≤ B) (J₀ : 0 ≤ J) (B₁ : B ≤ rn C.Bm) {M : ℕ} (hM : B+J ≤ rn M) :
    contactLoss (rn g₂) B J (rn g₁-1)+
      (omittedMass (priorRatio (rn c₂-rn L₁-rd x.k.K) (rn c₂-rn L₁)*(1+B)) (separation (rn g₁) (rd x.k.gl))+
        omittedMass (1/Q₀ (rn c₂)) (separation (rn g₁) (rd x.k.gl)+4.2)+
        omittedMass (B*ratioQ (rn c₁) (rn c₁+rn R₁)) (separation (rn g₁) (rd x.k.gr)))+10^(-11:ℤ) ≤
    rn ((g₂+2097152000)*(M*hsA (g₁/4194304))/5070602400912917605986812821504000+hsB C (g₁/4194304)) := by
  obtain ⟨h₁,h₂⟩ := gridL hg
  set g := 4194304*(g₁/4194304) with hgd
  have hy := rn_mono h₁
  have g4 : 4.2 ≤ rn g₁ := le_trans (by norm_num [rn]) (rn_mono hg)
  have k₀ : rn (g-2642411520) ≤ rn g₁-1-0.26 := by
    rw [rn_sub (by omega)]
    have : rn 2642411520 = 1.26 := by norm_num [rn]
    rw [this];linarith only [hy]
  have k₁ := kap_le (by linarith only [g4]) k₀
  have sL := sepN_ok f.sl hy
  have sR := sepN_ok f.sr hy
  have q₁ := num.far (rn L₁) (by rw [f.m₁,rn_rd];exact rn_mono hL)
  have q₂ := num.top
  have q₃ := num.next (rn R₁) (by rw [f.m₃,rn_rd];exact rn_mono hR)
  rw [f.hi,f.Bm,f.q₁,rn_rd,rn_rd] at q₁
  rw [f.hi,f.q₂,rn_rd] at q₂
  rw [f.lo,f.Bm,f.q₃,rn_rd,rn_rd] at q₃
  have p₀ : 0 ≤ priorRatio (rn c₂-rn L₁-rd x.k.K) (rn c₂-rn L₁) :=
    div_nonneg (sub_nonneg.mpr (tail_anti (by linarith only [hK]))) (Qp _).le
  have q₁ := (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) B₁) p₀)).trans q₁
  have q₃ : √(B*ratioQ (rn c₁) (rn c₁+rn R₁)) ≤ _ := (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right B₁ (div_pos (Qp _) (Qp _)).le)).trans q₃
  have b₁ := far_real (sep_big _ _) sL q₁
  have b₂ := far_real (D:=separation (rn g₁) (rd x.k.gl)+4.2) (d:=sepN g C.sl+8808038400) (by linarith only [sep_big (rn g₁) (rd x.k.gl)])
    (by rw [rn_add,show rn 8808038400 = 4.2 by norm_num [rn]];linarith only [sL]) q₂
  have b₃ := far_real (sep_big _ _) sR q₃
  have eA : hsA (g₁/4194304) = 25*kapN (g-2642411520) := rfl
  have eB : hsB C (g₁/4194304) = far₁ C.q₁ (sepN g C.sl)+far₁ C.q₂ (sepN g C.sl+8808038400)+far₁ C.q₃ (sepN g C.sr)+2 := rfl
  rw [eA,eB]
  set K := kapN (g-2642411520)
  have n₁ := div_lt (n:=(g₂+2097152000)*(M*(25*K))) (d:=5070602400912917605986812821504000) (by norm_num)
  generalize (g₂+2097152000)*(M*(25*K))/5070602400912917605986812821504000 = N₁ at n₁ ⊢
  have hA : 0 ≤ rn g₂+1 := by have := rn_nn g₂;linarith only [this]
  have hB : 0 ≤ rn C.Bm+1 := by have := rn_nn C.Bm;linarith only [this]
  have r₁ : contactLoss (rn g₂) B J (rn g₁-1) ≤ (rn g₂+1)*rn M/0.08*((K:ℝ)/2^80) := by
    rw [contactLoss,mul_assoc (_/0.08)]
    refine (mul_le_mul_of_nonneg_left k₁ (by positivity)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM hA) (by norm_num)
  have e₁ : (rn g₂+1)*rn M/0.08*((K:ℝ)/2^80) =
      (((g₂+2097152000)*(M*(25*K)):ℕ):ℝ)/(5070602400912917605986812821504000:ℕ)/2097152000 := by
    unfold rn;push_cast;ring
  have h₃ := div_le_div_of_nonneg_right n₁ (by norm_num : (0:ℝ) ≤ 2097152000)
  have e₃ : ∀ a b c : ℕ, rn (N₁+(a+b+c+2)) = ((N₁:ℝ)+1)/2097152000+(rn a+rn b+rn c)+rn 1 := fun a b c => by unfold rn;push_cast;ring
  rw [e₃]
  rw [←e₁] at h₃
  exact add_le_add (add_le_add (r₁.trans h₃) (add_le_add (add_le_add b₁ b₂) b₃)) eps_le

/-! ### The source part -/
theorem src_up (f : FB C x c₁ c₂) (t : Tail κ) {s : Spot G TT a p q} (kn : Known s x.k) (hP : 0 ≤ x.k.piece.lo) {R₁ : ℕ} (hR : rn R₁ ≤ q-p) {S : ℕ}
    (hS : S = (((qhP ((c₁+R₁)/1048576)*2097152000+(C.Qb-1))/C.Qb)*C.P₂+2097151999)/2097152000) :
    averageForce classical TT p-(stats TT a p q).dr+32.768 ≤ rn S+rn C.t₂ := by
  obtain ⟨y,⟨y₁,y₂⟩,he⟩ := kn.src
  change rd x.k.piece.lo ≤ y at y₁
  change y ≤ rd x.k.piece.hi at y₂
  rw [f.P₂,rn_rd] at y₂
  have hy := (rd_nonneg hP).trans y₁
  have hp := f.pos kn
  have h₁ : forwardQ (stats TT a p q) ≤ Q₀ (rn c₁+rn R₁)/Q₀ (rn c₁) := by
    have h := (next_box (q:=q) (U:=q-p) hp ⟨hR,le_rfl⟩ (rn_nn R₁)).2
    have e : forwardQ (stats TT a p q) = ratioQ p q := by
      change ratioQ p (p+(q-p)) = _
      rw [add_sub_cancel]
    rw [e];exact h
  have h₂ := t.hi (c₁+R₁)
  rw [rn_add] at h₂
  have pb : (0:ℝ) < C.Qb := by exact_mod_cast f.pb
  have h₃ : Q₀ (rn c₁+rn R₁)/Q₀ (rn c₁) ≤ (qhP ((c₁+R₁)/1048576):ℝ)/C.Qb := by
    rw [←mul_div_mul_left (Q₀ (rn c₁+rn R₁)) _ t.pos.ne']
    exact div_le_div₀ (Nat.cast_nonneg _) h₂ pb (f.hQb t)
  have h₄ := rn_frac_up (qhP ((c₁+R₁)/1048576)) f.pb
  have h₅ := rn_mul_up ((qhP ((c₁+R₁)/1048576)*2097152000+(C.Qb-1))/C.Qb) C.P₂
  rw [←hS] at h₅
  have h₆ := mul_le_mul ((h₁.trans h₃).trans h₄) y₂ hy (rn_nn _)
  have t₁ : rd x.k.tau.lo ≤ τ p := kn.tau.1
  have t₂ := rd_mono f.t₂
  rw [rd_sub,rn_rd,show rd 68719476736 = 32.768 by norm_num [rd]] at t₂
  linarith only [he,h₅,h₆,t₁,t₂]
theorem src_dn (f : FB C x c₁ c₂) (t : Tail κ) {s : Spot G TT a p q} (kn : Known s x.k) {R₂ : ℕ} (hR : q-p ≤ rn R₂) {S : ℕ}
    (hS : S = ((qlP ((c₂+R₂+1048575)/1048576)*2097152000/C.Qc)*C.P₁)/2097152000) :
    rn S+rn C.t₁ ≤ averageForce classical TT p-(stats TT a p q).dr+32.768 := by
  obtain ⟨y,⟨y₁,y₂⟩,he⟩ := kn.src
  change rd x.k.piece.lo ≤ y at y₁
  rw [f.P₁,rn_rd] at y₁
  have hp := f.pos kn
  have h₁ : Q₀ (rn c₂+rn R₂)/Q₀ (rn c₂) ≤ forwardQ (stats TT a p q) := by
    have hw : p < q := s.hm.1
    have h := (next_box (q:=q) (L:=0) hp ⟨by linarith only [hw],hR⟩ le_rfl).1
    have e : forwardQ (stats TT a p q) = ratioQ p q := by
      change ratioQ p (p+(q-p)) = _
      rw [add_sub_cancel]
    rw [e];exact h
  have h₂ := t.lo (c₂+R₂)
  rw [rn_add] at h₂
  have pc : 0 < κ*Q₀ (rn c₂) := mul_pos t.pos (Qp _)
  have h₃ : (qlP ((c₂+R₂+1048575)/1048576):ℝ)/C.Qc ≤ Q₀ (rn c₂+rn R₂)/Q₀ (rn c₂) := by
    rw [←mul_div_mul_left (Q₀ (rn c₂+rn R₂)) _ t.pos.ne']
    exact div_le_div₀ (mul_pos t.pos (Qp _)).le h₂ pc (f.hQc t)
  have h₄ := rn_frac_dn (qlP ((c₂+R₂+1048575)/1048576)) C.Qc
  have h₅ := rn_mul_dn (qlP ((c₂+R₂+1048575)/1048576)*2097152000/C.Qc) C.P₁
  rw [←hS] at h₅
  have h₆ := mul_le_mul ((h₄.trans h₃).trans h₁) y₁ (rn_nn _) (((rn_nn _).trans h₄).trans (h₃.trans h₁))
  have t₁ : τ p ≤ rd x.k.tau.hi := kn.tau.2
  have t₂ : rn C.t₁ = 32.768-rd x.k.tau.hi := by
    rw [←rn_rd,f.t₁,rd_sub,show rd 68719476736 = 32.768 by norm_num [rd]]
  linarith only [he,h₅,h₆,t₁,t₂]
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
