/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.DF

@[expose] public section

/-! Lane D, part G: force and price at one point, the tests of the norm. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq gd gd_eq Has T4 M4 B4 X1 K25 K125 KC25 CF K5 KC5 CV CP Nd norm1)

/-- a point: signal minus centre `s`, shift, input over 5 -/
structure Pt (shift s X : ℕ) : Prop where
  pm : PN shift
  ps : PN s
  px : PN X
  sv : ∀ v : ℝ, |v| ≤ 1 → |val s v| ≤ 0.2702
  mv : ∀ v : ℝ, |v| ≤ 1 → |val shift v| ≤ 2^7
  Xv : ∀ v : ℝ, |v| ≤ 1 → |val X v| ≤ 2^7
variable {shift s X c : ℕ} {p : ℕ → ℕ}
theorem forceT_ok (h : Pt shift s X) (hc : c ≤ 2^14) (hp : ∀ i < 20, PN (p i))
    (hB : ∀ v : ℝ, |v| ≤ 1 → |∑ i ∈ range 20, val (p i) v*(4*val s v)^i| ≤ 2^15) (k : ℕ → Bool) :
    Pan.forceT (desc 0 20 p) shift c s X k = false ∨ ∃ F, Pan.forceT (desc 0 20 p) shift c s X k = k F ∧
      At F (fun v => rowV p s v+((val s v+val shift v-5*val X v)/25+c/3375-12/5)) (1/2^50) := by
  unfold Pan.forceT
  rcases bell_ok h.ps h.sv hp hB _ with h₁ | ⟨a,e,h₁,ha,he,hv'⟩
  · exact Or.inl h₁
  rw [h₁]
  have e₁ : ((CF:ℕ):ℤ) = N0*N0+Pan.B4w+3*N0*K25-(60*2^208/25:ℕ) := by decide +kernel
  have e₂ : (K125:ℤ) = 5*K25 := by decide +kernel
  have k₁ : (K25:ℤ) ≤ 2^100 := by decide +kernel
  have k₂ : (KC25:ℤ) ≤ 2^197 := by decide +kernel
  have hcz : (c:ℤ) ≤ 2^14 := by exact_mod_cast hc
  have hq : |(KC25*c:ℤ)-(60*2^208/25:ℕ)| ≤ 2^212 := by
    have t₁ : (KC25*c:ℤ) ≤ 2^197*2^14 := mul_le_mul k₂ hcz (Int.natCast_nonneg _) (by norm_num)
    have t₂ : (0:ℤ) ≤ KC25*c := by positivity
    have t₃ : ((60*2^208/25:ℕ):ℤ) ≤ 2^211 := by decide +kernel
    have t₄ : (0:ℤ) ≤ ((60*2^208/25:ℕ):ℤ) := Int.natCast_nonneg _
    generalize ((60*2^208/25:ℕ):ℤ) = Q at *
    rw [abs_le]
    constructor
    · have : (2:ℤ)^211 ≤ 2^212 := by norm_num
      linarith
    · refine (sub_le_self _ t₄).trans (t₁.trans (by norm_num))
  have l := ((Lin.of ha).mul (Lin.of he)).add ((((((Lin.of h.ps).add (Lin.of h.pm)).smul K25).add ((Lin.of h.px).smul (-(5*K25)))).add (Lin.const ((KC25*c:ℤ)-(60*2^208/25:ℕ)) (D:=24) (by norm_num))).up)
  have hK : (0:ℤ) ≤ K25 := Int.natCast_nonneg _
  rcases red_mul Pan.rc4w false k (l.mono (by
      rw [abs_neg,abs_of_nonneg hK,abs_of_nonneg (mul_nonneg (by norm_num) hK)]
      have := mul_le_mul_of_nonneg_right k₁ (show (0:ℤ) ≤ 2^124 by norm_num)
      have e : (24:ℤ)*(2^124*2^124)+(K25*(2^124+2^124)+5*K25*2^124+|(KC25*c:ℤ)-(60*2^208/25:ℕ)|) ≤ 24*(2^124*2^124)+7*(2^100*2^124)+2^212 := by linarith
      exact e.trans (by norm_num)))
    (a:=a*e+(s+shift)*K25+(KC25*c+CF)) (b:=N0*(a+e)+X*K125) (by
      rw [Nat.cast_add,Nat.cast_add (KC25*c),e₁,Nat.cast_add (N0*(a+e)),Nat.cast_mul X,e₂]; push_cast; ring) with h₂ | ⟨F,h₂,hF,hF'⟩
  · exact Or.inl h₂
  refine Or.inr ⟨F,h₂,hF,fun v hv => ?_⟩
  have g₁ := (hF' v hv).trans ep_v
  have g₂ := hv' v hv
  have c₁ : |(K25:ℝ)-2^104/25| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=K25) (a:=2^104) (b:=25) (by decide +kernel) (by norm_num)
  have c₂ : |(KC25:ℝ)-2^208/3375| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=KC25) (a:=2^208) (b:=3375) (by decide +kernel) (by norm_num)
  have c₃ : |((60*2^208/25:ℕ):ℝ)-60*2^208/25| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=60*2^208/25) (a:=60*2^208) (b:=25) rfl (by norm_num)
  have hcr : (c:ℝ) ≤ 2^14 := by exact_mod_cast hc
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
  (try dsimp only at g₁ ⊢)
  rw [Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,Int.cast_ofNat] at g₁
  have s₁ := h.sv v hv
  have s₂ := h.mv v hv
  have s₃ := h.Xv v hv
  generalize val s v = S at *
  generalize val shift v = M at *
  generalize val X v = Y at *
  generalize ((60*2^208/25:ℕ):ℝ) = Q at *
  generalize (KC25:ℝ) = k25 at *
  generalize (K25:ℝ) = q25 at *
  generalize rowV p s v = R at *
  have e : val F v-(R+((S+M-5*Y)/25+c/3375-12/5)) =
      (val F v-(2^104*val a v*(2^104*val e v)+(q25*(2^104*S+2^104*M)+-(5*q25)*(2^104*Y)+(k25*c-Q)))/2^(104+104))+(val a v*val e v-R)
      +((q25-2^104/25)*(S+M-5*Y)/2^104+((k25-2^208/3375)*c-(Q-60*2^208/25))/2^208) := by field_simp; (try ring)
  rw [e]
  have t₁ : |(q25-2^104/25)*(S+M-5*Y)/2^104| ≤ 1*2^10/2^104 := by
    rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
    refine div_le_div_of_nonneg_right (mul_le_mul c₁ ?_ (abs_nonneg _) (by norm_num)) (by positivity)
    rw [abs_le] at s₁ s₂ s₃ ⊢
    norm_num at s₁ s₂ s₃ ⊢
    constructor <;> linarith [s₁.1,s₁.2,s₂.1,s₂.2,s₃.1,s₃.2]
  have t₂ : |((k25-2^208/3375)*c-(Q-60*2^208/25))/2^208| ≤ (1*2^14+1)/2^208 := by
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2^208 by positivity)]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ c₃)) (by positivity)
    rw [abs_mul,abs_of_nonneg hc0]; exact mul_le_mul c₂ hcr hc0 (by norm_num)
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add g₁ g₂)) ((abs_add_le _ _).trans (add_le_add t₁ t₂))).trans ?_)
  norm_num
theorem lin_N0 : Lin 24 (N0:ℤ) (2^124) (fun v => ∑ i ∈ range 24, 2^124*v^i) := by
  refine ⟨∑ i ∈ range 24, C (2^124)*X^i,fun k hk => ?_,fun k => ?_,?_,fun v => ?_⟩
  · rw [finsetSum_coeff]; exact sum_eq_zero fun i hi => by rw [coeff_C_mul,coeff_X_pow,if_neg (by rw [mem_range] at hi; omega),mul_zero]
  · rw [finsetSum_coeff]; simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,sum_ite_eq]; split_ifs <;> norm_num
  · rw [N0_sum]; simp only [pkz,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  · simp only [map_sum,map_mul,map_pow,aeval_C,aeval_X]; simp
/-- the linear part of the price -/
theorem priceV_ok (h : Pt shift s X) (hc : c ≤ 2^14) (k : ℕ → Bool) :
    red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul (Nat.add s shift) K5) (Nat.add (Nat.mul KC5 c) CV)) (Nat.shiftLeft X 104)) k = false ∨
    ∃ V, red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul (Nat.add s shift) K5) (Nat.add (Nat.mul KC5 c) CV)) (Nat.shiftLeft X 104)) k = k V ∧
      At V (fun v => (val s v+val shift v)/5+c/675-12-val X v) (1/2^74) := by
  rw [show Nat.shiftLeft X 104 = X*2^104 from Nat.shiftLeft_eq _ _]
  have e₁ : ((CV:ℕ):ℤ) = B4+3*N0*K5-(60*2^208/5:ℕ) := by decide +kernel
  have e₂ : (2^104:ℤ) = 5*K5+1 := by decide +kernel
  have k₁ : (K5:ℤ) ≤ 2^102 := by decide +kernel
  have k₂ : (KC5:ℤ) ≤ 2^199 := by decide +kernel
  have hcz : (c:ℤ) ≤ 2^14 := by exact_mod_cast hc
  have hK : (0:ℤ) ≤ K5 := Int.natCast_nonneg _
  have hq : |(KC5*c:ℤ)-(60*2^208/5:ℕ)| ≤ 2^214 := by
    have t₁ : (KC5*c:ℤ) ≤ 2^199*2^14 := mul_le_mul k₂ hcz (Int.natCast_nonneg _) (by norm_num)
    have t₂ : (0:ℤ) ≤ KC5*c := by positivity
    have t₃ : ((60*2^208/5:ℕ):ℤ) ≤ 2^213 := by decide +kernel
    have t₄ : (0:ℤ) ≤ ((60*2^208/5:ℕ):ℤ) := Int.natCast_nonneg _
    generalize ((60*2^208/5:ℕ):ℤ) = Q at *
    rw [abs_le]
    constructor
    · have : (2:ℤ)^213 ≤ 2^214 := by norm_num
      linarith
    · refine (sub_le_self _ t₄).trans (t₁.trans (by norm_num))
  have l := (((((Lin.of h.ps).add (Lin.of h.pm)).smul K5).add ((Lin.of h.px).smul (-2^104))).add (lin_N0.smul (-1))).add (Lin.const ((KC5*c:ℤ)-(60*2^208/5:ℕ)) (D:=24) (by norm_num))
  rcases red_lin Pan.rc4 false k (l.mono (by
      rw [abs_neg,abs_neg,abs_one,abs_of_nonneg hK,abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2^104)]
      have := mul_le_mul_of_nonneg_right k₁ (show (0:ℤ) ≤ 2^124 by norm_num)
      have e : (K5*(2^124+2^124)+2^104*2^124+1*2^124+|(KC5*c:ℤ)-(60*2^208/5:ℕ)|:ℤ) ≤ 2*(2^102*2^124)+2^104*2^124+1*2^124+2^214 := by linarith
      exact e.trans (by norm_num)))
    (a:=(s+shift)*K5+(KC5*c+CV)) (b:=X*2^104) (by
      rw [Nat.cast_add,Nat.cast_add (KC5*c),e₁]; push_cast; linear_combination (-(N0:ℤ))*e₂) with h₂ | ⟨F,h₂,hF,hF'⟩
  · exact Or.inl h₂
  refine Or.inr ⟨F,h₂,hF,fun v hv => ?_⟩
  have g₁ := hF' v hv
  have c₁ : |(K5:ℝ)-2^104/5| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=K5) (a:=2^104) (b:=5) (by decide +kernel) (by norm_num)
  have c₂ : |(KC5:ℝ)-2^208/675| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=KC5) (a:=2^208) (b:=675) (by decide +kernel) (by norm_num)
  have c₃ : |((60*2^208/5:ℕ):ℝ)-60*2^208/5| ≤ 1 := fl_err (by norm_num) (by norm_num) (k:=60*2^208/5) (a:=60*2^208) (b:=5) rfl (by norm_num)
  have hcr : (c:ℝ) ≤ 2^14 := by exact_mod_cast hc
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
  have hN : |∑ i ∈ range 24, (2:ℝ)^124*v^i| ≤ 2^129 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => (2:ℝ)^124) fun k _ => ?_).trans (by rw [sum_const,card_range]; norm_num))
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^124)]
    exact (mul_le_mul_of_nonneg_left (ev_bound hv k) (by positivity)).trans_eq (mul_one _)
  (try dsimp only at g₁ ⊢)
  rw [Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_neg,Int.cast_pow,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,Int.cast_ofNat,Int.cast_one] at g₁
  have s₁ := h.sv v hv
  have s₂ := h.mv v hv
  generalize val s v = S at *
  generalize val shift v = M at *
  generalize val X v = Y at *
  generalize ((60*2^208/5:ℕ):ℝ) = Q at *
  generalize (KC5:ℝ) = k25 at *
  generalize (K5:ℝ) = q25 at *
  generalize ∑ i ∈ range 24, (2:ℝ)^124*v^i = W at *
  have e : val F v-((S+M)/5+c/675-12-Y) =
      (val F v-(q25*(2^104*S+2^104*M)+-2^104*(2^104*Y)+-1*W+(k25*c-Q))/2^(104+104))
      +((q25-2^104/5)*(S+M)/2^104+(((k25-2^208/675)*c-(Q-60*2^208/5))/2^208-W/2^208)) := by field_simp; (try ring)
  rw [e]
  have t₁ : |(q25-2^104/5)*(S+M)/2^104| ≤ 1*2^10/2^104 := by
    rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
    refine div_le_div_of_nonneg_right (mul_le_mul c₁ ?_ (abs_nonneg _) (by norm_num)) (by positivity)
    rw [abs_le] at s₁ s₂ ⊢
    norm_num at s₁ s₂ ⊢
    constructor <;> linarith [s₁.1,s₁.2,s₂.1,s₂.2]
  have t₂ : |((k25-2^208/675)*c-(Q-60*2^208/5))/2^208| ≤ (1*2^14+1)/2^208 := by
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2^208 by positivity)]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ c₃)) (by positivity)
    rw [abs_mul,abs_of_nonneg hc0]; exact mul_le_mul c₂ hcr hc0 (by norm_num)
  have t₃ : |W/2^208| ≤ 2^129/2^208 := by
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2^208 by positivity)]; exact div_le_div_of_nonneg_right hN (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add g₁ ((abs_add_le _ _).trans (add_le_add t₁ ((abs_sub _ _).trans (add_le_add t₂ t₃))))).trans ?_)
  norm_num
theorem priceT_ok (h : Pt shift s X) (hc : c ≤ 2^14) (hp : ∀ i < 20, PN (p i))
    (hB : ∀ v : ℝ, |v| ≤ 1 → |∑ i ∈ range 20, val (p i) v*(4*val s v)^i| ≤ 2^15) (k : ℕ → Bool) :
    Pan.priceT (desc 0 20 p) shift c s X k = false ∨ ∃ F, Pan.priceT (desc 0 20 p) shift c s X k = k F ∧
      At F (fun v => rowV p s v+((val s v+val shift v)/5+c/675-12-val X v)^2) (1/2^50) := by
  unfold Pan.priceT
  rcases bell_ok h.ps h.sv hp hB _ with h₁ | ⟨a,e,h₁,ha,he,hv'⟩
  · exact Or.inl h₁
  rw [h₁]
  rcases priceV_ok h hc (fun v => red Pan.T4w M4 104 false (Nat.sub (Nat.add (Nat.add (Nat.mul a e) (Nat.mul v v)) CP) (Nat.mul N0 (Nat.add (Nat.add a e) (Nat.shiftLeft v 1)))) k) with h₂ | ⟨V,h₂,hV,hV'⟩
  · exact Or.inl h₂
  rw [h₂,show Nat.shiftLeft V 1 = V*2 from Nat.shiftLeft_eq _ _]
  have e₁ : ((CP:ℕ):ℤ) = 2*(N0*N0)+Pan.B4w := by decide +kernel
  rcases red_mul Pan.rc4w false k ((((Lin.of ha).mul (Lin.of he)).add ((Lin.of hV).mul (Lin.of hV))).mono (by norm_num))
    (a:=a*e+V*V+CP) (b:=N0*(a+e+V*2)) (by rw [Nat.cast_add,e₁]; push_cast; ring) with h₃ | ⟨F,h₃,hF,hF'⟩
  · exact Or.inl h₃
  refine Or.inr ⟨F,h₃,hF,fun v hv => ?_⟩
  have g₁ := (hF' v hv).trans ep_v
  have g₂ := hv' v hv
  have g₃ := hV' v hv
  (try dsimp only at g₁ g₃ ⊢)
  set w := (val s v+val shift v)/5+c/675-12-val X v with hw
  have hcr : (c:ℝ) ≤ 2^14 := by exact_mod_cast hc
  have hc0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
  have hw' : |w| ≤ 2^9 := by
    have s₁ := h.sv v hv
    have s₂ := h.mv v hv
    have s₃ := h.Xv v hv
    rw [hw]
    rw [abs_le] at s₁ s₂ s₃ ⊢
    have hcr' : (c:ℝ) ≤ 16384 := hcr.trans_eq (by norm_num)
    norm_num at s₁ s₂ s₃ ⊢
    constructor <;> linarith [hcr',s₁.1,s₁.2,s₂.1,s₂.2,s₃.1,s₃.2]
  have hV2 : |val V v+w| ≤ 2^10+1 := by
    have : |val V v+w| ≤ |val V v-w|+2*|w| := by
      rw [show val V v+w = (val V v-w)+2*w by ring]
      refine (abs_add_le _ _).trans (add_le_add le_rfl (le_of_eq ?_)); rw [abs_mul,abs_two]
    have := g₃.trans (show (1:ℝ)/2^74 ≤ 1 by norm_num)
    linarith
  have e : val F v-(rowV p s v+w^2) = (val F v-(2^104*val a v*(2^104*val e v)+2^104*val V v*(2^104*val V v))/2^(104+104))+(val a v*val e v-rowV p s v)
      +(val V v-w)*(val V v+w) := by field_simp; (try ring)
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add g₁ g₂)) (d:=1/2^74*(2^10+1)) ?_).trans (by norm_num))
  rw [abs_mul]; exact mul_le_mul g₃ hV2 (abs_nonneg _) (by positivity)

/-! ### The norm -/
theorem absN (d m : ℕ) : ((Nat.add (Nat.sub d m) (Nat.sub m d):ℕ):ℤ) = |(d:ℤ)-m| := by
  show ((d-m+(m-d):ℕ):ℤ) = _
  rcases le_total d m with h | h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos (by linarith [show (d:ℤ) ≤ m by exact_mod_cast h])]; ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (by linarith [show (m:ℤ) ≤ d by exact_mod_cast h])]
theorem norm1_sum {e U : ℕ} (h : norm1 e U = true) : ∑ i ∈ range 24, |((U/2^(256*i)%2^256:ℕ):ℤ)-2^124| ≤ (e:ℤ) := by
  have H : ∀ (n U a : ℕ), (Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ a => Nat.ble a e)
    (fun _ ih U a => fc (Nat.land U X1) fun d => fc (Nat.add a (Nat.add (Nat.sub d 21267647932558653966460912964485513216) (Nat.sub 21267647932558653966460912964485513216 d))) fun a =>
      fc (Nat.shiftRight U 256) fun U => ih U a) n U a : Bool) = true → (a:ℤ)+∑ i ∈ range n, |((U/2^(256*i)%2^256:ℕ):ℤ)-2^124| ≤ (e:ℤ) := by
    intro n
    induction n with
    | zero => intro U a h; rw [sum_range_zero,add_zero]; exact_mod_cast Nat.le_of_ble_eq_true h
    | succ n ih =>
      intro U a h
      (try dsimp only at h)
      rw [fc_eq,fc_eq,fc_eq] at h
      have := ih _ _ h
      rw [sum_range_succ',mul_zero,pow_zero,Nat.div_one]
      have e₁ : Nat.land U X1 = U%2^256 := by rw [show X1 = 2^256-1 by decide +kernel]; exact Nat.and_two_pow_sub_one_eq_mod _ _
      have e₂ : ∀ i, Nat.shiftRight U 256/2^(256*i) = U/2^(256*(i+1)) := fun i => by
        rw [show Nat.shiftRight U 256 = U/2^256 from Nat.shiftRight_eq_div_pow _ _,Nat.div_div_eq_div_mul,←pow_add]; congr 2; ring
      simp only [e₂] at this
      rw [show ∀ x y, Nat.add x y = x+y from fun _ _ => rfl,Nat.cast_add,absN,e₁] at this
      push_cast at this ⊢
      linarith
  have := H 24 U 0 h
  rwa [Nat.cast_zero,zero_add] at this
theorem norm1_pn {e U : ℕ} (h : norm1 e U = true) (hU : PN U) {v : ℝ} (hv : |v| ≤ 1) : |val U v| ≤ e/2^104 := by
  obtain ⟨p,hp⟩ := hU
  have h₁ := norm1_sum h
  have h₂ : ∑ i ∈ range 24, |p.coeff i| ≤ (e:ℤ) := by
    refine le_of_eq_of_le (sum_congr rfl fun i hi => ?_) h₁
    rw [hp.digitD (mem_range.mp hi),Int.toNat_of_nonneg (by linarith [hp.lo i])]; congr 1; ring
  rw [hp.valD,Pan.aeval_eq (n:=24) (by norm_num) hp.deg,abs_div,abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  have h₃ : ∑ i ∈ range 24, |(p.coeff i:ℝ)| ≤ e := by exact_mod_cast h₂
  exact (sum_le_sum fun k _ => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (ev_bound hv k)).trans h₃
theorem digits_sum {B : ℕ} (hB : 0 < B) : ∀ (n U : ℕ), U < B^n → U = ∑ i ∈ range n, U/B^i%B*B^i
  | 0, U, h => by rw [pow_zero] at h; rw [sum_range_zero]; omega
  | n+1, U, h => by
    have h' : U/B < B^n := by rw [Nat.div_lt_iff_lt_mul hB,←pow_succ]; exact h
    have := digits_sum hB n _ h'
    rw [sum_range_succ',pow_zero,Nat.div_one,mul_one]
    have e₂ : ∑ i ∈ range n, U/B^(i+1)%B*B^(i+1) = (∑ i ∈ range n, U/B/B^i%B*B^i)*B := by
      rw [sum_mul]; refine sum_congr rfl fun i _ => ?_
      rw [Nat.div_div_eq_div_mul,pow_succ',mul_assoc,mul_comm (B^i) B]
    rw [e₂,←this]
    exact (Nat.div_add_mod' U B).symm
theorem digits_zero {B : ℤ} (hB : 0 < B) : ∀ (n : ℕ) (g : ℕ → ℤ), (∀ i < n, |g i| < B) → ∑ i ∈ range n, g i*B^i = 0 → ∀ i < n, g i = 0
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n+1, g, hg, hs, i, hi => by
    rw [sum_range_succ',pow_zero,mul_one] at hs
    have e₂ : ∑ i ∈ range n, g (i+1)*B^(i+1) = B*∑ i ∈ range n, g (i+1)*B^i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
    rw [e₂] at hs
    have h₀ : g 0 = 0 := Int.eq_zero_of_abs_lt_dvd (m:=B) ⟨-∑ i ∈ range n, g (i+1)*B^i,by linarith⟩ (hg 0 (Nat.succ_pos _))
    rw [h₀,add_zero] at hs
    have h₁ := digits_zero hB n (fun i => g (i+1)) (fun i hi => hg _ (Nat.succ_lt_succ hi)) ((mul_eq_zero.mp hs).resolve_left hB.ne')
    cases i with
    | zero => exact h₀
    | succ i => exact h₁ i (Nat.lt_of_succ_lt_succ hi)
/-- the test on a difference: truncated subtraction and digits outside the range do no harm when the function is not huge -/
theorem norm1_lin {e a b : ℕ} (h : norm1 e (Nat.sub a b) = true) {x : ℤ} {f : ℝ → ℝ} (l : Lin 24 x (2^126) f) (hx : (a:ℤ)-b = x+N0)
    {v : ℝ} (hv : |v| ≤ 1) (hf : |f v| ≤ 2^127) : |f v| ≤ e := by
  rcases le_or_gt (2^127) e with he | he
  · exact hf.trans (by exact_mod_cast he)
  have h₁ := norm1_sum h
  have he' : (e:ℤ) < 2^127 := by exact_mod_cast he
  obtain ⟨q,q₀,q₁,q₂,q₃⟩ := l
  by_cases hab : b ≤ a
  · have hU : ((Nat.sub a b:ℕ):ℤ) = x+N0 := by rw [←hx]; exact Nat.cast_sub hab
    set U := Nat.sub a b
    have hd : ∀ i < 24, |((U/2^(256*i)%2^256:ℕ):ℤ)-2^124| ≤ 2^127 := fun i hi =>
      ((single_le_sum (f:=fun i => |((U/2^(256*i)%2^256:ℕ):ℤ)-2^124|) (fun i _ => abs_nonneg _) (mem_range.mpr hi)).trans h₁).trans he'.le
    -- the number is below 2^6144
    have hlt : U < 2^(256*24) := by
      have : (U:ℤ) < 2^(256*24) := by
        rw [hU,q₂,pkz,Pan.eval_eq (n:=24) (by norm_num) q₀,N0_sum,←sum_add_distrib]
        refine lt_of_le_of_lt (sum_le_sum (g:=fun k => (2^127:ℤ)*(2^256)^k) fun k _ => ?_) ?_
        · rw [←add_mul]; exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (q₁ k)).2,show (2:ℤ)^126+2^124 ≤ 2^127 by norm_num]) (by positivity)
        · rw [←mul_sum]; decide +kernel
      exact_mod_cast this
    have hsum : (U:ℤ) = ∑ i ∈ range 24, ((U/2^(256*i)%2^256:ℕ):ℤ)*(2^256)^i := by
      have := digits_sum (B:=2^256) (by positivity) 24 U (by rw [←pow_mul]; exact hlt)
      conv_lhs => rw [this]
      rw [Nat.cast_sum]
      exact sum_congr rfl fun i _ => by rw [Nat.cast_mul,Nat.cast_pow,←pow_mul]; norm_num
    -- the digits are the coefficients
    have hc : ∀ i < 24, q.coeff i = ((U/2^(256*i)%2^256:ℕ):ℤ)-2^124 := by
      have hz : ∑ i ∈ range 24, (q.coeff i-(((U/2^(256*i)%2^256:ℕ):ℤ)-2^124))*(2^256)^i = 0 := by
        simp only [sub_mul,sum_sub_distrib]
        rw [←hsum,←N0_sum,hU,q₂,pkz,Pan.eval_eq (n:=24) (by norm_num) q₀]; ring
      intro i hi
      have := digits_zero (B:=2^256) (by positivity) 24 _ (fun i hi => ?_) hz i hi
      · linarith
      · refine lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add (q₁ i) (hd i hi))) (by norm_num)
    rw [←q₃,Pan.aeval_eq (n:=24) (by norm_num) q₀]
    have h₃ : ∑ i ∈ range 24, |(q.coeff i:ℝ)| ≤ e := by
      have : ∑ i ∈ range 24, |q.coeff i| ≤ (e:ℤ) := le_of_eq_of_le (sum_congr rfl fun i hi => by rw [hc i (mem_range.mp hi)]) h₁
      exact_mod_cast this
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (ev_bound hv k)).trans h₃)
  · exfalso
    have : Nat.sub a b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le hab)
    rw [this] at h₁
    simp only [Nat.zero_div,Nat.zero_mod] at h₁
    norm_num at h₁ he'
    linarith
end PanD
