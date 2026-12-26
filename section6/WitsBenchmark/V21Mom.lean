/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V21Sh

@[expose] public section

/-! Moments of a cell at all rows of a block. -/
namespace W21
open W19 W19.Cube Finset
set_option autoImplicit false
variable {L₀ : ℕ} {ι : Type} {h S : Sh} {M : Marks L₀} {σ x y : ι → ℝ}

/-- A list of packed values, `bad` beyond its end. -/
def HasT (h : Sh) (M : Marks L₀) (σ : ι → ℝ) (x : ℕ → ι → ℝ) (m : List T) : Prop := ∀ j, In h M σ (x j) (m.getD j T.bad)
theorem HasT.head {x : ℕ → ι → ℝ} {m : List T} (hm : HasT h M σ x m) : In h M σ (x 0) (m.headD T.bad) := by
  have := hm 0
  cases m <;> exact this
theorem HasT.tail {x : ℕ → ι → ℝ} {m : List T} (hm : HasT h M σ x m) : HasT h M σ (fun j => x (j+1)) m.tail := by
  intro j
  have := hm (j+1)
  cases m
  · trivial
  · exact this
theorem HasT.nil (x : ℕ → ι → ℝ) : HasT h M σ x [] := fun _ => trivial
theorem HasT.cons {x : ℕ → ι → ℝ} {P : T} {m : List T} (h₀ : In h M σ (x 0) P) (hm : HasT h M σ (fun j => x (j+1)) m) : HasT h M σ x (P::m) := by
  intro j
  cases j with
  | zero => exact h₀
  | succ j => exact hm j

theorem dotT_ok (hσ : ∀ i, |σ i| ≤ 1) (r0 : ℕ) (s : Bool) : ∀ (n l p : ℕ) (e : Bool) (m : List T) (A : W) (x : ℕ → ι → ℝ) (a : ι → ℝ),
    HasT h M σ x m → p = r0^l → (sg s*((r0:ℝ)/2^10))^l = sg e*((r0:ℝ)/2^10)^l → Raw h M σ a A →
      Raw h M σ (fun i => a i+∑ j ∈ range n, (sg s*((r0:ℝ)/2^10))^(l+j)/((l+j).factorial:ℝ)*x j i) (dotT h r0 s n l p e m A) := by
  intro n
  induction n with
  | zero => intro l p e m A x a hm hp he hA; exact hA.congr fun i => by simp
  | succ n ih =>
    intro l p e m A x a hm hp he hA
    have hc : |((r0:ℝ)/2^10)^l/(l.factorial:ℝ)*2^h.s-((Nat.div (Nat.shiftLeft p h.s) (Nat.shiftLeft (fact l) (Nat.mul 10 l)):ℕ):ℝ)| ≤ ((1:ℕ):ℝ) := by
      have h₁ := div_near (p <<< h.s) (fact l <<< (10*l)) (by rw [Nat.shiftLeft_eq,fact_eq]; exact Nat.mul_pos (Nat.factorial_pos l) (by positivity))
      have e₁ : ((r0:ℝ)/2^10)^l/(l.factorial:ℝ)*2^h.s = ((p <<< h.s:ℕ):ℝ)/((fact l <<< (10*l):ℕ):ℝ) := by
        rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,fact_eq,hp]
        push_cast
        rw [div_pow,←pow_mul]
        rw [div_div,div_mul_eq_mul_div,mul_comm ((2:ℝ)^(10*l))]
      rw [e₁,Nat.cast_one]
      exact h₁
    have h₂ := linT_ok hσ e hc hA hm.head
    have h₃ := ih (l+1) (p*r0) (cd s (not e) e) m.tail _ _ _ hm.tail (by rw [hp,pow_succ]) (by
      rw [pow_succ,he,pow_succ ((r0:ℝ)/2^10) l]
      cases s <;> cases e <;> simp [sg,cd]) h₂
    refine (h₃ : Raw h M σ _ (dotT h r0 s (n+1) l p e m A)).congr fun i => ?_
    rw [sum_range_succ',add_zero,he]
    have : ∀ j, l+1+j = l+(j+1) := fun j => by omega
    simp only [this]
    ring

theorem dots_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (r0 : ℕ) (s : Bool) (na : ℕ) : ∀ (n : ℕ) (m : List T) (x : ℕ → ι → ℝ), HasT h M σ x m →
    HasT h M σ (fun k i => ∑ j ∈ range na, (sg s*((r0:ℝ)/2^10))^j/(j.factorial:ℝ)*x (k+j) i) (dots h r0 s na n m) := by
  intro n
  induction n with
  | zero => intro m x _; exact HasT.nil _
  | succ n ih =>
    intro m x hm
    refine HasT.cons (close_ok hf hσ (dotT_ok hσ r0 s na 0 1 false m (raw 0) x _ hm (by simp) (by simp [sg]) (raw0 σ)) fun i => ?_) ?_
    · simp
    · refine fun k => (ih m.tail _ hm.tail k).congr fun i => ?_
      refine sum_congr rfl fun j _ => ?_
      rw [show k+1+j = k+j+1 by omega]

theorem pows_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {d : T} {δ : ι → ℝ} (hd : In h M σ δ d) : ∀ (n l : ℕ) (p : T),
    In h M σ (fun i => δ i^l/(l.factorial:ℝ)) p → HasT h M σ (fun k i => δ i^(l+k)/((l+k).factorial:ℝ)) (pows h d n l p) := by
  intro n
  induction n with
  | zero => intro l p _; exact HasT.nil _
  | succ n ih =>
    intro l p hp
    refine HasT.cons (by simpa using hp) ?_
    have hc : |1/((l:ℝ)+1)*2^h.s-((Nat.div h.u (Nat.succ l):ℕ):ℝ)| ≤ ((1:ℕ):ℝ) := by
      have := div_near h.u (l+1) (Nat.succ_pos l)
      rw [u_real hf] at this
      rw [one_div_mul_eq_div,Nat.cast_one]
      push_cast at this
      exact this
    have h₁ : In h M σ (fun i => δ i^(l+1)/((l+1).factorial:ℝ)) (close h 0 (linT h false (Nat.div h.u (Nat.succ l)) 1 (raw 0) (mul h p d))) :=
      close_ok hf hσ (linT_ok hσ false hc (raw0 σ) (mul_ok hf hσ hp hd)) fun i => by
        have e : δ i^(l+1)/((l+1).factorial:ℝ) = 1/((l:ℝ)+1)*(δ i^l/(l.factorial:ℝ)*δ i) := by
          rw [Nat.factorial_succ,pow_succ]
          push_cast
          have : (l.factorial:ℝ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
          have : (l:ℝ)+1 ≠ 0 := by positivity
          field_simp
        rw [e]; simp [sg]
    refine fun k => (ih (l+1) _ h₁ k).congr fun i => ?_
    beta_reduce
    rw [show l+1+k = l+(k+1) by omega]
theorem pows_len (d : T) : ∀ (n l : ℕ) (p : T), (pows h d n l p).length = n := by
  intro n
  induction n with
  | zero => intro l p; rfl
  | succ n ih => intro l p; exact congrArg Nat.succ (ih _ _)

theorem mixT_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (p : List T) : ∀ (m : List T) (A : W) (u v : ℕ → ι → ℝ) (a : ι → ℝ), HasT h M σ u p → HasT h M σ v m →
    Raw h M σ a A → Raw h M σ (fun i => a i+∑ k ∈ range p.length, u k i*v k i) (mixT h p m A) := by
  induction p with
  | nil => intro m A u v a _ _ hA; exact hA.congr fun i => by simp
  | cons d p ih =>
    intro m A u v a hp hm hA
    have h₁ := mulT_ok hf hσ false 1 hA hp.head hm.head
    refine (ih m.tail _ _ _ _ hp.tail hm.tail h₁ : Raw h M σ _ (mixT h (d::p) m A)).congr fun i => ?_
    rw [List.length_cons,sum_range_succ']
    simp [sg]; ring
theorem mixT_bad (p : List T) : ∀ m, mixT h p m W.bad = W.bad := by
  induction p with
  | nil => intro m; rfl
  | cons d p ih => intro m; exact ih _

/-! ### The error of the two expansions -/
theorem split2 {A B a b : ℝ} (hA : |A| ≤ a) (hB : |B| ≤ b) (n m : ℕ) :
    |Real.exp (A+B)-(∑ l ∈ range m, B^l/(l.factorial:ℝ))*(∑ j ∈ range n, A^j/(j.factorial:ℝ))| ≤
      (a^n/(n.factorial:ℝ)+b^m/(m.factorial:ℝ))*(Real.exp a*Real.exp b) := by
  have h₁ := taylor_exp n A
  have h₂ := taylor_exp m B
  have h₃ := taylor_abs n A
  set P := ∑ j ∈ range n, A^j/(j.factorial:ℝ)
  set Q := ∑ l ∈ range m, B^l/(l.factorial:ℝ)
  have ha : 0 ≤ a := (abs_nonneg _).trans hA
  have hb : 0 ≤ b := (abs_nonneg _).trans hB
  have eA : Real.exp |A| ≤ Real.exp a := Real.exp_le_exp.mpr hA
  have eB : Real.exp |B| ≤ Real.exp b := Real.exp_le_exp.mpr hB
  have eB' : Real.exp B ≤ Real.exp b := Real.exp_le_exp.mpr ((le_abs_self B).trans hB)
  have e : Real.exp (A+B)-Q*P = Real.exp B*(Real.exp A-P)+P*(Real.exp B-Q) := by rw [Real.exp_add]; ring
  have k₁ : |Real.exp A-P| ≤ a^n/(n.factorial:ℝ)*Real.exp a := h₁.trans
    (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hA n) (Nat.cast_nonneg _)) eA (Real.exp_pos _).le (by positivity))
  have k₂ : |Real.exp B-Q| ≤ b^m/(m.factorial:ℝ)*Real.exp b := h₂.trans
    (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hB m) (Nat.cast_nonneg _)) eB (Real.exp_pos _).le (by positivity))
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos B)]
  have := mul_le_mul eB' k₁ (abs_nonneg _) (Real.exp_pos _).le
  have := mul_le_mul (h₃.trans eA) k₂ (abs_nonneg _) (Real.exp_pos _).le
  linarith

theorem moment2 (ω B : Fin 48 → ℝ) (hω : ∀ k, 0 ≤ ω k) {b ρ q : ℝ} (hb : ∀ k, |B k| ≤ b) (r δ : ℝ)
    (hρ : ∀ k, |r*B k| ≤ ρ) (hq : ∀ k, |δ*B k| ≤ q) (s n m : ℕ) :
    |∑ k, ω k*Real.exp ((r+δ)*B k)*B k^s-∑ l ∈ range m, δ^l/(l.factorial:ℝ)*∑ j ∈ range n, r^j/(j.factorial:ℝ)*∑ k, ω k*B k^(s+l+j)| ≤
      (ρ^n/(n.factorial:ℝ)+q^m/(m.factorial:ℝ))*(Real.exp ρ*Real.exp q)*(∑ k, ω k)*b^s := by
  have e : ∑ l ∈ range m, δ^l/(l.factorial:ℝ)*∑ j ∈ range n, r^j/(j.factorial:ℝ)*∑ k, ω k*B k^(s+l+j) =
      ∑ k, ω k*((∑ l ∈ range m, (δ*B k)^l/(l.factorial:ℝ))*(∑ j ∈ range n, (r*B k)^j/(j.factorial:ℝ)))*B k^s := by
    simp only [mul_sum,sum_mul]
    rw [sum_comm' (s:=range m) (t:=fun _ => range n) (t':=range n) (s':=fun _ => range m) (by simp [and_comm])]
    rw [sum_congr rfl fun j _ => sum_comm,sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    rw [mul_pow,mul_pow,pow_add,pow_add]
    ring
  rw [e,←sum_sub_distrib,mul_sum,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  have h₁ := split2 (hρ k) (hq k) n m
  have e₁ : ω k*Real.exp ((r+δ)*B k)*B k^s-ω k*((∑ l ∈ range m, (δ*B k)^l/(l.factorial:ℝ))*(∑ j ∈ range n, (r*B k)^j/(j.factorial:ℝ)))*B k^s =
      (Real.exp (r*B k+δ*B k)-(∑ l ∈ range m, (δ*B k)^l/(l.factorial:ℝ))*(∑ j ∈ range n, (r*B k)^j/(j.factorial:ℝ)))*ω k*B k^s := by
    rw [show (r+δ)*B k = r*B k+δ*B k by ring]; ring
  rw [e₁,abs_mul,abs_mul,abs_of_nonneg (hω k),abs_pow]
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hb k) s
  refine mul_le_mul (mul_le_mul_of_nonneg_right h₁ (hω k)) h₂ (by positivity) (mul_nonneg ((abs_nonneg _).trans h₁) (hω k))

/-- Converted cell. -/
structure CellTOK (h : Sh) (M : Marks L₀) (σ : ι → ℝ) (C : CellT) (U τ : ℝ) (ω β : Fin 48 → ℝ) : Prop where
  U : In h M σ (fun _ => U) C.U
  tau : In h M σ (fun _ => τ) C.tau
  mu : HasT h M σ (fun m _ => ∑ k, ω k*(4*β k)^m) C.mu
  pos : ∀ k, 0 ≤ ω k
  b : ∀ k, |β k| *2^56 ≤ C.b
  w0 : (∑ k, ω k)*2^56 ≤ C.w0
structure MomOK (h : Sh) (M : Marks L₀) (σ : ι → ℝ) (ω β : Fin 48 → ℝ) (R : ι → ℝ) (m : Mom) : Prop where
  p0 : In h M σ (fun i => cellP ω β (R i) 0) m.p0
  p1 : In h M σ (fun i => 4*cellP ω β (R i) 1) m.p1
  p2 : In h M σ (fun i => 16*cellP ω β (R i) 2) m.p2

theorem momE_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {Ms ps : List T} {v u : ℕ → ι → ℝ} (hM : HasT h M σ v Ms) (hp : HasT h M σ u ps) {t : ℕ} {y : ι → ℝ}
    (hy : ∀ i, |y i-(v 0 i+∑ k ∈ range ps.length, u k i*v (k+1) i)| *2^56 ≤ t) : In h M σ y (momE h Ms ps t) := by
  refine close_ok hf hσ (mixT_ok hf hσ ps _ _ _ _ _ hp hM.tail (linT_ok hσ false (coef_ok (κ:=1) (by rw [one_mul,u_real hf])) (raw0 σ) hM.head)) fun i => ?_
  have h₁ := shift_nat t (56-h.s)
  refine le_trans ?_ (h₁.trans (le_of_eq (by push_cast; rfl)))
  rw [le_div_iff₀ (by positivity),mul_assoc,←pow_add,show h.s+(56-h.s) = 56 by rw [hf.s]]
  refine le_trans (le_of_eq ?_) (hy i)
  simp [sg]

theorem momT_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {C : CellT} {U τ : ℝ} {ω β : Fin 48 → ℝ} (hC : CellTOK h M σ C U τ ω β)
    {na lm r0 rb q : ℕ} (hlm : 1 ≤ lm) (s : Bool) {d : T} {δ R : ι → ℝ} (hd : In h M σ δ d) (hR : ∀ i, R i/4 = sg s*((r0:ℝ)/2^10)+δ i)
    (hrb : ∀ k, |sg s*((r0:ℝ)/2^10)*(4*β k)| *2^56 ≤ (rb:ℝ)) (hq : d ≠ T.bad → ∀ i k, |δ i*(4*β k)| *2^56 ≤ (q:ℝ)) :
    MomOK h M σ ω β R (momT h C na lm r0 s d rb q) := by
  obtain ⟨n,rfl⟩ : ∃ n, lm = n+1 := ⟨lm-1,by omega⟩
  by_cases hb : d = T.bad
  · subst hb
    have key : ∀ Ms t, momE h Ms (pows h T.bad (n+1) 1 T.bad) t = T.bad := by
      intro Ms t
      have h₁ : ∀ A, mixT h (pows h T.bad (n+1) 1 T.bad) Ms.tail A = W.bad := by
        intro A
        have : mulT h false 1 A T.bad (Ms.tail.headD T.bad) = W.bad := by cases A <;> rfl
        show mixT h _ _ (mulT h false 1 A T.bad (Ms.tail.headD T.bad)) = _
        rw [this]; exact mixT_bad _ _
      show close h _ (mixT h (pows h T.bad (n+1) 1 T.bad) Ms.tail _) = _
      rw [h₁]; rfl
    constructor
    · show In h M σ _ (momE h _ (pows h T.bad (n+1) 1 T.bad) _); rw [key]; trivial
    · show In h M σ _ (momE h _ (pows h T.bad (n+1) 1 T.bad) _); rw [key]; trivial
    · show In h M σ _ (momE h _ (pows h T.bad (n+1) 1 T.bad) _); rw [key]; trivial
  have hq' := hq hb
  set r := sg s*((r0:ℝ)/2^10) with hr
  have hp : (0:ℝ) < 2^56 := by positivity
  set E := Nat.succ (Nat.div (Nat.mul (FR.expU rb) (FR.expU q)) 18446744073709551616) with hE
  set t := Nat.succ (Nat.div (Nat.mul (Nat.add (FR.tailN na rb E) (FR.tailN (Nat.succ (n+1)) q E)) C.w0) 72057594037927936) with ht
  set t1 := Nat.succ (Nat.div (Nat.mul (Nat.mul t 4) C.b) 72057594037927936) with ht1
  have hdots := dots_ok hf hσ r0 s na (n+1+3) C.mu _ hC.mu
  have hpows := pows_ok hf hσ hd (n+1) 1 d (hd.congr fun i => by simp)
  set ρ := (rb:ℝ)/2^56 with hρ
  set κ := (q:ℝ)/2^56 with hκ
  have hρ0 : 0 ≤ ρ := by positivity
  have hκ0 : 0 ≤ κ := by positivity
  have hEE : Real.exp ρ*Real.exp κ*2^56 ≤ E := by
    have h₁ := expU_ok (y:=ρ) (a:=rb) (by rw [hρ,div_mul_cancel₀ _ hp.ne'])
    have h₂ := expU_ok (y:=κ) (a:=q) (by rw [hκ,div_mul_cancel₀ _ hp.ne'])
    rw [←FR.expU_eq] at h₁ h₂
    have h₃ := mul_le_mul h₁ h₂ (by positivity) (Nat.cast_nonneg _)
    have h₄ := div_up (FR.expU rb*FR.expU q) 18446744073709551616 (by norm_num)
    refine le_trans ?_ (h₄.trans (le_of_eq (by rw [hE]; push_cast; rfl)))
    rw [le_div_iff₀ (by norm_num)]
    push_cast
    calc
      _ = Real.exp ρ*2^60*(Real.exp κ*2^60) := by ring
      _ ≤ _ := h₃
  have hw0 : 0 ≤ ∑ k, ω k := sum_nonneg fun k _ => hC.pos k
  set er := (ρ^na/(na.factorial:ℝ)+κ^(n+1+1)/((n+1+1).factorial:ℝ))*(Real.exp ρ*Real.exp κ)*(∑ k, ω k) with her
  have her0 : 0 ≤ er := by rw [her]; positivity
  have ht' : er*2^56 ≤ t := by
    have e₁ : (0:ℝ) ≤ Real.exp ρ*Real.exp κ := by positivity
    have h₁ := tailN_ok na hρ0 e₁ (by rw [hρ,div_mul_cancel₀ _ hp.ne']) hEE
    have h₂ := tailN_ok (n+1+1) hκ0 e₁ (by rw [hκ,div_mul_cancel₀ _ hp.ne']) hEE
    have h₃ := up_mul (x:=(ρ^na/(na.factorial:ℝ)+κ^(n+1+1)/((n+1+1).factorial:ℝ))*(Real.exp ρ*Real.exp κ)) (y:=∑ k, ω k)
      (a:=W19.tailN na rb E+W19.tailN (n+1+1) q E) (b:=C.w0) (by positivity) hw0 (by push_cast; linarith) hC.w0
    exact h₃
  set b := 4*((C.b:ℝ)/2^56) with hb'
  have hb0 : 0 ≤ b := by positivity
  have hbk : ∀ k, |4*β k| ≤ b := fun k => by
    have := hC.b k
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),hb']
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rwa [le_div_iff₀ hp]
  have hb2 : b*2^56 ≤ ((4*C.b:ℕ):ℝ) := by rw [hb',mul_assoc,div_mul_cancel₀ _ hp.ne']; push_cast; exact le_rfl
  have up : ∀ {x : ℝ} {a : ℕ}, 0 ≤ x → x*2^56 ≤ a → x*b*2^56 ≤ ((Nat.succ (Nat.div (Nat.mul (Nat.mul a 4) C.b) 72057594037927936):ℕ):ℝ) := by
    intro x a hx hxa
    have := up_mul hx hb0 hxa hb2
    rw [←Nat.mul_assoc] at this
    exact this
  have ht1' := up her0 ht'
  have ht2' := up (mul_nonneg her0 hb0) ht1'
  have main : ∀ z i, |∑ k, ω k*Real.exp (R i*β k)*(4*β k)^z-
      ((∑ j ∈ range na, r^j/(j.factorial:ℝ)*∑ k, ω k*(4*β k)^(z+j))+∑ l ∈ range (n+1), δ i^(1+l)/((1+l).factorial:ℝ)*
        ∑ j ∈ range na, r^j/(j.factorial:ℝ)*∑ k, ω k*(4*β k)^(z+(l+1)+j))| ≤ er*b^z := by
    intro z i
    have h₁ := moment2 ω (fun k => 4*β k) hC.pos hbk r (δ i) (ρ:=ρ) (q:=κ) (fun k => by rw [hρ,le_div_iff₀ hp]; exact hrb k)
      (fun k => by rw [hκ,le_div_iff₀ hp]; exact hq' i k) z na (n+1+1)
    rw [sum_range_succ'] at h₁
    have e₁ : ∀ k, (r+δ i)*(4*β k) = R i*β k := fun k => by rw [←hR i]; ring
    simp only [e₁] at h₁
    refine le_trans (le_of_eq ?_) h₁
    congr 1
    simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul,add_zero,add_comm 1]
    ring
  constructor
  · refine momE_ok hf hσ hdots hpows fun i => ?_
    rw [pows_len]
    have := main 0 i
    simp only [zero_add,pow_zero,mul_one] at this ⊢
    unfold cellP
    simp only [pow_zero,mul_one]
    exact (mul_le_mul_of_nonneg_right this hp.le).trans ht'
  · refine momE_ok hf hσ hdots.tail hpows fun i => ?_
    rw [pows_len]
    have := main 1 i
    simp only [zero_add,pow_one] at this ⊢
    have e : 4*cellP ω β (R i) 1 = ∑ k, ω k*Real.exp (R i*β k)*(4*β k) := by
      unfold cellP; rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [e]
    have e₂ : ∀ l j, 1+(l+1)+j = l+1+1+j := fun l j => by omega
    simp only [e₂] at this
    exact (mul_le_mul_of_nonneg_right this hp.le).trans ht1'
  · refine momE_ok hf hσ hdots.tail.tail hpows fun i => ?_
    rw [pows_len]
    have := main 2 i
    simp only [zero_add] at this ⊢
    have e : 16*cellP ω β (R i) 2 = ∑ k, ω k*Real.exp (R i*β k)*(4*β k)^2 := by
      unfold cellP; rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [e]
    have e₂ : ∀ l j, 2+(l+1)+j = l+1+1+1+j := fun l j => by omega
    simp only [e₂] at this
    refine (mul_le_mul_of_nonneg_right this hp.le).trans (le_trans (le_of_eq (by ring)) ht2')

theorem moments_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {g : Blk} (hLM : 1 ≤ g.LM) {C : CellT} {U τ : ℝ} {ω β : Fin 48 → ℝ} (hC : CellTOK h M σ C U τ ω β)
    {R : ι → ℝ} {Rq : T} (hR : In h M σ R Rq) : MomOK h M σ ω β R (moments h g C Rq) := by
  have key : ∀ (r0 : ℕ) (s : Bool), MomOK h M σ ω β R (mom1 h g C Rq r0 s) := by
    intro r0 s
    have hp : (0:ℝ) < 2^56 := by positivity
    have hs := hf.s
    have c₁ : ((r0:ℝ)/2^10)*2^h.s = ((Nat.shiftLeft r0 (Nat.sub h.s 10):ℕ):ℝ) := by
      show _ = ((r0 <<< (h.s-10):ℕ):ℝ)
      rw [Nat.shiftLeft_eq,hs]; push_cast; ring
    have hd : In h M σ (fun i => R i/4-sg s*((r0:ℝ)/2^10))
        (close h 0 (conT h (not s) (Nat.shiftLeft r0 (Nat.sub h.s 10)) 0 (linT h false (Nat.shiftRight h.u 2) 0 (raw 0) Rq))) :=
      close_ok hf hσ (conT_ok hf (!s) (coef_ok c₁) (linT_ok hσ false (coef_ok (half_coef hf (m:=2) (by rw [hs]; norm_num))) (raw0 σ) hR)) fun i => by
        rw [sg_not]; simp only [sg,cond_false]
        have : ∀ q : ℝ, R i/4-q-(0+1*(1/2^2*R i)+-q) = 0 := fun q => by ring
        have := this (sg s*((r0:ℝ)/2^10))
        rw [neg_mul]
        unfold sg at this
        rw [this]; simp
    refine momT_ok hf hσ hC hLM s hd (fun i => by ring) (fun k => ?_) fun hb i k => ?_
    · rw [mul_assoc,sg_mul_abs]
      have h₁ := shift_nat (r0*C.b) 8
      refine le_trans ?_ (h₁.trans (le_of_eq (by push_cast; rfl)))
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (r0:ℝ)/2^10),abs_of_pos (by norm_num : (0:ℝ) < 4)]
      have := mul_le_mul_of_nonneg_left (hC.b k) (by positivity : (0:ℝ) ≤ (r0:ℝ)/2^8)
      push_cast
      calc
        _ = (r0:ℝ)/2^8*(|β k| *2^56) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    · have h₁ := mag_ok hσ hd hb i
      set mg := magT (close h 0 (conT h (not s) (Nat.shiftLeft r0 (Nat.sub h.s 10)) 0 (linT h false (Nat.shiftRight h.u 2) 0 (raw 0) Rq)))
      have h₂ : |R i/4-sg s*((r0:ℝ)/2^10)| *2^56 ≤ ((mg <<< (56-h.s):ℕ):ℝ) := by
        rw [Nat.shiftLeft_eq]; push_cast
        have e : (2:ℝ)^56 = 2^h.s*2^(56-h.s) := by rw [←pow_add,hs]
        rw [e,←mul_assoc]
        exact mul_le_mul_of_nonneg_right h₁ (by positivity)
      have h₃ := up_mul (a:=4*(mg <<< (56-h.s))) (x:=4*|R i/4-sg s*((r0:ℝ)/2^10)|) (by positivity) (abs_nonneg _) (by push_cast; push_cast at h₂; linarith) (hC.b k)
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
      refine le_trans (le_of_eq (by ring)) h₃
  exact key _ _
end W21
