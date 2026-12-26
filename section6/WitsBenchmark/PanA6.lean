/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PanA5

@[expose] public section

/-! Lane A, file 6: running sums over the nodes and the moments of a cell. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan.A
open Real Finset
open Pan (Is Runs RC Pol N0 one e0 ep SC pkz site Nd Gr G1 G2 grades pows moms arg hexp sqs expL exp12 Acc nodes forceL)
open Wits.Gaussian.V14.Outer (cheb evaluate ordinate)

/-! ### Constants of the orders -/
def t2 (n : ℕ) : ℕ := if n ≤ 8 then 136 else 152
def tm (n : ℕ) : ℕ := if n ≤ 8 then 140 else 156
structure GrOk (n : ℕ) (g : Gr) : Prop where
  two : ∃ B, RC g.T2 Pan.M2 102 (t2 n) B ∧ g.C2 = N0*N0+B
  four : RC g.T4 Pan.M4 104 (t2 n) g.B4
  m : ∃ B, RC g.Tm Pan.M20 120 (tm n) B ∧ g.Cm = N0*N0+B
theorem G1_ok {n : ℕ} (hn : n ≤ 8) : GrOk n G1 := by
  have e1 : t2 n = 136 := if_pos hn
  have e2 : tm n = 140 := if_pos hn
  refine ⟨⟨Pan.pf 256 48 (Pan.bd 102 136),?_,by decide +kernel⟩,?_,⟨Pan.pf 256 48 (Pan.bd 120 140),?_,by decide +kernel⟩⟩ <;> simp only [e1,e2]
  · exact ⟨by decide +kernel,by decide +kernel,rfl,by norm_num,by norm_num⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by norm_num,by norm_num⟩
  · exact ⟨by decide +kernel,by decide +kernel,rfl,by norm_num,by norm_num⟩
theorem G2_ok {n : ℕ} (hn : ¬n ≤ 8) : GrOk n G2 := by
  have e1 : t2 n = 152 := if_neg hn
  have e2 : tm n = 156 := if_neg hn
  refine ⟨⟨Pan.pf 256 48 (Pan.bd 102 152),?_,by decide +kernel⟩,?_,⟨Pan.pf 256 48 (Pan.bd 120 156),?_,by decide +kernel⟩⟩ <;> simp only [e1,e2]
  · exact ⟨by decide +kernel,by decide +kernel,rfl,by norm_num,by norm_num⟩
  · exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by norm_num,by norm_num⟩
  · exact ⟨by decide +kernel,by decide +kernel,rfl,by norm_num,by norm_num⟩
def Gs (n : ℕ) (gs : List Gr) : Prop := ∀ i < gs.length, GrOk (n+i) (gs.getD i G1)
theorem grades_ok : Gs 0 grades := by
  intro i hi
  have hi : i < 21 := hi
  rw [zero_add]
  interval_cases i
  all_goals first | exact G1_ok (by norm_num) | exact G2_ok (by norm_num)
theorem Gs.tail {n : ℕ} {g : Gr} {gs : List Gr} (h : Gs n (g::gs)) : GrOk n g ∧ Gs (n+1) gs :=
  ⟨by simpa using h 0 (by simp),fun i hi => by have := h (i+1) (by simpa using hi); rwa [List.getD_cons_succ,show n+(i+1) = n+1+i by omega] at this⟩

/-! ### Powers of `4 s` -/
theorem pows_cons (s q a : ℕ) (l : List ℕ) (g : Gr) (gs : List Gr) (p : ℕ) : pows s q (a::l) (g::gs) p =
    Pan.red g.T2 Pan.M2 102 [] (Nat.sub (Nat.add (Nat.mul p s) g.C2) (Nat.mul N0 (Nat.add p s))) fun p' => (a+p*q)::pows s q l gs p' := by
  have h : ∀ (a : ℕ) (m : List ℕ), (List.rec (motive := fun _ => List ℕ) [a] (fun h t _ => a::h::t) m : List ℕ) = a::m := fun a m => by cases m <;> rfl
  cases g with | mk T2 C2 T4 B4 Tm Cm =>
  have e : pows s q (a::l) (Gr.mk T2 C2 T4 B4 Tm Cm::gs) p = Pan.fc (Nat.add a (Nat.mul p q)) fun a => Pan.red T2 Pan.M2 102 [] (Nat.sub (Nat.add (Nat.mul p s) C2) (Nat.mul N0 (Nat.add p s))) fun p =>
      List.rec (motive := fun _ => List ℕ) [a] (fun h t _ => a::h::t) (pows s q l gs p) := rfl
  rw [e,Pan.fc_eq]; simp only [h]; rfl

theorem pows_ok {s : ℕ} {σ : ℝ → ℝ} (hs : Is s 20 σ) (q : ℕ) (l : List ℕ) : ∀ (gs : List Gr) (n p : ℕ) (a : ℝ → ℝ), Gs n gs → Is p 23 a →
    (pows s q l gs p).length ≤ l.length ∧ ((pows s q l gs p).length = l.length → ∃ (P : ℕ → ℕ) (ϖ : ℕ → ℝ → ℝ), ϖ 0 = a ∧
      (∀ i < l.length, Is (P i) 23 (ϖ i) ∧ (pows s q l gs p).getD i 0 = l.getD i 0+P i*q) ∧
      ∀ i, i+1 < l.length → ∀ v : ℝ, |v| ≤ 1 → |ϖ (i+1) v-4*(ϖ i v*σ v)| ≤ ep 102 (t2 (n+i))) := by
  induction l with
  | nil => exact fun gs n p a _ _ => ⟨le_rfl,fun _ => ⟨fun _ => 0,fun _ => a,rfl,fun i hi => absurd hi (by simp),fun i hi => absurd hi (by simp)⟩⟩
  | cons b l ih =>
    intro gs n p a hg hp
    cases gs with
    | nil => exact ⟨Nat.zero_le _,fun h => absurd h (by show ¬0 = _; simp)⟩
    | cons g gs =>
      obtain ⟨h0,h1⟩ := hg.tail
      obtain ⟨B,hB,hC⟩ := h0.two
      rw [pows_cons]
      rcases Pan.mul_is hB hC hp hs with h | ⟨p',h,c,h2,h3,-⟩ <;> simp only at h
      · rw [h]; exact ⟨Nat.zero_le _,fun h => absurd h (by simp)⟩
      · rw [h]
        obtain ⟨i1,i2⟩ := ih gs (n+1) p' c h1 h2
        refine ⟨by simpa using i1,fun hl => ?_⟩
        obtain ⟨P,ϖ,j0,j1,j2⟩ := i2 (by simpa using hl)
        refine ⟨fun i => Nat.casesOn i p P,fun i => Nat.casesOn i a ϖ,rfl,fun i hi => ?_,fun i hi v hv => ?_⟩
        · cases i with
          | zero => exact ⟨hp,by simp⟩
          | succ i => simpa using j1 i (by simpa using hi)
        · cases i with
          | zero =>
            show |ϖ 0 v-4*(a v*σ v)| ≤ _
            have := h3 v hv
            rw [j0]; rw [show a v*σ v*((2:ℝ)^104/2^102) = 4*(a v*σ v) by norm_num; ring] at this; exact this
          | succ i => rw [show n+(i+1) = n+1+i by omega]; exact j2 i (by simpa using hi) v hv

/-! ### Running sums -/
/-- the number `a` is a sum of packed polynomials with total weight `Q`; `f` is the sum of the computed functions with weights in units `2^-104` -/
def Acs (a Q : ℕ) (f : ℝ → ℝ) : Prop := ∃ p : Polynomial ℤ, (a:ℤ) = pkz p+N0*Q ∧ (∀ k, 24 ≤ k → p.coeff k = 0) ∧ (∀ k, |p.coeff k| ≤ Q*2^124) ∧
  ∀ v : ℝ, f v = Polynomial.aeval v p/2^208
theorem Acs.zero : Acs 0 0 (fun _ => 0) := ⟨0,by simp [pkz],fun _ _ => rfl,fun _ => by simp,fun v => by simp⟩
theorem Acs.add {a Q P q : ℕ} {f ϖ : ℝ → ℝ} (h : Acs a Q f) (hP : Is P 23 ϖ) : Acs (a+P*q) (Q+q) (fun v => f v+ϖ v*((q:ℝ)/2^104)) := by
  obtain ⟨p,h1,h2,h3,h4⟩ := h
  obtain ⟨r,hr,hrd,hra⟩ := hP
  refine ⟨p+Polynomial.C (q:ℤ)*r,?_,fun k hk => ?_,fun k => ?_,fun v => ?_⟩
  · rw [show pkz (p+Polynomial.C (q:ℤ)*r) = pkz p+q*pkz r by simp only [pkz,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]]
    push_cast; rw [h1,hr.eq]; ring
  · rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,h2 k hk,hrd k (by omega)]; simp
  · have k1 := h3 k
    have k2 : |(q:ℤ)*r.coeff k| ≤ q*2^124 := by
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg q)]; exact mul_le_mul_of_nonneg_left (hr.coeff_abs k) (Int.natCast_nonneg q)
    rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,Nat.cast_add]
    generalize (2:ℤ)^124 = B at *
    have := abs_add_le (p.coeff k) ((q:ℤ)*r.coeff k)
    linarith
  · show f v+ϖ v*((q:ℝ)/2^104) = _
    rw [h4,hra,map_add,map_mul,Polynomial.aeval_C]; simp only [algebraMap_int_eq,eq_intCast,Int.cast_natCast]
    rw [show (2:ℝ)^208 = 2^104*2^104 by rw [← pow_add]]; field_simp; (try ring)

theorem moms_cons (QN ln a : ℕ) (l : List ℕ) (g : Gr) (gs : List Gr) : moms QN ln (a::l) (g::gs) = Pan.red g.T4 Pan.M4 104 [] (Nat.sub (Nat.add a g.B4) QN) fun a =>
    Pan.red g.Tm Pan.M20 120 [] (Nat.sub (Nat.add (Nat.mul a ln) g.Cm) (Nat.mul N0 (Nat.add a ln))) fun a => a::moms QN ln l gs := by cases g; rfl
theorem moms_ok {Q ln : ℕ} (hQ : Q ≤ 2^120) {lam : ℝ → ℝ} (hl : Is ln 20 lam) (l : List ℕ) : ∀ (gs : List Gr) (n : ℕ), Gs n gs →
    (moms (N0*Q) ln l gs).length ≤ l.length ∧ ((moms (N0*Q) ln l gs).length = l.length → ∀ i < l.length, ∀ f, Acs (l.getD i 0) Q f →
      ∃ c, Is ((moms (N0*Q) ln l gs).getD i 0) 23 c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v-f v*lam v/2^16| ≤ ep 120 (tm (n+i))+|lam v|/2^16*ep 104 (t2 (n+i))) := by
  induction l with
  | nil => exact fun gs n _ => ⟨le_rfl,fun _ i hi => absurd hi (by simp)⟩
  | cons a l ih =>
    intro gs n hg
    cases gs with
    | nil => exact ⟨Nat.zero_le _,fun h => absurd h (by show ¬0 = _; simp)⟩
    | cons g gs =>
      obtain ⟨h0,h1⟩ := hg.tail
      obtain ⟨B,hB,hC⟩ := h0.m
      rw [moms_cons]
      rcases Pan.red_all g.T4 Pan.M4 104 (Nat.sub (Nat.add a g.B4) (N0*Q)) with h | h
      · rw [h]; exact ⟨Nat.zero_le _,fun h => absurd h (by simp)⟩
      rw [h]; set a' := Nat.shiftRight (Nat.land (Nat.sub (Nat.add a g.B4) (N0*Q)) Pan.M4) 104 with ha'
      clear_value a'
      rcases Pan.red_all g.Tm Pan.M20 120 (Nat.sub (Nat.add (Nat.mul a' ln) g.Cm) (Nat.mul N0 (Nat.add a' ln))) with k | k
      · rw [k]; exact ⟨Nat.zero_le _,fun h => absurd h (by simp)⟩
      rw [k]; set a'' := Nat.shiftRight (Nat.land (Nat.sub (Nat.add (Nat.mul a' ln) g.Cm) (Nat.mul N0 (Nat.add a' ln))) Pan.M20) 120 with ha''
      clear_value a''
      obtain ⟨i1,i2⟩ := ih gs (n+1) h1
      refine ⟨by simpa using i1,fun hh i hi f hf => ?_⟩
      cases i with
      | succ i =>
        rw [List.getD_cons_succ,show n+(i+1) = n+1+i by omega]; rw [List.getD_cons_succ] at hf
        exact i2 (by simpa using hh) i (by simpa using hi) f hf
      | zero =>
        rw [List.getD_cons_zero,add_zero]; rw [List.getD_cons_zero] at hf
        obtain ⟨p,p1,p2,p3,p4⟩ := hf
        have hQ' : (Q:ℤ) ≤ 2^120 := by exact_mod_cast hQ
        have R := Pan.red_is h0.four (a := a+g.B4) (b := N0*Q) (q := p) (fun k hk => p2 k (by omega))
          (fun k => (p3 k).trans ((mul_le_mul_of_nonneg_right hQ' (by positivity)).trans (by norm_num))) (by push_cast; rw [p1]; ring)
        obtain ⟨c,c1,c2⟩ : ∃ c, Is a' 23 c ∧ ∀ v : ℝ, |v| ≤ 1 → |c v-f v| ≤ ep 104 (t2 n) := by
          rcases R with r | ⟨U,r,c,r1,r2,-⟩
          · exact absurd ((h (Option ℕ) none some).symm.trans (r (Option ℕ) none some)) (Option.some_ne_none _)
          · have := (h (Option ℕ) none some).symm.trans (r (Option ℕ) none some)
            rw [Option.some.inj this]
            exact ⟨c,r1,fun v hv => by have := r2 v hv; rwa [show (2:ℝ)^(104+104) = 2^208 from rfl,← p4] at this⟩
        obtain ⟨d,d1,d2⟩ : ∃ d, Is a'' 23 d ∧ ∀ v : ℝ, |v| ≤ 1 → |d v-c v*lam v*(2^104/2^120)| ≤ ep 120 (tm n) := by
          rcases Pan.mul_is hB hC c1 hl with r | ⟨U,r,c,r1,r2,-⟩
          · exact absurd ((k (Option ℕ) none some).symm.trans (r (Option ℕ) none some)) (Option.some_ne_none _)
          · have := (k (Option ℕ) none some).symm.trans (r (Option ℕ) none some)
            rw [Option.some.inj this]
            exact ⟨c,r1,r2⟩
        refine ⟨d,d1,fun v hv => ?_⟩
        rw [show d v-f v*lam v/2^16 = (d v-c v*lam v*(2^104/2^120))+lam v/2^16*(c v-f v) by
          rw [show ((2:ℝ)^104/2^120) = 1/2^16 by norm_num]; ring]
        refine (abs_add_le _ _).trans (add_le_add (d2 v hv) ?_)
        rw [abs_mul,abs_div,abs_of_pos (show (0:ℝ) < 2^16 by positivity)]
        exact mul_le_mul_of_nonneg_left (c2 v hv) (by positivity)

/-! ### All nodes of a cell -/
/-- error of the power `n` at a node: `aE n + bE n * E` -/
def aE : ℕ → ℝ
  | 0 => 1/2^71
  | n+1 => 1.0805*aE n+ep 102 (t2 n)
def bE : ℕ → ℝ
  | 0 => 1/2^71
  | n+1 => 1.0805*bE n+5/2^71
theorem ep_nn (s t : ℕ) : 0 ≤ ep s t := by unfold ep; positivity
theorem aE_nn : ∀ n, 0 ≤ aE n
  | 0 => by unfold aE; positivity
  | n+1 => by have := aE_nn n; have := ep_nn 102 (t2 n); unfold aE; positivity
theorem bE_nn : ∀ n, 0 ≤ bE n
  | 0 => by unfold bE; positivity
  | n+1 => by have := bE_nn n; unfold bE; positivity

theorem pow_err {E x σ : ℝ} {ϖ : ℕ → ℝ} (hE : 0 ≤ E) (hx : |x| ≤ 1.0804) (hσ : |x-4*σ| ≤ 1/2^71) (h0 : |E-ϖ 0| ≤ aE 0+bE 0*E) {N : ℕ} (hN : N ≤ 21)
    (h : ∀ i, i+1 < N → |ϖ (i+1)-4*(ϖ i*σ)| ≤ ep 102 (t2 i)) : ∀ i < N, |E*x^i-ϖ i| ≤ aE i+bE i*E := by
  intro i
  induction i with
  | zero => intro _; rwa [pow_zero,mul_one]
  | succ i ih =>
    intro hi
    have h1 := ih (by omega); have h2 := h i hi
    have h3 : |4*σ| ≤ 1.0805 := by
      have := abs_sub_abs_le_abs_sub (4*σ) x; rw [abs_sub_comm] at this; linarith [show (1:ℝ)/2^71 ≤ 0.0001 by norm_num]
    have h4 : |E*x^i| ≤ 5*E := by
      rw [abs_mul,abs_of_nonneg hE,abs_pow,mul_comm]
      refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) hx i).trans ((pow_le_pow_right₀ (by norm_num) (show i ≤ 20 by omega)).trans (by norm_num))) hE
    rw [show E*x^(i+1)-ϖ (i+1) = 4*σ*(E*x^i-ϖ i)+E*x^i*(x-4*σ)-(ϖ (i+1)-4*(ϖ i*σ)) by rw [pow_succ]; ring]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (b := 1.0805*(aE i+bE i*E)) (d := 5*E*(1/2^71)) ?_ ?_)) h2).trans (le_of_eq ?_))
    · rw [abs_mul]; exact mul_le_mul h3 h1 (abs_nonneg _) (by norm_num)
    · rw [abs_mul]; exact mul_le_mul h4 hσ (abs_nonneg _) (by positivity)
    · rw [aE,bE]; ring

/-- what is known at one node: the offset, the input, the exponential -/
structure NodeV (V : List ℕ) (p0 p1 L : ℕ) (n : Nd) (w : ℝ) (E x : ℝ → ℝ) : Prop where
  w0 : 0.002 ≤ w
  q : |(n.q:ℝ)/2^104-w| ≤ 1/2^104
  size : ∀ v : ℝ, |v| ≤ 1 → 0 ≤ E v ∧ |x v| ≤ 1.0804
  run : ∀ (k : ℕ → ℕ → ℕ → Acc) (r : List ℕ) (sx : List (ℕ × ℕ)),
    (site .bad V p0 p1 n fun s X => arg .bad L X s fun a => hexp .bad a expL exp12 fun h => sqs .bad 10 h fun e => k s X e) = .ok r sx →
    ∃ s X e σ η, k s X e = .ok r sx ∧ Is s 20 σ ∧ Is e 23 η ∧ ∀ v : ℝ, |v| ≤ 1 → |x v-4*σ v| ≤ 1/2^71 ∧ |E v-η v| ≤ 1/2^71*max 1 (E v)

theorem nodes_cons (V : List ℕ) (p0 p1 L : ℕ) (n : Nd) (l : List Nd) (m : List ℕ) (r : List (ℕ × ℕ)) :
    nodes V p0 p1 L (n::l) m r = (site .bad V p0 p1 n fun s X => arg .bad L X s fun a => hexp .bad a expL exp12 fun h => sqs .bad 10 h fun e =>
      forceL .bad (pows s n.q m grades e) fun m => nodes V p0 p1 L l m ((s,X)::r)) := by cases n; rfl

theorem small_E {i : ℕ} (hi : i < 21) : aE i ≤ 1/2 ∧ bE i ≤ 1/2 := by
  have H : ∀ i, aE i ≤ 2^i/2^40 ∧ bE i ≤ 2^i/2^40 := fun i => by
    induction i with
    | zero => constructor <;> norm_num [aE,bE]
    | succ i ih =>
      have h1 : ep 102 (t2 i) ≤ 1/2^49 := by unfold t2; split_ifs <;> norm_num [ep]
      have h2 : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
      have h3 : (1:ℝ)/2^40 ≤ 2^i/2^40 := div_le_div_of_nonneg_right h2 (by positivity)
      have h4 : (2:ℝ)^(i+1)/2^40 = 2*(2^i/2^40) := by ring
      rw [h4]; generalize (2:ℝ)^i/2^40 = x at *
      norm_num at h1 h3
      constructor
      · rw [aE]; linarith [ih.1]
      · rw [bE]; norm_num; linarith [ih.2]
  have h5 : (2:ℝ)^i/2^40 ≤ 1/2 := by
    have : (2:ℝ)^i ≤ 2^20 := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (div_le_div_of_nonneg_right this (by positivity)).trans (by norm_num)
  exact ⟨(H i).1.trans h5,(H i).2.trans h5⟩
theorem node_term {w q E y ϖ a b : ℝ} (hw : 0.002 ≤ w) (hq : |q-w| ≤ 1/2^104) (hE : 0 ≤ E) (hy : |y| ≤ 5*E) (ha : 0 ≤ a ∧ a ≤ 1/2) (hb : 0 ≤ b ∧ b ≤ 1/2) (h : |y-ϖ| ≤ a+b*E) :
    |w*y-ϖ*q| ≤ (a+1/2^90)*w+(b+1/2^90)*(w*E) := by
  have h1 : |ϖ| ≤ 6*E+1 := by
    have := abs_sub_abs_le_abs_sub ϖ y; rw [abs_sub_comm] at this
    linarith [mul_le_mul_of_nonneg_right hb.2 hE]
  rw [show w*y-ϖ*q = w*(y-ϖ)-ϖ*(q-w) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ w by linarith)]
  have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ w by linarith)
  have h3 := mul_le_mul h1 hq (abs_nonneg _) (by positivity)
  have h4 : (6*E+1)*(1/2^104) ≤ 1/2^90*w+1/2^90*(w*E) := by
    have k1 : (1:ℝ)/2^104 ≤ 1/2^90*w := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity)); norm_num
    have k2 : 6*(1/2^104) ≤ 1/2^90*w := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity)); norm_num
    have := mul_le_mul_of_nonneg_right k2 hE; linarith
  linarith

theorem max_le (E : ℝ) (hE : 0 ≤ E) : max 1 E ≤ 1+E := max_le_iff.mpr ⟨by linarith,by linarith⟩
theorem nodes_ok {V : List ℕ} {p0 p1 L : ℕ} (l : List Nd) : ∀ (js : List (ℝ × (ℝ → ℝ) × (ℝ → ℝ))), List.Forall₂ (fun n j => NodeV V p0 p1 L n j.1 j.2.1 j.2.2) l js →
    ∀ (m : List ℕ) (r : List (ℕ × ℕ)) (m' : List ℕ) (r' : List (ℕ × ℕ)), m.length ≤ 21 → nodes V p0 p1 L l m r = .ok m' r' → m'.length ≤ m.length ∧ (m'.length = m.length →
      ∀ i < m.length, ∀ (Q : ℕ) (f S W M : ℝ → ℝ), Acs (m.getD i 0) Q f → (∀ v : ℝ, |v| ≤ 1 → |S v-f v| ≤ (aE i+1/2^90)*W v+(bE i+1/2^90)*M v) →
        ∃ f', Acs (m'.getD i 0) (Q+(l.map Nd.q).sum) f' ∧ ∀ v : ℝ, |v| ≤ 1 → |S v+(js.map fun j => j.1*(j.2.1 v*j.2.2 v^i)).sum-f' v| ≤
          (aE i+1/2^90)*(W v+(js.map fun j => j.1).sum)+(bE i+1/2^90)*(M v+(js.map fun j => j.1*j.2.1 v).sum)) := by
  induction l with
  | nil =>
    intro js hj m r m' r' _ h
    cases hj
    have h : Acc.ok m r = .ok m' r' := h
    injection h with h1 h2; subst h1
    exact ⟨le_rfl,fun _ i _ Q f S W M hf hS => ⟨f,by simpa using hf,fun v hv => by simpa using hS v hv⟩⟩
  | cons n l ih =>
    intro js hj m r m' r' hm h
    cases hj with
    | @cons _ j _ js hn hj =>
    rw [nodes_cons] at h
    obtain ⟨s,X,e,σ,η,h1,hs,he,hv⟩ := hn.run (fun s X e => forceL .bad (pows s n.q m grades e) fun m => nodes V p0 p1 L l m ((s,X)::r)) _ _ h
    obtain ⟨g1,g2⟩ := pows_ok hs n.q m grades 0 e η grades_ok he
    generalize hP : pows s n.q m grades e = m₁ at *
    have h1 : nodes V p0 p1 L l m₁ ((s,X)::r) = .ok m' r' := by
      cases m₁ with
      | nil => exact absurd (show Acc.bad = Acc.ok m' r' from h1) (by simp)
      | cons a m₁ => exact h1
    obtain ⟨i1,i2⟩ := ih js hj m₁ _ m' r' (g1.trans hm) h1
    refine ⟨i1.trans g1,fun hl i hi Q f S W M hf hS => ?_⟩
    have hl1 : m₁.length = m.length := le_antisymm g1 (by omega)
    obtain ⟨P,ϖ,q0,q1,q2⟩ := g2 hl1
    obtain ⟨k1,k2⟩ := q1 i hi
    have hA := hf.add (q := n.q) k1
    rw [← k2] at hA
    obtain ⟨f',f1,f2⟩ := i2 (by omega) i (by omega) _ _ (fun v => S v+j.1*(j.2.1 v*j.2.2 v^i)) (fun v => W v+j.1) (fun v => M v+j.1*j.2.1 v) hA fun v hv' => by
      obtain ⟨s1,s2⟩ := hn.size v hv'
      obtain ⟨t1,t2'⟩ := hv v hv'
      have t3 := pow_err (E := j.2.1 v) (x := j.2.2 v) (σ := σ v) (ϖ := fun i => ϖ i v) s1 s2 t1 (by
        show |j.2.1 v-ϖ 0 v| ≤ _
        rw [q0]; refine t2'.trans ((mul_le_mul_of_nonneg_left (max_le _ s1) (by positivity)).trans (le_of_eq ?_)); unfold aE bE; ring) hm
        (fun i hi => by have := q2 i hi v hv'; rwa [zero_add] at this) i hi
      have t4 : |j.2.1 v*j.2.2 v^i| ≤ 5*j.2.1 v := by
        rw [abs_mul,abs_of_nonneg s1,abs_pow,mul_comm]
        exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) s2 i).trans ((pow_le_pow_right₀ (by norm_num) (show i ≤ 20 by omega)).trans (by norm_num))) s1
      have t5 := small_E (show i < 21 by omega)
      have t6 := node_term hn.w0 hn.q s1 t4 ⟨aE_nn i,t5.1⟩ ⟨bE_nn i,t5.2⟩ t3
      rw [show S v+j.1*(j.2.1 v*j.2.2 v^i)-(f v+ϖ i v*((n.q:ℝ)/2^104)) = (S v-f v)+(j.1*(j.2.1 v*j.2.2 v^i)-ϖ i v*((n.q:ℝ)/2^104)) by ring]
      refine (abs_add_le _ _).trans ((add_le_add (hS v hv') t6).trans (le_of_eq (by ring)))
    refine ⟨f',by simpa [add_assoc] using f1,fun v hv' => ?_⟩
    have := f2 v hv'
    simp only [List.map_cons,List.sum_cons]
    simpa only [add_assoc] using this
end PanPlan.A
end
