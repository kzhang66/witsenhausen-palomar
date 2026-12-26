/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PanA6

@[expose] public section

/-! Lane A, file 7: one node and one cell. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan.A
open Real Finset
open Pan (Is Runs N0 e0 ep SC site Nd Cd Cel pows moms arg hexp sqs expL exp12 Acc nodes combs comb grades)
open Wits.Gaussian.V14.Outer (cheb evaluate ordinate)

/-- the exponential of a node in the scale of the test -/
def nE (sh : ℕ) (x S : ℝ → ℝ) (v : ℝ) : ℝ := 2^sh*exp (-((x v)^2+(S v)^2)/2)
theorem nE_pow (sh : ℕ) (x S : ℝ → ℝ) (v : ℝ) : exp (-(((x v)^2+(S v)^2)/2^11-sh*Real.log 2/2^10))^(2^10) = nE sh x S v := by
  have h2 : (2:ℝ)^sh = exp (sh*Real.log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
  rw [nE,h2,← exp_add,← exp_nat_mul]; congr 1; push_cast; ring

theorem arg_err {x χ S σ lg l c : ℝ} (hx : |x| ≤ 10) (hS : |S| ≤ 0.2701) (h1 : |x-χ| ≤ 1.3237e7/2^104) (h2 : |S-σ| ≤ 1.2282e9/2^104)
    (h3 : |l-lg| ≤ 1/2^209) (h4 : |c-((χ*χ+σ*σ)/2^11-l/2^10)| ≤ ep 115 128) : |(x^2+S^2)/2^11-lg/2^10-c| ≤ 2/3/2^84 := by
  have sq : ∀ {x χ B e : ℝ}, |x| ≤ B → |x-χ| ≤ e → e ≤ 1/2^70 → |x^2-χ*χ| ≤ e*(2*B+1/2^70) := fun {x χ B e} hx h he => by
    rw [show x^2-χ*χ = (x-χ)*(2*x-(x-χ)) by ring,abs_mul]
    refine mul_le_mul h ((abs_sub _ _).trans (add_le_add ?_ (h.trans he))) (abs_nonneg _) ((abs_nonneg _).trans h)
    rw [abs_mul,abs_two]; exact mul_le_mul_of_nonneg_left hx (by norm_num)
  have k1 := sq hx h1 (by norm_num)
  have k2 := sq hS h2 (by norm_num)
  rw [show (x^2+S^2)/2^11-lg/2^10-c = ((x^2-χ*χ)/2^11+(S^2-σ*σ)/2^11)+((l-lg)/2^10-(c-((χ*χ+σ*σ)/2^11-l/2^10))) by ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ((abs_sub _ _).trans (add_le_add ?_ h4))).trans
    (?_ : (1.3237e7/2^104*(2*10+1/2^70)/2^11+1.2282e9/2^104*(2*0.2701+1/2^70)/2^11)+(1/2^209/2^10+ep 115 128) ≤ 2/3/2^84))
  · rw [abs_div,abs_of_pos (show (0:ℝ) < 2^11 by positivity)]; exact div_le_div_of_nonneg_right k1 (by positivity)
  · rw [abs_div,abs_of_pos (show (0:ℝ) < 2^11 by positivity)]; exact div_le_div_of_nonneg_right k2 (by positivity)
  · rw [abs_div,abs_of_pos (show (0:ℝ) < 2^10 by positivity)]; exact div_le_div_of_nonneg_right h3 (by positivity)
  · unfold ep; norm_num

theorem alpha_le {x S : ℝ} {sh : ℕ} (hx : |x| ≤ 10) (hS : |S| ≤ 0.2701) (hsh : sh ≤ 48) : |(x^2+S^2)/2^11-sh*Real.log 2/2^10| ≤ 0.06 := by
  have h1 : x^2 ≤ 10^2 := sq_le_sq' (by linarith [(abs_le.mp hx).1]) (abs_le.mp hx).2
  have h2 : S^2 ≤ 0.2701^2 := sq_le_sq' (by linarith [(abs_le.mp hS).1]) (abs_le.mp hS).2
  have h3 : (sh:ℝ) ≤ 48 := by exact_mod_cast hsh
  have h4 := Real.log_two_lt_d9
  have h5 := Real.log_two_gt_d9
  have h6 : (sh:ℝ)*Real.log 2 ≤ 48*0.6931471808 := mul_le_mul h3 h4.le (by linarith) (by norm_num)
  have h7 : 0 ≤ (sh:ℝ)*Real.log 2 := by positivity
  rw [abs_le]; constructor <;> norm_num at h1 h2 h6 ⊢ <;> linarith [sq_nonneg x,sq_nonneg S]

theorem L_le {L sh : ℕ} (hsh : sh ≤ 48) (hL : |(L:ℝ)/2^209-sh*Real.log 2| ≤ 1/2^209) : L ≤ 2^250 := by
  have h3 : (sh:ℝ) ≤ 48 := by exact_mod_cast hsh
  have h6 : (sh:ℝ)*Real.log 2 ≤ 48*0.6931471808 := mul_le_mul h3 Real.log_two_lt_d9.le (log_nonneg (by norm_num)) (by norm_num)
  have h7 := (abs_le.mp hL).2
  have h8 : (L:ℝ)/2^209 ≤ 2^41 := by linarith [show (1:ℝ)/2^209 ≤ 1 by norm_num,show (48*0.6931471808+1:ℝ) ≤ 2^41 by norm_num]
  rw [div_le_iff₀ (by positivity),← pow_add] at h8; exact_mod_cast h8

/-- values of the trial that are given to the nodes -/
def VOk (V : List ℕ) (f : ℕ → ℝ → ℝ) : Prop := V.length ≤ 11 ∧ ∀ k < V.length, ∃ c, Is (V.getD k 0) 20 c ∧ ∀ v : ℝ, |v| ≤ 1 → |f k v-c v| ≤ 1.1165e8/2^104 ∧ |c v| ≤ 1
def Sg (V : List ℕ) (f : ℕ → ℝ → ℝ) (z v : ℝ) : ℝ := ∑ k ∈ range V.length, cheb k z*f k v
def Xi (f0 f1 : ℝ → ℝ) (z v : ℝ) : ℝ := ((1-z)*f0 v+(1+z)*f1 v)/2/5
structure CutOk (p : ℕ) (f : ℝ → ℝ) : Prop where
  near : Near p f 5.7545e7
  size : ∀ v : ℝ, |v| ≤ 1 → |f v| ≤ 50

theorem node_ok {n : Nd} {z w : ℝ} (hn : NodeN n z w (fun _ => 1)) (hz : |z| ≤ 1) (hw : 0.002 ≤ w) {V : List ℕ} {f : ℕ → ℝ → ℝ} (hV : VOk V f)
    {p0 p1 : ℕ} {f0 f1 : ℝ → ℝ} (h0 : CutOk p0 f0) (h1 : CutOk p1 f1) (hS : ∀ v : ℝ, |v| ≤ 1 → |Sg V f z v| ≤ 0.2701)
    {L sh : ℕ} (hsh : sh ≤ 48) (hL : |(L:ℝ)/2^209-sh*Real.log 2| ≤ 1/2^209) :
    NodeV V p0 p1 L n w (nE sh (Xi f0 f1 z) (Sg V f z)) (fun v => 4*Sg V f z v) := by
  have hx : ∀ v : ℝ, |v| ≤ 1 → |Xi f0 f1 z v| ≤ 10 := fun v hv => by
    have a0 := abs_le.mp (h0.size v hv); have a1 := abs_le.mp (h1.size v hv); have hz := abs_le.mp hz
    have b0 := mul_le_mul_of_nonneg_left a0.2 (show 0 ≤ 1-z by linarith)
    have b1 := mul_le_mul_of_nonneg_left a0.1 (show 0 ≤ 1-z by linarith)
    have b2 := mul_le_mul_of_nonneg_left a1.2 (show 0 ≤ 1+z by linarith)
    have b3 := mul_le_mul_of_nonneg_left a1.1 (show 0 ≤ 1+z by linarith)
    unfold Xi; rw [abs_le]; constructor <;> linarith
  refine ⟨hw,hn.q,fun v hv => ⟨by unfold nE; positivity,?_⟩,fun k r sx h => ?_⟩
  · rw [abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num)]; linarith [hS v hv]
  have nb : (Acc.bad:Acc) ≠ Acc.ok r sx := by simp
  rcases site_near hn hV.1 (by norm_num) hV.2 (by norm_num) (by norm_num) h0.near h1.near h0.size h1.size with b | ⟨s,X,hk,⟨σ,hσ,hσ'⟩,⟨χ,hχ,hχ'⟩⟩
  · exact absurd ((b _ _ _).symm.trans h) nb
  replace h := (hk _ _ _).symm.trans h
  obtain ⟨a,-,⟨c,hc,hc'⟩,h⟩ := (arg_is hχ hσ (L_le hsh hL)).hit h nb
  have hσ1 : ∀ v : ℝ, |v| ≤ 1 → |Sg V f z v-σ v| ≤ 1.2282e9/2^104 := fun v hv => (hσ' v hv).trans (by simp; norm_num)
  have hχ1 : ∀ v : ℝ, |v| ≤ 1 → |Xi f0 f1 z v-χ v| ≤ 1.3237e7/2^104 := fun v hv => (hχ' v hv).trans (by norm_num)
  obtain ⟨h',-,⟨g,hg,hg'⟩,h⟩ := (exp_is (α := fun v => ((Xi f0 f1 z v)^2+(Sg V f z v)^2)/2^11-sh*Real.log 2/2^10) hc
    (fun v hv => alpha_le (hx v hv) (hS v hv) hsh) fun v hv => arg_err (l := (L:ℝ)/2^209) (hx v hv) (hS v hv) (hχ1 v hv) (hσ1 v hv) hL
      (by have := hc' v hv; rwa [show (L:ℝ)/2^219 = (L:ℝ)/2^209/2^10 by rw [div_div,← pow_add]] at this)).hit h nb
  obtain ⟨e,-,⟨η,hη,hη'⟩,h⟩ := (sqs_is 10 (f := fun v => exp (-(((Xi f0 f1 z v)^2+(Sg V f z v)^2)/2^11-sh*Real.log 2/2^10))) (δ := 1/2^82) hg (by positivity)
    (fun v hv => ⟨(exp_pos _).le,(hg' v hv).trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))⟩) (by unfold ep; norm_num)).hit h nb
  refine ⟨s,X,e,σ,η,h,hσ,hη,fun v hv => ⟨?_,?_⟩⟩
  · rw [← mul_sub,abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num)]
    refine (mul_le_mul_of_nonneg_left (hσ1 v hv) (by norm_num)).trans (by norm_num)
  · have := hη' v hv
    rw [nE_pow] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by unfold ep; norm_num) (zero_le_one.trans (le_max_left _ _)))

/-! ### Half the length of a cell -/
theorem len_is {p0 p1 : ℕ} {f0 f1 : ℝ → ℝ} {e : ℝ} (h0 : Near p0 f0 e) (h1 : Near p1 f1 e) :
    Runs (fun _ z k => Pan.red Pan.T4 Pan.M4 104 z (Nat.sub (Nat.add (Nat.shiftLeft p1 103) Pan.B4) (Nat.shiftLeft p0 103)) k) fun Y =>
      Near Y (fun v => (f1 v-f0 v)/2) (e+24) := by
  obtain ⟨c0,⟨p,hp,hpd,hpa⟩,g0⟩ := h0
  obtain ⟨c1,⟨q,hq,hqd,hqa⟩,g1⟩ := h1
  have h := Pan.lin_is Pan.rc4 (P := p1*2^103) (N := p0*2^103) (d := 20) (q := Polynomial.C (2^103)*(q-p)) ?_ (by norm_num) (fun k hk => ?_) fun k => ?_
  · have e1 : Nat.sub (Nat.add (Nat.shiftLeft p1 103) Pan.B4) (Nat.shiftLeft p0 103) = Nat.sub (Nat.add (p1*2^103) Pan.B4) (p0*2^103) := by
      show p1 <<< 103+Pan.B4-p0 <<< 103 = _; rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]; rfl
    rw [e1]
    refine h.imp fun Y ⟨c,h1,h2⟩ => ⟨c,h1,fun v hv => ?_⟩
    have h3 := h2 v hv
    rw [show Polynomial.aeval v (Polynomial.C (2^103)*(q-p))/(2:ℝ)^(104+104) = (c1 v-c0 v)/2 by
      rw [hpa,hqa,map_mul,map_sub,Polynomial.aeval_C]; simp only [algebraMap_int_eq,eq_intCast]; push_cast; field_simp; (try ring),abs_sub_comm,e0_eq] at h3
    have k0 := g0 v hv; have k1 := g1 v hv
    show |(f1 v-f0 v)/2-c v| ≤ _
    rw [show (f1 v-f0 v)/2-c v = (f1 v-c1 v)/2-(f0 v-c0 v)/2+((c1 v-c0 v)/2-c v) by ring]
    rw [abs_le] at h3 k0 k1 ⊢
    rw [add_div]; constructor <;> linarith [h3.1,h3.2,k0.1,k0.2,k1.1,k1.2]
  · rw [show Pan.pkz (Polynomial.C (2^103)*(q-p)) = 2^103*(Pan.pkz q-Pan.pkz p) by simp only [Pan.pkz,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C]]
    push_cast; rw [hp.eq,hq.eq]; ring
  · rw [Polynomial.coeff_C_mul,Polynomial.coeff_sub,hpd k hk,hqd k hk]; simp
  · rw [Polynomial.coeff_C_mul,Polynomial.coeff_sub]
    have b1 := abs_le.mp (hp.coeff_abs k)
    have b2 := abs_le.mp (hq.coeff_abs k)
    rw [abs_le]; norm_num at b1 b2 ⊢; constructor <;> linarith [b1.1,b1.2,b2.1,b2.2]

/-! ### The moments of a cell -/
theorem cell_eq (nds : List Nd) (QN : ℕ) (Ts : List ℕ) (shift p0 p1 : ℕ) (d : Cd) (c0 : List ℤ) (cs : List (List ℤ)) : Pan.cell nds QN Ts shift p0 p1 d (c0::cs) =
    comb .bad Ts Pan.P0c (Nat.add (Nat.shiftLeft shift 104) (Nat.div (Nat.shiftLeft d.c 208) 135)) c0 fun v0 =>
      Pan.fL .bad (combs Ts cs) fun V => Pan.red Pan.T4 Pan.M4 104 .bad (Nat.sub (Nat.add (Nat.shiftLeft p1 103) Pan.B4) (Nat.shiftLeft p0 103)) fun ln =>
      Pan.Acc.rec (motive := fun _ => Cel) .bad (fun m sx => Pan.fL .bad (moms QN ln m grades) fun A => .ok A (v0::V) p0 p1 sx) (nodes (v0::V) p0 p1 d.L nds Pan.zeros21 []) := by
  cases d; rfl
theorem sum_q : ∀ (l : List Nd) (js : List ((ℝ) × (ℝ → ℝ) × (ℝ → ℝ))), List.Forall₂ (fun n (j : ℝ × (ℝ → ℝ) × (ℝ → ℝ)) => |(n.q:ℝ)/2^104-j.1| ≤ 1/2^104) l js →
    (((l.map Nd.q).sum:ℕ):ℝ)/2^104 ≤ (js.map fun j => j.1+1/2^104).sum
  | _,_,.nil => by simp
  | _,_,.cons h t => by
    have := sum_q _ _ t
    simp only [List.map_cons,List.sum_cons]; rw [Nat.cast_add,add_div]
    linarith [(abs_le.mp h).2]

/-- **a cell**: the literals `B` are the sums of the nodes times half the length -/
theorem cell_ok {nds : List Nd} {Ts : List ℕ} {shift p0 p1 v0 : ℕ} {d : Cd} {c0 : List ℤ} {cs : List (List ℤ)} {f0 f1 : ℝ → ℝ} (h0 : CutOk p0 f0) (h1 : CutOk p1 f1)
    (hc0 : ∀ (β : Type) (z : β) (k : ℕ → β), comb z Ts Pan.P0c (Nat.add (Nat.shiftLeft shift 104) (Nat.div (Nat.shiftLeft d.c 208) 135)) c0 k = k v0)
    {js : List (ℝ × (ℝ → ℝ) × (ℝ → ℝ))} (hj : List.Forall₂ (fun n j => NodeV (v0::combs Ts cs) p0 p1 d.L n j.1 j.2.1 j.2.2) nds js) (hQ : (nds.map Nd.q).sum ≤ 2^120)
    {B A V : List ℕ} {q0 q1 : ℕ} {sx : List (ℕ × ℕ)} (h : Pan.cell nds (N0*(nds.map Nd.q).sum) Ts shift p0 p1 d (c0::cs) = .ok A V q0 q1 sx) (hA : A = B) (hB : B.length = 21) :
    ∃ lam : ℝ → ℝ, (∀ v : ℝ, |v| ≤ 1 → |(f1 v-f0 v)/2-lam v| ≤ 1/2^77) ∧ ∀ i < 21, ∃ f' c : ℝ → ℝ, Is (B.getD i 0) 23 c ∧ ∀ v : ℝ, |v| ≤ 1 →
      |(js.map fun j => j.1*(j.2.1 v*j.2.2 v^i)).sum-f' v| ≤ (aE i+1/2^90)*(js.map fun j => j.1).sum+(bE i+1/2^90)*(js.map fun j => j.1*j.2.1 v).sum ∧
      |c v-f' v*lam v/2^16| ≤ ep 120 (tm i)+|lam v|/2^16*ep 104 (t2 i) := by
  have nb : ∀ A V p q sx, (Cel.bad:Cel) ≠ Cel.ok A V p q sx := by simp
  rw [cell_eq,hc0,fL_eq] at h
  obtain ⟨ln,-,⟨lam,hl,hl'⟩,h⟩ := (len_is h0.near h1.near).hit h (nb _ _ _ _ _)
  cases hN : nodes (v0::combs Ts cs) p0 p1 d.L nds Pan.zeros21 [] with
  | bad => rw [hN] at h; exact absurd h (nb _ _ _ _ _)
  | ok m sx' =>
    rw [hN] at h
    replace h : Cel.ok (moms (N0*(nds.map Nd.q).sum) ln m grades) (v0::combs Ts cs) p0 p1 sx' = Cel.ok A V q0 q1 sx := by
      rw [← h]; exact (fL_eq Cel.bad (moms (N0*(nds.map Nd.q).sum) ln m grades) fun A => Cel.ok A (v0::combs Ts cs) p0 p1 sx').symm
    injection h with h _ _ _ _
    have z21 : Pan.zeros21.length = 21 := rfl
    obtain ⟨i1,i2⟩ := nodes_ok nds js hj Pan.zeros21 [] m sx' (by rw [z21]) hN
    obtain ⟨k1,k2⟩ := moms_ok hQ hl m grades 0 grades_ok
    rw [h,hA] at k1 k2; rw [z21] at i1 i2
    have hm : m.length = 21 := by omega
    refine ⟨lam,fun v hv => (hl' v hv).trans (by norm_num),fun i hi => ?_⟩
    obtain ⟨f',f1',f2⟩ := i2 hm i hi 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (by
      have : Pan.zeros21.getD i 0 = 0 := by unfold Pan.zeros21; interval_cases i <;> rfl
      rw [this]; exact Acs.zero) (fun v _ => by simp)
    rw [zero_add] at f1'
    obtain ⟨c,c1,c2⟩ := k2 (by rw [hB,hm]) i (by omega) f' f1'
    rw [zero_add] at c2
    exact ⟨f',c,c1,fun v hv => ⟨by simpa only [zero_add] using f2 v hv,c2 v hv⟩⟩

/-! ### Errors of the moments -/
/-- **the errors that the test guarantees** -/
def momErr' (n : ℕ) : ℝ := if n ≤ 8 then (7*n+4)/2^80 else (n-8)/2^61
def aT (n : ℕ) : ℝ := [0.5,24.56,50.55,78.64,108.99,141.78,177.21,215.49,256.85,301.54,1573255.36,3272831.97,5109224.49,7093446.61,9237398.61,11553938.75,14056960.37,16761475.23,19683703.54,22841171.23,26252815.07].getD n 0
def bT (n : ℕ) : ℝ := [0.5,3.06,5.82,8.8,12.02,15.5,19.26,23.33,27.72,32.47,37.6,43.14,49.13,55.6,62.59,70.14,78.3,87.12,96.65,106.95,118.07].getD n 0
theorem tab_ok {n : ℕ} (hn : n < 21) : aE n ≤ aT n/2^70 ∧ bE n ≤ bT n/2^70 := by
  have sA : ∀ n < 20, 1.0805*(aT n/2^70)+ep 102 (t2 n) ≤ aT (n+1)/2^70 := fun n hn => by interval_cases n <;> norm_num [aT,t2,ep]
  have sB : ∀ n < 20, 1.0805*(bT n/2^70)+5/2^71 ≤ bT (n+1)/2^70 := fun n hn => by interval_cases n <;> norm_num [bT]
  induction n with
  | zero => constructor <;> norm_num [aE,bE,aT,bT]
  | succ n ih =>
    have ih := ih (by omega)
    exact ⟨(by rw [aE]; linarith [ih.1] : aE (n+1) ≤ 1.0805*(aT n/2^70)+ep 102 (t2 n)).trans (sA n (by omega)),
      (by rw [bE]; linarith [ih.2] : bE (n+1) ≤ 1.0805*(bT n/2^70)+5/2^71).trans (sB n (by omega))⟩
theorem err_tab {n : ℕ} (hn : n < 21) : (1/2^16)*((aE n+1/2^90)*12.3+(bE n+1/2^90)*8.1+35/2^77+6.2*ep 104 (t2 n))+ep 120 (tm n) ≤ momErr' n := by
  obtain ⟨h1,h2⟩ := tab_ok hn
  have h3 : (1/2^16)*((aT n/2^70+1/2^90)*12.3+(bT n/2^70+1/2^90)*8.1+35/2^77+6.2*ep 104 (t2 n))+ep 120 (tm n) ≤ momErr' n := by
    interval_cases n <;> norm_num [aT,bT,t2,tm,ep,momErr']
  refine le_trans ?_ h3
  gcongr
theorem mom_num {n : ℕ} (hn : n < 21) {l lam S f' c W M : ℝ} (hl : 1.74 ≤ l ∧ l ≤ 6.1) (h1 : |l-lam| ≤ 1/2^77) (hW : 0 ≤ W ∧ W ≤ 2.001) (hM : 0 ≤ M) (hS : |S| ≤ 5*M)
    (h2 : |S-f'| ≤ (aE n+1/2^90)*W+(bE n+1/2^90)*M) (h3 : |c-f'*lam/2^16| ≤ ep 120 (tm n)+|lam|/2^16*ep 104 (t2 n)) :
    |l*S/2^16-c| ≤ (1/2^16)*((aE n+1/2^90)*12.3+(bE n+1/2^90)*(l*M)+(4*(l*M)+2)/2^77+6.2*ep 104 (t2 n))+ep 120 (tm n) := by
  have ha := small_E hn; have ha0 := aE_nn n; have hb0 := bE_nn n; have he := ep_nn 104 (t2 n)
  have g1 : |lam| ≤ 6.2 := by
    have := abs_sub_abs_le_abs_sub lam l; rw [abs_sub_comm] at this
    rw [abs_of_nonneg (show 0 ≤ l by linarith [hl.1])] at this; linarith [hl.2,show (1:ℝ)/2^77 ≤ 0.1 by norm_num]
  have g2 : |f'| ≤ 6*M+2 := by
    have := abs_sub_abs_le_abs_sub f' S; rw [abs_sub_comm] at this
    have k1 := mul_le_mul (show aE n+1/2^90 ≤ 0.6 by norm_num at ha ⊢; linarith [ha.1]) hW.2 hW.1 (by norm_num)
    have k2 := mul_le_mul_of_nonneg_right (show bE n+1/2^90 ≤ 0.6 by norm_num at ha ⊢; linarith [ha.2]) hM
    linarith
  have g3 : 1.74*M ≤ l*M := mul_le_mul_of_nonneg_right hl.1 hM
  rw [show l*S/2^16-c = (l*(S-f')+f'*(l-lam))/2^16-(c-f'*lam/2^16) by ring]
  have j1 : |l*(S-f')| ≤ (aE n+1/2^90)*12.3+(bE n+1/2^90)*(l*M) := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ l by linarith [hl.1])]
    refine (mul_le_mul_of_nonneg_left h2 (by linarith [hl.1])).trans ?_
    have : l*W ≤ 12.3 := (mul_le_mul hl.2 hW.2 hW.1 (by norm_num)).trans (by norm_num)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ aE n+1/2^90 by positivity)
    linarith
  have j2 : |f'*(l-lam)| ≤ (4*(l*M)+2)/2^77 := by
    rw [abs_mul]; refine (mul_le_mul g2 h1 (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have j3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right g1 (show (0:ℝ) ≤ 2^16 by positivity)) he
  refine (abs_sub _ _).trans ((add_le_add (b := ((aE n+1/2^90)*12.3+(bE n+1/2^90)*(l*M)+(4*(l*M)+2)/2^77)/2^16) ?_ (h3.trans (add_le_add_right j3 _))).trans (le_of_eq (by ring)))
  rw [abs_div,abs_of_pos (show (0:ℝ) < 2^16 by positivity)]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add j1 j2)) (by positivity)
/-- the mass from its literal -/
theorem mass_num {y c : ℝ} (hc : c ≤ 8/2^16) (h : |y/2^16-c| ≤ (1/2^16)*((aE 0+1/2^90)*12.3+(bE 0+1/2^90)*y+(4*y+2)/2^77+6.2*ep 104 (t2 0))+ep 120 (tm 0)) : y ≤ 8.001 := by
  have := (abs_le.mp h).2
  norm_num [aE,bE,t2,tm,ep] at this ⊢; norm_num at hc; linarith
theorem mom_fin {n : ℕ} (hn : n < 21) {y a : ℝ} (hy : y ≤ 8.001) (h : a ≤ (1/2^16)*((aE n+1/2^90)*12.3+(bE n+1/2^90)*y+(4*y+2)/2^77+6.2*ep 104 (t2 n))+ep 120 (tm n)) :
    a ≤ momErr' n := by
  refine h.trans (le_trans ?_ (err_tab hn))
  have hb0 := bE_nn n
  have := mul_le_mul_of_nonneg_left (show y ≤ 8.1 by linarith) (show 0 ≤ bE n+1/2^90 by positivity)
  have : (4*y+2)/2^77 ≤ 35/2^77 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  gcongr
end PanPlan.A
end
