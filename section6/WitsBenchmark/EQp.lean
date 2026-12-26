/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EQn
public import WitsBenchmark.EQd0_M

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 50000
/-! Endpoint matrix, part 33: the gradient entries. -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
open V13.FixedPath V11 V13.Flow Phase Phase.Ellipse Phase.Hessian Phase.Hessian.Tight Inward.Reach.NodeBudget
variable {θ t : ℝ} {v w : Fin 14 → ℝ}
theorem c2_all (i j : ℕ) (hi : i < 13) (hj : j < 48) : chk2 i j = 0 := by
  interval_cases i
  · exact runN_zero c2_0 j hj
  · exact runN_zero c2_1 j hj
  · exact runN_zero c2_2 j hj
  · exact runN_zero c2_3 j hj
  · exact runN_zero c2_4 j hj
  · exact runN_zero c2_5 j hj
  · exact runN_zero c2_6 j hj
  · exact runN_zero c2_7 j hj
  · exact runN_zero c2_8 j hj
  · exact runN_zero c2_9 j hj
  · exact runN_zero c2_10 j hj
  · exact runN_zero c2_11 j hj
  · exact runN_zero c2_12 j hj
theorem uf_box : (NN0:ℝ)/2^184 ≤ unitFactor ∧ unitFactor ≤ ((NN0:ℝ)+1)/2^184 := by
  have h := normal_bracket
  rw [show (normalN:ℝ) = NN0 by norm_num [normalN,NN0],show (normalScale:ℝ) = 2^184 by norm_num [normalScale]] at h; exact h
theorem slots (i : Fin 13) (e p : Fin 2) (k : Fin 3) : Nat.add (Nat.mul 2 i) (Nat.div (mi e p k) 6) = 2*i+e ∧ fix' (mi e p k) = 3*p+k := by
  obtain ⟨h₁,h₂,h₃⟩ := mi_eq e p k
  constructor
  · change 2*(i:ℕ)+mi e p k/6 = _; rw [h₁]
  · change 3*(mi e p k/3%2)+mi e p k%3 = _; rw [h₂,h₃]
theorem TT_at (i : Fin 13) (e p : Fin 2) (k : Fin 3) (r : ℕ) : (TTi i (mi e p k) r).v = (TTt (54*(2*i+e)+(9*(sl6 p k:ℕ)+r)):ℝ)-H95 := by
  obtain ⟨h₁,h₂⟩ := slots i e p k
  unfold TTi P2.v; rw [h₁,h₂]; rfl
theorem TE_at (i : Fin 13) (e p : Fin 2) (k : Fin 3) (r : ℕ) : (TEi i (mi e p k) r).v = (TEt (12*(2*i+e)+(2*(sl6 p k:ℕ)+r)):ℝ)-H95 := by
  obtain ⟨h₁,h₂⟩ := slots i e p k
  unfold TEi P2.v; rw [h₁,h₂]; rfl
theorem RT_at (i : Fin 13) (e p : Fin 2) (k : Fin 3) (r : ℕ) : RTi i (mi e p k) r = RTt (18*(2*i+e)+(3*(sl6 p k:ℕ)+r)) := by
  obtain ⟨h₁,h₂⟩ := slots i e p k
  unfold RTi; rw [h₁,h₂]; rfl
/-- the polynomial of a functional -/
def polA (i : Fin 13) (d : ℝ) (m : ℕ) : ℝ := cc d*∑ r ∈ range 9, (TTi i m r).v/2^64*d^r
theorem polA_le (i : Fin 13) {d : ℝ} (hd : |d| ≤ 0.1375) (m : ℕ) : |polA i d m| ≤ (LcN i m:ℝ)/2^64 := by
  have hc := cc_le hd
  unfold polA; rw [abs_mul,abs_of_nonneg hc.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans ((abs_sum_le_sum_abs _ _).trans ?_)
  have h₁ : ∀ r ∈ range 9, |(TTi i m r).v/2^64*d^r| ≤ (absN (TTi i m r):ℝ)*(11^r*80^(8-r))/80^8/2^64 := by
    intro r hr
    rw [abs_mul,abs_div,abs_pow d,absN_r,abs_of_pos (by positivity : (0:ℝ) < 2^64)]
    have h₂ : |d|^r ≤ (11/80)^r := pow_le_pow_left₀ (abs_nonneg _) (by norm_num at hd ⊢; linarith) r
    have h₃ : ((11:ℝ)/80)^r = 11^r*80^(8-r)/80^8 := by
      have := mem_range.mp hr
      rw [div_pow,div_eq_div_iff (by positivity) (by positivity),mul_assoc,← pow_add]; congr 2; omega
    refine (mul_le_mul_of_nonneg_left (h₂.trans_eq h₃) (by positivity)).trans (le_of_eq (by ring))
  refine (sum_le_sum h₁).trans ?_
  rw [← sum_div,← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hu := div_up (runN (fun r => Nat.mul (absN (TTi i m r)) (Nat.mul (Nat.pow 11 r) (Nat.pow 80 (Nat.sub 8 r)))) 9) 1677721600000000 (by norm_num)
  rw [runN_sum,Nat.cast_sum,div_le_iff₀ (by norm_num)] at hu
  unfold LcN; rw [div_le_iff₀ (by positivity),runN_sum]
  refine le_trans (le_of_eq ?_) (hu.trans (le_of_eq ?_))
  · exact sum_congr rfl fun r _ => by push_cast [Nat.mul_eq,Nat.pow_eq,Nat.sub_eq]; rfl
  · rw [show ((1677721600000000:ℕ):ℝ) = 80^8 by norm_num]
theorem near_N (h : Mot (mR θ w) (uR θ w) (UL θ w) (UR θ w)) (i : Fin 13) {d : ℝ} (ht : |t-Cr i-d| ≤ σr i) (hd : |d|+σr i ≤ 0.1375) (e p : Fin 2) (k : Fin 3) :
    |NN (mR θ w) (uR θ w) (UL θ w) (UR θ w) i t e p k-polA i d (mi e p k)| ≤ ((Nat.add (RTi i (mi e p k) 0) 2:ℕ):ℝ)/2^64 := by
  have g := (side_all h i e).node (sl6 p k) t d ht hd
  unfold polA; simp only [TT_at]; rw [RT_at,Nat.add_eq]; push_cast
  exact g
theorem sumP_flat (i : Fin 13) (l : Fin 11) (g : ℕ → P2) : (sumP (fun m => fp (Xh i l m) fun x => fp (g m) fun y => pmu x y) 12 ⟨0,0⟩).v =
    ∑ e : Fin 2, ∑ p : Fin 2, ∑ k : Fin 3, (Xh i l (mi e p k)).v*(g (mi e p k)).v := by
  have h0 : (⟨0,0⟩:P2).v = 0 := by simp [P2.v]
  rw [sumP_v,flatN,h0,zero_add]; simp only [fp_eq,pmu_v]
def Gv (i : Fin 13) (l : Fin 11) (r : ℕ) : ℝ := ∑ e : Fin 2, ∑ p : Fin 2, ∑ k : Fin 3, (Xh i l (mi e p k)).v*(TTi i (mi e p k) r).v
theorem W0_eq (i : Fin 13) (l : Fin 11) (d : ℝ) : ∑ e : Fin 2, ∑ p : Fin 2, ∑ k : Fin 3, (Xh i l (mi e p k)).v/Dr l*polA i d (mi e p k) =
    cc d*∑ r ∈ range 9, Gv i l r/(Dr l*2^64)*d^r := by
  unfold polA Gv
  simp only [Fin.sum_univ_two,Fin.sum_univ_three,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun r _ => by field_simp; (try ring)
theorem c1_parts (i : Fin 13) (l : Fin 11) :
    (∀ r < 9, |(Dl1 l:ℝ)*(gP i l r).v-(NN0*2^112*(2^80*2^40))*Gv i l r| ≤ (Dl1 l:ℝ)) ∧
    |25*2^105*(LNt l:ℝ)*(qP i l).v-2^112*(2^80*2^40)*(QP i l).v| ≤ 25*2^105*(LNt l:ℝ) ∧
    ((NN0:ℝ)+1)*2^112*2^80*rrN i l (fun m => Nat.add (RTi i m 0) 2) (LcN i)+2^112*2^80*wwN i l (LcN i)*2^36*10000 ≤ ((GR (11*i+l):ℝ)-2)*(Dl1 l*2^36*10000) := by
  have h := c1_all i l i.2 l.2
  unfold chk1 at h; rw [bnd_eq] at h
  simp only [Nat.add_eq,Nat.add_eq_zero] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  have a₁ : (PU:ℝ) = 2^112 := by norm_num [PU]
  have a₂ : (T80:ℝ) = 2^80 := by norm_num [T80]
  have a₃ : (T40:ℝ) = 2^40 := by norm_num [T40]
  have a₄ : (T36:ℝ) = 2^36 := by norm_num [T36]
  refine ⟨fun r hr => ?_,?_,?_⟩
  · have := runN_zero h₁ r hr
    rw [sumK_eq] at this
    have := nearN_ok this
    rw [psc_v,psc_v,sumP_flat] at this
    push_cast [Nat.mul_eq,a₁,a₂,a₃] at this; exact this
  · have := nearN_ok h₂
    rw [psc_v,psc_v] at this
    push_cast [Nat.mul_eq,a₁,a₂,a₃,T105_r] at this
    rw [show (2:ℝ)^112*(2^80*2^40) = 2^112*(2^80*2^40) from rfl]; exact this
  · have := Nat.sub_eq_zero_iff_le.mp h₃
    have : ((_:ℕ):ℝ) ≤ ((_:ℕ):ℝ) := Nat.cast_le.mpr this
    push_cast [Nat.mul_eq,a₁,a₂,a₄] at this
    linarith
theorem Dl1_eq (l : Fin 11) : (Dl1 l:ℝ) = 2^184*125*LNt l*Dr l*2^64 := by
  unfold Dl1 Dr; push_cast [Nat.mul_eq]; rw [show (D4:ℝ) = 2^184 by norm_num [D4],show (T64:ℝ) = 2^64 by norm_num [T64]]
theorem Z_ok (i : Fin 13) (j : Fin 48) (l : Fin 11) : |(ZP i j l).v-((qP i l).v/2^40-cc (dr i j)*∑ r ∈ range 9, (gP i l r).v/2^40*dr i j^r)| ≤ 1 := by
  have h := c2_all i j i.2 j.2
  unfold chk2 at h; rw [fp_eq,fp_eq] at h
  have h := runN_zero h l l.2
  rw [horK_eq,fp_eq] at h
  have h := nearN_ok h
  have hS := S_pos
  have h0 : (⟨0,0⟩:P2).v = 0 := by simp [P2.v]
  rw [psc_v,pad2_v,psc_v,png_v,pmu_v,c8_v,hor_v,h0,zero_mul,zero_add] at h
  have e₁ : ∑ r ∈ range 9, (gP i l r).v*(S:ℝ)^(8-r)*(dP2 i j).v^r = (S:ℝ)^8*∑ r ∈ range 9, (gP i l r).v*dr i j^r := by
    rw [mul_sum]; refine sum_congr rfl fun r hr => ?_
    have := mem_range.mp hr
    unfold dr; rw [show (S:ℝ)^8 = S^(8-r)*S^r by rw [← pow_add]; congr 1; omega,div_pow]; field_simp; (try ring)
  have e₂ : (dP2 i j).v/S = dr i j := rfl
  rw [e₁,e₂] at h
  have a₃ : (T40:ℝ) = 2^40 := by norm_num [T40]
  have e₃ : ((Nat.mul T40 S12:ℕ):ℝ) = 2^40*(8*(S:ℝ)^12) := by unfold S12; push_cast [Nat.mul_eq,Nat.pow_eq,a₃]; ring
  have e₄ : (S12:ℝ) = 8*(S:ℝ)^12 := by unfold S12; push_cast [Nat.mul_eq,Nat.pow_eq]; ring
  rw [e₃,e₄] at h
  have hp : (0:ℝ) < 2^40*(8*(S:ℝ)^12) := by positivity
  have e₅ : ∑ r ∈ range 9, (gP i l r).v/2^40*dr i j^r = (∑ r ∈ range 9, (gP i l r).v*dr i j^r)/2^40 := by
    rw [sum_div]; exact sum_congr rfl fun r _ => by ring
  rw [e₅]
  generalize ∑ r ∈ range 9, (gP i l r).v*dr i j^r = G at h ⊢
  rw [show (ZP i j l).v-((qP i l).v/2^40-cc (dr i j)*(G/2^40)) = (2^40*(8*(S:ℝ)^12)*(ZP i j l).v-(8*(S:ℝ)^12*(qP i l).v+-(8*(S:ℝ)^4*cc (dr i j)*(S^8*G))))/(2^40*(8*(S:ℝ)^12)) by field_simp; (try ring),
    abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  exact h
theorem node_ok (fit : Inputs θ w w) (ev : Inputs θ v w) (i : Fin 13) (j : Fin 48) (l : Fin 11) : |rawNodes θ v w i j l*2^112-(ZP i j l).v| ≤ (GR (11*i+l):ℝ) := by
  have hm := mot_ok fit
  have ht := test_ok ev i j
  have hd := d_ok i j
  have hd1 : |dr i j| ≤ 0.1375 := by have := σ_pos i; linarith
  have ht1 : |raised θ w i (moveX θ v i j)-Cr i| ≤ 0.1375 := by
    rw [show raised θ w i (moveX θ v i j)-Cr i = (raised θ w i (moveX θ v i j)-Cr i-dr i j)+dr i j by ring]
    exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨g₁,g₂,g₃⟩ := c1_parts i l
  have C := comb_ok fit i l (fun c k => split_N hm i c k ht1) (ρ:=fun m => Nat.add (RTi i m 0) 2) (L:=LcN i) (A:=fun e p k => polA i (dr i j) (mi e p k))
    (fun e p k => ⟨near_N hm i ht hd e p k,polA_le i hd1 _⟩)
  rw [W0_eq] at C
  have hD := Dr_pos l
  have hn := LN_pos l
  have hDl : (0:ℝ) < Dl1 l := by rw [Dl1_eq]; positivity
  have hc := cc_le hd1
  have hrel : lam l*rawNodes θ v w i j l = qLift i l/25-unitFactor/125*WN θ w (raised θ w i (moveX θ v i j)) i l := by
    have := node_rel (θ:=θ) (w:=w) (t:=raised θ w i (moveX θ v i j)) (fun c => (m_ok c 0).2.1.ne') i l
    unfold rawNodes; rw [this]; norm_num; ring
  refine fin_node (T40:=2^40) (T80:=2^80) (T64:=2^64) (T36:=2^36) (T4:=10000) (E:=Dr l) (N:=NN0) (D:=2^184) (P:=2^112) (n:=LNt l) (Dl:=Dl1 l) (R1:=_) (w1:=_)
    (rr:=_) (w:=_) (a:=(qP i l).v/2^40) (g:=cc (dr i j)*∑ r ∈ range 9, (gP i l r).v/2^40*dr i j^r) (lam_real l) hn (by positivity) (by positivity) (by positivity) hD
    (by positivity) (by positivity) (by norm_num) (Nat.cast_nonneg _) hrel C.1 C.2 uf_box (Dl1_eq l) rfl rfl ?_ ?_ ?_ (by norm_num) (Z_ok i j l)
  · exact g₃
  · rw [q_real,lam_real]
    have hp : (0:ℝ) < 25*2^105*(LNt l:ℝ)*2^40 := by positivity
    have e : (QP i l).v = (QT (Nat.add (Nat.mul 11 i) l):ℝ)-O120 := rfl
    rw [← e]
    rw [show (QP i l).v/2^105*2^112/(25*((LNt l:ℝ)/2^80))-(qP i l).v/2^40 = -(25*2^105*(LNt l:ℝ)*(qP i l).v-2^112*(2^80*2^40)*(QP i l).v)/(25*2^105*(LNt l:ℝ)*2^40) by field_simp; (try ring),
      abs_div,abs_neg,abs_of_pos hp,div_le_div_iff₀ hp (by positivity)]
    nlinarith [g₂]
  · rw [show (NN0:ℝ)/2^184*2^112/(125*lam l)*(cc (dr i j)*∑ r ∈ range 9, Gv i l r/(Dr l*2^64)*dr i j^r)-cc (dr i j)*∑ r ∈ range 9, (gP i l r).v/2^40*dr i j^r =
      cc (dr i j)*∑ r ∈ range 9, ((NN0:ℝ)/2^184*2^112/(125*lam l)*(Gv i l r/(Dr l*2^64))-(gP i l r).v/2^40)*dr i j^r by
        rw [mul_left_comm,← mul_sub,mul_sum,← sum_sub_distrib]; congr 1; exact sum_congr rfl fun r _ => by ring]
    rw [abs_mul,abs_of_nonneg hc.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans ((abs_sum_le_sum_abs _ _).trans ?_)
    have h₁ : ∀ r ∈ range 9, |((NN0:ℝ)/2^184*2^112/(125*lam l)*(Gv i l r/(Dr l*2^64))-(gP i l r).v/2^40)*dr i j^r| ≤ 1/2^40*0.1375^r := by
      intro r hr
      rw [abs_mul,abs_pow]
      refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg _) hd1 r) (by positivity) (by positivity)
      have g := g₁ r (mem_range.mp hr)
      have hp : (0:ℝ) < Dl1 l*2^40 := by positivity
      rw [show (NN0:ℝ)/2^184*2^112/(125*lam l)*(Gv i l r/(Dr l*2^64))-(gP i l r).v/2^40 = -((Dl1 l:ℝ)*(gP i l r).v-(NN0*2^112*(2^80*2^40))*Gv i l r)/(Dl1 l*2^40) by
        rw [Dl1_eq,lam_real]; field_simp; (try ring),abs_div,abs_neg,abs_of_pos hp,div_le_div_iff₀ hp (by positivity)]
      nlinarith [g]
    refine (sum_le_sum h₁).trans ?_
    rw [← mul_sum,div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right (by norm_num [sum_range_succ]) (by positivity)
end Wits.Gaussian.V14.Red.EP
