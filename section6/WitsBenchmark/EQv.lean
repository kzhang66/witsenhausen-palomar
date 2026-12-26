/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EQp
public import WitsBenchmark.EQs
public import WitsBenchmark.V14PhaseHessianLedgerEncoding_T

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 50000
/-! Endpoint matrix, part 35: the seam entries. -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
open V13.FixedPath V11 V13.Flow Phase Phase.Ellipse Phase.Hessian Phase.Hessian.Tight Inward.Reach.NodeBudget
theorem side_alg {u x ur xr' q uf W W0 σ τ R1 w1 N D : ℝ} (h₁ : |u-ur| ≤ σ) (h₂ : |x-xr'| ≤ τ) (hW : |W-W0| ≤ R1) (hw : |W0| ≤ w1)
    (hN : 0 ≤ N) (hD : 0 < D) (hu : N/D ≤ uf ∧ uf ≤ (N+1)/D) :
    |(0.04*(u-x)*q-uf/125*W)-(0.04*(ur-xr')*q-N/D/125*W0)| ≤ 0.04*(σ+τ)*|q|+(N+1)/D/125*R1+1/D/125*w1 := by
  have hu0 : 0 ≤ uf := (div_nonneg hN hD.le).trans hu.1
  rw [show (0.04*(u-x)*q-uf/125*W)-(0.04*(ur-xr')*q-N/D/125*W0) = 0.04*((u-ur)-(x-xr'))*q+(-(uf/125*(W-W0)))+(-((uf-N/D)/125*W0)) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.04)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h₁ h₂)) (by norm_num)) (abs_nonneg _)
  · rw [abs_neg,abs_mul,abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith [hu.2]) hW (abs_nonneg _) (by positivity)
  · have h : 0 ≤ uf-N/D := by linarith [hu.1]
    rw [abs_neg,abs_mul,abs_of_nonneg (by positivity)]
    refine mul_le_mul ?_ hw (abs_nonneg _) (by positivity)
    have := hu.2; rw [add_div] at this; linarith
variable {θ t : ℝ} {v w : Fin 14 → ℝ}
def eS (i s : ℕ) : ℝ := (edQ i s).v/S
theorem edge_near (h : Mot (mR θ w) (uR θ w) (UL θ w) (UR θ w)) (i : Fin 13) (s : Fin 2) {u : ℝ} (hu : |u-Cr i-eS i s| ≤ σr i) (e p : Fin 2) (k : Fin 3) :
    |NE (mR θ w) (uR θ w) (UL θ w) (UR θ w) i u e p k-(TEi i (mi e p k) (edo s)).v/2^64| ≤ (RE i s (mi e p k):ℝ)/2^64 ∧
    |(TEi i (mi e p k) (edo s)).v/2^64| ≤ (LE i s (mi e p k):ℝ)/2^64 := by
  refine ⟨?_,?_⟩
  · unfold RE; rw [TE_at,RT_at,Nat.add_eq]; push_cast
    fin_cases s
    · exact (side_all h i e).right (sl6 p k) u hu
    · exact (side_all h i e).left (sl6 p k) u hu
  · unfold LE; rw [absN_r,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^64)]
theorem slope_near (h : Mot (mR θ w) (uR θ w) (UL θ w) (UR θ w)) (i : Fin 13) (s : Fin 2) {u : ℝ} (hu : |u-Cr i-eS i s| ≤ σr i) (hu' : |u-Cr i| ≤ 0.1375) :
    |SS (mR θ w) (uR θ w) u-(SLv i s).v/2^64| ≤ (SRv i s:ℝ)/2^64+(SFt i:ℝ)/2^100 := by
  have g := split_S h i hu'
  have aux (e : Fin 2) : |∑ b ∈ Bk (2*i+e), bS (mR θ w) (uR θ w) b u-((SLt (2*(2*i+e)+edo s):ℝ)-H95)/2^64| ≤ ((SRt (2*(2*i+e)+edo s):ℝ)+1)/2^64 := by
    fin_cases s
    · exact (side_all h i e).sright u hu
    · exact (side_all h i e).sleft u hu
  have a₀ := aux 0; have a₁ := aux 1
  rw [Fin.sum_univ_two] at g
  have e₁ : (SLv i s).v = ((SLt (2*(2*i+((0:Fin 2):ℕ))+edo s):ℝ)-H95)+((SLt (2*(2*i+((1:Fin 2):ℕ))+edo s):ℝ)-H95) := by
    unfold SLv P2.v; push_cast [Nat.add_eq,Nat.mul_eq]; simp only [Fin.val_zero,Fin.val_one,add_zero]; ring
  have e₂ : (SRv i s:ℝ) = ((SRt (2*(2*i+((0:Fin 2):ℕ))+edo s):ℝ)+1)+((SRt (2*(2*i+((1:Fin 2):ℕ))+edo s):ℝ)+1) := by
    unfold SRv; push_cast [Nat.add_eq,Nat.mul_eq]; simp only [Fin.val_zero,Fin.val_one,add_zero]; ring
  rw [e₁,e₂,add_div,add_div]
  rw [abs_le] at g a₀ a₁ ⊢
  constructor <;> linarith [g.1,g.2,a₀.1,a₀.2,a₁.1,a₁.2]
def VP (i s l : ℕ) : P2 := sumP (fun m => fp (Xh i l m) fun x => fp (TEi i m (edo s)) fun y => pmu x y) 12 ⟨0,0⟩
def KK (l : Fin 11) : ℝ := 3125*S*2^184*Dr l*2^64
theorem KK_pos (l : Fin 11) : 0 < KK l := by have := Dr_pos l; have := S_pos; unfold KK; positivity
theorem rad0_r : (rad0:ℝ) = 2^36*10000*200 := by
  have h : rad0 = 68719476736*10000*200 := rfl
  rw [h]; norm_num
theorem Ass_v (i : Fin 13) (s k : ℕ) : (Ass i s k).v = 125*S*((Cr i+eS i s)-(Xp k).v/S) := by
  have hS := S_pos.ne'
  have h₁ : (⟨Nat.mul S (Pn i),Nat.mul S 7125⟩:P2).v = S*((Pn i:ℝ)-7125) := by unfold P2.v; push_cast [Nat.mul_eq]; ring
  unfold Ass Aus Cr eS yN; rw [pad2_v,pad2_v,png_v,psc_v,psc_v,h₁]; push_cast; field_simp; (try ring)
theorem Aus_v (i : Fin 13) (s : ℕ) : (Aus i s).v = 125*S*(Cr i+eS i s) := by
  have hS := S_pos.ne'
  have h₁ : (⟨Nat.mul S (Pn i),Nat.mul S 7125⟩:P2).v = S*((Pn i:ℝ)-7125) := by unfold P2.v; push_cast [Nat.mul_eq]; ring
  unfold Aus Cr eS yN; rw [pad2_v,psc_v,h₁]; push_cast; field_simp; (try ring)
theorem D4_r : (D4:ℝ) = 2^184 := by norm_num [D4]
theorem T64_r : (T64:ℝ) = 2^64 := by norm_num [T64]
theorem T36_r : (T36:ℝ) = 2^36 := by norm_num [T36]
theorem T100_r : (T100:ℝ) = 2^100 := by norm_num [T100]
theorem Dr_MM (l : Fin 11) : Dr l = 2^105*(MM l:ℝ) := by unfold Dr DD; push_cast [Nat.mul_eq,T105_r]; ring
theorem MM_pos (l : Fin 11) : (0:ℝ) < MM l := by
  have hD := Dr_pos l
  rw [Dr_MM] at hD; exact (mul_pos_iff_of_pos_left (by positivity)).mp hD
theorem side_ok' (fit : Inputs θ w w) (i : Fin 13) (s : Fin 2) (l : Fin 11) (k : ℕ) {u x : ℝ} (hu : |u-Cr i-eS i s| ≤ σr i) (hu' : |u-Cr i| ≤ 0.1375)
    (hx : |x-(Xp k).v/S| ≤ (xst i:ℝ)/S) :
    |lam l*rawB θ w i l x u-(Bs i s k l (VP i s l)).v/KK l| ≤ (radS i s l:ℝ)/(KK l*rad0) := by
  have hm := mot_ok fit
  have C := comb_ok fit i l (fun c k => split_E hm i c k hu') (ρ:=RE i s) (L:=LE i s) (A:=fun e p k => (TEi i (mi e p k) (edo s)).v/2^64) (edge_near hm i s hu)
  have hD := Dr_pos l
  have hS := S_pos
  have e₀ : ∑ e : Fin 2, ∑ p : Fin 2, ∑ k : Fin 3, (Xh i l (mi e p k)).v/Dr l*((TEi i (mi e p k) (edo s)).v/2^64) = (VP i s l).v/(Dr l*2^64) := by
    unfold VP; rw [sumP_flat]; simp only [sum_div]
    exact sum_congr rfl fun e _ => sum_congr rfl fun p _ => sum_congr rfl fun k _ => div_mul_div_comm _ _ _ _
  rw [e₀] at C
  have hr := edge_rel (θ:=θ) (w:=w) (x:=x) (t:=u) (fun c => (m_ok c 0).2.1.ne') i l
  have h₁ : |u-(Cr i+eS i s)| ≤ (sgt i:ℝ)/S := by rw [← sub_sub]; exact hu
  have g := side_alg (q:=qLift i l) h₁ hx C.1 C.2 (Nat.cast_nonneg NN0) (by positivity : (0:ℝ) < 2^184) uf_box
  rw [← sub_sub] at h₁
  have e₁ : (Bs i s k l (VP i s l)).v/KK l = 0.04*((Cr i+eS i s)-(Xp k).v/S)*qLift i l-(NN0:ℝ)/2^184/125*((VP i s l).v/(Dr l*2^64)) := by
    have hq : (QP i l).v = qLift i l*2^105 := by rw [q_real]; unfold QP P2.v; field_simp
    have hM := MM_pos l
    unfold Bs KK; rw [pad2_v,psc_v,pmu_v,png_v,psc_v,Ass_v,hq,Dr_MM]; push_cast [Nat.mul_eq,D4_r,T64_r]
    generalize (Cr i+eS i s)-(Xp k).v/S = z
    generalize (VP i s l).v = V
    generalize qLift i l = q
    generalize (MM l:ℝ) = M at hM ⊢
    generalize (NN0:ℝ) = N
    generalize (S:ℝ) = S' at hS ⊢
    field_simp; (try ring)
  have e₂ : (radS i s l:ℝ)/(KK l*rad0) = 0.04*((sgt i:ℝ)/S+(xst i:ℝ)/S)*|qLift i l|+((NN0:ℝ)+1)/2^184/125*((rrN i l (RE i s) (LE i s):ℝ)/(Dr l*(2^64*2^36)*10000))+1/2^184/125*((wwN i l (LE i s):ℝ)/(Dr l*2^64)) := by
    have hq : |(QP i l).v| = |qLift i l| *2^105 := by
      have : (QP i l).v = qLift i l*2^105 := by rw [q_real]; unfold QP P2.v; field_simp
      rw [this,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^105)]
    have hM := MM_pos l
    unfold radS drv KK; push_cast [Nat.mul_eq,Nat.add_eq,absN_r]; rw [rad0_r,D4_r,T64_r,Dr_MM,hq]
    generalize |qLift i l| = q
    generalize (rrN i l (RE i s) (LE i s):ℝ) = r
    generalize (wwN i l (LE i s):ℝ) = w'
    generalize (MM l:ℝ) = M at hM ⊢
    generalize (NN0:ℝ) = N
    generalize (S:ℝ) = S' at hS ⊢
    field_simp; (try ring)
  rw [e₁,e₂,hr]
  exact g
theorem slope_ok' (fit : Inputs θ w w) (i : Fin 13) (s : Fin 2) (k : ℕ) {u x : ℝ} (hu : |u-Cr i-eS i s| ≤ σr i) (hu' : |u-Cr i| ≤ 0.1375)
    (hx : |x-(Xp k).v/S| ≤ (xst i:ℝ)/S) : |rawSlope θ w x u| ≤ (saN i s k:ℝ)/(3125*S*2^184*2^100) := by
  have hS := S_pos
  have h₁ : |u-(Cr i+eS i s)| ≤ (sgt i:ℝ)/S := by rw [← sub_sub]; exact hu
  have h₂ := slope_near (mot_ok fit) i s hu hu'
  have h₃ : |(-SS (mR θ w) (uR θ w) u)-(-((SLv i s).v/2^64))| ≤ (SRv i s:ℝ)/2^64+(SFt i:ℝ)/2^100 := by rw [neg_sub_neg,abs_sub_comm]; exact h₂
  have g := side_alg (q:=1) (w1:=|(SLv i s).v|/2^64) h₁ hx h₃ (by rw [abs_neg,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^64)]) (Nat.cast_nonneg NN0) (by positivity : (0:ℝ) < 2^184) uf_box
  rw [show 0.04*(u-x)*1-unitFactor/125*(-SS (mR θ w) (uR θ w) u) = rawSlope θ w x u by rw [slope_rel]; ring] at g
  have h₄ : |rawSlope θ w x u| ≤ |0.04*((Cr i+eS i s)-(Xp k).v/S)*1-(NN0:ℝ)/2^184/125*(-((SLv i s).v/2^64))|+
      (0.04*((sgt i:ℝ)/S+(xst i:ℝ)/S)*|1|+((NN0:ℝ)+1)/2^184/125*((SRv i s:ℝ)/2^64+(SFt i:ℝ)/2^100)+1/2^184/125*(|(SLv i s).v|/2^64)) := by
    have := abs_sub_abs_le_abs_sub (rawSlope θ w x u) (0.04*((Cr i+eS i s)-(Xp k).v/S)*1-(NN0:ℝ)/2^184/125*(-((SLv i s).v/2^64)))
    linarith
  refine h₄.trans (le_of_eq ?_)
  have hp : (0:ℝ) < 3125*S*2^184*2^100 := by positivity
  have e₁ : 0.04*((Cr i+eS i s)-(Xp k).v/S)*1-(NN0:ℝ)/2^184/125*(-((SLv i s).v/2^64)) =
      (2^184*2^100*(Ass i s k).v+NN0*(25*S)*2^36*(SLv i s).v)/(3125*S*2^184*2^100) := by
    rw [Ass_v]; generalize (Cr i+eS i s)-(Xp k).v/S = z
    generalize (S:ℝ) = S' at hS ⊢
    field_simp; (try ring)
  rw [e₁,abs_div,abs_of_pos hp,abs_one]
  unfold saN drv; push_cast [Nat.mul_eq,Nat.add_eq,absN_r]; rw [pad2_v,psc_v,psc_v]; push_cast [D4_r,T100_r,T36_r]
  generalize |2^184*2^100*(Ass i s k).v+(NN0:ℝ)*(25*S)*2^36*(SLv i s).v| = z
  generalize |(SLv i s).v| = z'
  generalize (S:ℝ) = S' at hS ⊢
  field_simp; (try ring)
/-- the last estimate of a seam entry -/
theorem fin_seam {l raw b₀ b₁ B₀ B₁ r₀ r₁ d q A R₂ K R0 n T80 P Z R : ℝ} (hl : l = n/T80) (hn : 0 < n) (h8 : 0 < T80) (hK : 0 < K) (h0 : 0 < R0) (hP : 0 < P)
    (h : l*raw = b₀-b₁+q*d) (hb₀ : |b₀-B₀/K| ≤ r₀/(K*R0)) (hb₁ : |b₁-B₁/K| ≤ r₁/(K*R0)) (hq : 0 ≤ q) (hd : q ≠ 0 → |d-A/K| ≤ R₂/(K*R0))
    (h₁ : |K*n*Z-P*T80*(B₀-B₁+q*A)| ≤ K*n) (h₂ : P*T80*(r₀+r₁+q*R₂)+K*n*R0 ≤ R*(K*n)*R0) : |raw*P-Z| ≤ R := by
  have hd' : |q*d-q*A/K| ≤ q*R₂/(K*R0) := by
    by_cases h' : q = 0
    · rw [h']; simp
    · rw [mul_div_assoc,mul_div_assoc,← mul_sub,abs_mul,abs_of_nonneg hq]; exact mul_le_mul_of_nonneg_left (hd h') hq
  have h₃ : |l*raw-(B₀-B₁+q*A)/K| ≤ (r₀+r₁+q*R₂)/(K*R0) := by
    rw [h,show b₀-b₁+q*d-(B₀-B₁+q*A)/K = (b₀-B₀/K)-(b₁-B₁/K)+(q*d-q*A/K) by ring,add_div,add_div]
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hb₀ hb₁)) hd')
  have hp : 0 < n/T80 := by positivity
  have h₄ : |raw*P-P*T80*(B₀-B₁+q*A)/(K*n)| ≤ P*T80*(r₀+r₁+q*R₂)/(K*n*R0) := by
    have : raw = l*raw*(T80/n) := by rw [hl]; field_simp
    rw [show raw*P-P*T80*(B₀-B₁+q*A)/(K*n) = P*(T80/n)*(l*raw-(B₀-B₁+q*A)/K) by
      conv_lhs => rw [this]
      field_simp; (try ring),abs_mul,abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans (le_of_eq ?_)
    rw [show P*(T80/n) = P*T80/n by ring,div_mul_div_comm]; congr 1; ring
  have h₅ : |P*T80*(B₀-B₁+q*A)/(K*n)-Z| ≤ 1 := by
    rw [show P*T80*(B₀-B₁+q*A)/(K*n)-Z = -(K*n*Z-P*T80*(B₀-B₁+q*A))/(K*n) by field_simp <;> ring,abs_div,abs_neg,abs_of_pos (by positivity : 0 < K*n),div_le_iff₀ (by positivity),one_mul]; exact h₁
  have h₆ : P*T80*(r₀+r₁+q*R₂)/(K*n*R0) ≤ R-1 := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [show raw*P-Z = (raw*P-P*T80*(B₀-B₁+q*A)/(K*n))+(P*T80*(B₀-B₁+q*A)/(K*n)-Z) by ring]
  exact (abs_add_le _ _).trans (by linarith)
theorem cs_all (k l : Fin 11) : chkSm k l = 0 := by
  have h : ∀ k : Fin 11, runN (fun l => chkSm k l) 11 = 0 := by
    intro k; fin_cases k
    exacts [cs_0,cs_1,cs_2,cs_3,cs_4,cs_5,cs_6,cs_7,cs_8,cs_9,cs_10]
  exact runN_zero (h k) l l.2
theorem X_chk : ∀ k : Fin 11, nearN (psc S (zP (rawZ (edgeX7 3 (adjacent k))))) (psc (2^430) (Xp k)) (2^430) = 0 := by decide +kernel
theorem xst_chk : ∀ c : Fin 13, (if c.val < 2 ∨ 10 < c.val then 1890057 else 8207)*S+1000000000 ≤ 1000000000*xst c := by decide +kernel
theorem X_ok (k : Fin 11) : |rounded64 (edgeX7 3 (adjacent k))-(Xp k).v/S| ≤ 1/S := by
  have h := nearN_ok (X_chk k)
  rw [psc_v,psc_v,zP_v] at h
  have hS := S_pos
  have hp : (0:ℝ) < S*2^430 := by positivity
  rw [rounded_eq,show (rawZ (edgeX7 3 (adjacent k)):ℝ)/2^430-(Xp k).v/S = ((S:ℕ):ℝ)*rawZ (edgeX7 3 (adjacent k))/(S*2^430)-((2^430:ℕ):ℝ)*(Xp k).v/(S*2^430) by push_cast; field_simp; (try ring),
    ← sub_div,abs_div,abs_of_pos hp,div_le_div_iff₀ hp hS]
  refine (mul_le_mul_of_nonneg_right h hS.le).trans (le_of_eq ?_)
  push_cast; ring
theorem capX (c : Fin 13) : sourceCap c+1/S ≤ (xst c:ℝ)/S := by
  have h := xst_chk c
  have hS := S_pos
  have h : ((if c.val < 2 ∨ 10 < c.val then 1890057 else 8207:ℕ):ℝ)*S+1000000000 ≤ 1000000000*xst c := by exact_mod_cast h
  have hc : sourceCap c ≤ ((if c.val < 2 ∨ 10 < c.val then 1890057 else 8207:ℕ):ℝ)/1000000000 := by
    unfold sourceCap reachCap
    by_cases h₁ : c.val < 2 ∨ 10 < c.val
    · rw [if_pos h₁,if_pos h₁]; norm_num
    · rw [if_neg h₁,if_neg h₁]; norm_num
  rw [le_div_iff₀ hS,add_mul,div_mul_cancel₀ _ hS.ne']
  have := mul_le_mul_of_nonneg_right hc hS.le
  linarith
theorem x_in (fit : Inputs θ w w) (k : Fin 11) (s : Bool) : |seamPoint θ w (adjacent k)-(Xp k).v/S| ≤ (xst (LedgerGrid.sideCell k s):ℝ)/S := by
  let z : ℝ := if s then -1 else 1
  have hz : z = -1 ∨ z = 1 := by unfold z; split <;> simp
  have he : pointW (displaced θ w) (LedgerGrid.sideCell k s) z = seamPoint θ w (adjacent k) := by
    cases s <;> norm_num [z,LedgerGrid.sideCell,point_combo,seamPoint]; (try rfl)
  have h := (fit.point (LedgerGrid.sideCell k s) z (hz.imp_right Or.inl)).1
  have h₁ : sourceX (LedgerGrid.sideCell k s) z = _ := (LedgerGrid.edge_codes k s).1
  rw [he,h₁] at h
  refine le_trans ?_ (capX _)
  exact (abs_sub_le _ _ _).trans (add_le_add h.le (X_ok k))
theorem radD_ok (i : Fin 13) (s : ℕ) (k : Fin 11) : (radD i s k:ℝ)/(KK k*rad0) = 0.04*((sgt i:ℝ)/S)+0.065*((saN i s k:ℝ)/(3125*S*2^184*2^100)) := by
  have hD := Dr_pos k
  have hS := S_pos
  unfold radD KK; push_cast [Nat.mul_eq,Nat.add_eq]; rw [rad0_r,D4_r,T64_r,show (DD k:ℝ) = Dr k from rfl]
  generalize Dr k = D at hD ⊢
  generalize (S:ℝ) = S' at hS ⊢
  field_simp; (try ring)
theorem seam_ok (fit : Inputs θ w w) (ht : |θ-pinned| ≤ 0.000000035) (hw : ∀ i, |w i| ≤ 0.002) (k l : Fin 11) :
    |rawSeamColumn θ w k l*2^112-(SZp k l).v| ≤ (SRa (11*k+l):ℝ) := by
  obtain ⟨a₁,a₂⟩ := Ad_chk k
  have h := cs_all k l
  unfold chkSm at h
  rw [bnd_eq,bnd_eq,bnd_eq,bnd_eq] at h
  unfold Vs at h
  rw [sumK_eq,sumK_eq,fp_eq,fp_eq,← a₂,← a₁] at h
  change Nat.add (nearN (psc _ _) (psc _ (pad2 (pad2 (Bs (adjacent k).castSucc 0 k l (VP (adjacent k).castSucc 0 l)) (png (Bs (adjacent k).succ 1 k l (VP (adjacent k).succ 1 l)))) _)) _) _ = 0 at h
  rw [Nat.add_eq,Nat.add_eq_zero] at h
  obtain ⟨h₁,h₂⟩ := h
  have h₁ := nearN_ok h₁
  have h₂ : ((_:ℕ):ℝ) ≤ ((_:ℕ):ℝ) := Nat.cast_le.mpr (Nat.sub_eq_zero_iff_le.mp h₂)
  have hS := S_pos
  have hD := Dr_pos l
  have hn := LN_pos l
  have eD : (Dl2 l:ℝ) = KK l*LNt l := by unfold Dl2 KK; push_cast [Nat.mul_eq,D4_r,T64_r]; rw [show (DD l:ℝ) = Dr l from rfl]; ring
  have hx₀ := x_in fit k false
  have hx₁ := x_in fit k true
  have u₀ : |raised θ w (adjacent k).castSucc (seamPoint θ w (adjacent k))-Cr (adjacent k).castSucc-eS (adjacent k).castSucc 0| ≤ σr (adjacent k).castSucc := by
    have := UR_ok fit (adjacent k).castSucc; unfold UR at this; rw [end_R] at this; exact this
  have u₁ : |raised θ w (adjacent k).succ (seamPoint θ w (adjacent k))-Cr (adjacent k).succ-eS (adjacent k).succ 1| ≤ σr (adjacent k).succ := by
    have := UL_ok fit (adjacent k).succ; unfold UL at this; rw [end_L] at this; exact this
  have tri {a c e s : ℝ} (g₁ : |a-c-e| ≤ s) (g₂ : |e|+s ≤ 0.1375) : |a-c| ≤ 0.1375 := by
    rw [show a-c = (a-c-e)+e by ring]; exact (abs_add_le _ _).trans (by linarith)
  have u₀' := tri u₀ (e_ok (adjacent k).castSucc).2
  have u₁' := tri u₁ (e_ok (adjacent k).succ).1
  have B₀ := side_ok' fit (adjacent k).castSucc 0 l k u₀ u₀' hx₀
  have B₁ := side_ok' fit (adjacent k).succ 1 l k u₁ u₁' hx₁
  have s₀ := slope_ok' fit (adjacent k).castSucc 0 k u₀ u₀' hx₀
  have s₁ := slope_ok' fit (adjacent k).succ 1 k u₁ u₁' hx₁
  have dv (i : Fin 13) (he : edgeOf θ w i (seamPoint θ w (adjacent k))) : |deriv (realSignal θ i) (seamPoint θ w (adjacent k))| ≤ 0.065 :=
    (extension_slope ht hw (edge_node ht hw he).1).le
  have d₀ := dv (adjacent k).castSucc (Or.inr rfl)
  have d₁ := dv (adjacent k).succ (Or.inl rfl)
  have eq' : (eqN k l:ℝ) = if k = l then 1 else 0 := by
    rw [eqN_r]; by_cases hkl : k = l
    · rw [if_pos hkl,if_pos (by rw [hkl])]
    · rw [if_neg hkl,if_neg (fun h => hkl (Fin.ext h))]
  refine fin_seam (l:=lam l) (n:=LNt l) (T80:=2^80) (P:=2^112) (K:=KK l) (R0:=rad0) (q:=(eqN k l:ℝ)) (d:=rawSeamDelta θ w (adjacent k))
    (A:=2^184*Dr l*2^64*((Aus (adjacent k).succ 1).v-(Aus (adjacent k).castSucc 0).v)) (R₂:=(radD (adjacent k).castSucc 0 k:ℝ)+radD (adjacent k).succ 1 k)
    (lam_real l) hn (by positivity) (KK_pos l) (by rw [rad0_r]; positivity) (by positivity) ?_ B₀ B₁ (Nat.cast_nonneg _) ?_ ?_ ?_
  · unfold rawSeamColumn rawSeamB; rw [eq',mul_add,mul_sub]; congr 1
    by_cases hkl : k = l
    · rw [if_pos hkl.symm,if_pos hkl,hkl,one_mul,mul_div_cancel₀ _ (lam_pos l).ne']
    · rw [if_neg (fun h => hkl h.symm),if_neg hkl]; ring
  · intro hq
    have hkl : k = l := by by_contra hc; exact hq (by rw [eq',if_neg hc])
    rw [← hkl,add_div,radD_ok,radD_ok]
    have hD := Dr_pos k
    have e₁ : 2^184*Dr k*2^64*((Aus (adjacent k).succ 1).v-(Aus (adjacent k).castSucc 0).v)/KK k =
        0.04*((Cr (adjacent k).succ+eS (adjacent k).succ 1)-(Cr (adjacent k).castSucc+eS (adjacent k).castSucc 0)) := by
      rw [Aus_v,Aus_v]; unfold KK
      generalize (Cr (adjacent k).succ+eS (adjacent k).succ 1) = z
      generalize (Cr (adjacent k).castSucc+eS (adjacent k).castSucc 0) = z'
      generalize (S:ℝ) = S' at hS ⊢
      field_simp; (try ring)
    rw [e₁]; unfold rawSeamDelta
    have m₀ := mul_le_mul s₀ d₀ (abs_nonneg _) ((abs_nonneg _).trans s₀)
    have m₁ := mul_le_mul s₁ d₁ (abs_nonneg _) ((abs_nonneg _).trans s₁)
    rw [← abs_mul] at m₀ m₁
    have u₀ : |_| ≤ (sgt (adjacent k).castSucc:ℝ)/S := u₀
    have u₁ : |_| ≤ (sgt (adjacent k).succ:ℝ)/S := u₁
    rw [abs_le] at m₀ m₁ u₀ u₁ ⊢
    simp only [Fin.val_zero,Fin.val_one] at m₀ m₁ ⊢
    constructor <;> linarith [m₀.1,m₀.2,m₁.1,m₁.2,u₀.1,u₀.2,u₁.1,u₁.2]
  · rw [psc_v,psc_v,pad2_v,pad2_v,png_v,psc_v,pad2_v,png_v] at h₁
    push_cast [Nat.mul_eq,D4_r,T64_r] at h₁
    rw [eD,show (PU:ℝ) = 2^112 by norm_num [PU],show (T80:ℝ) = 2^80 by norm_num [T80],show (DD l:ℝ) = Dr l from rfl] at h₁
    refine le_trans (le_of_eq ?_) h₁
    congr 1; simp only [Fin.val_zero,Fin.val_one]; ring
  · push_cast [Nat.mul_eq,Nat.add_eq] at h₂
    rw [eD,show (PU:ℝ) = 2^112 by norm_num [PU],show (T80:ℝ) = 2^80 by norm_num [T80]] at h₂
    refine le_trans (le_of_eq ?_) (h₂.trans (le_of_eq ?_))
    · simp only [Fin.val_zero,Fin.val_one] <;> ring
    · ring
end Wits.Gaussian.V14.Red.EP
