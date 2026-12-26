/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EQr
public import WitsBenchmark.EQc_M

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 50000
/-! Endpoint matrix, part 32: combinations of grid sums against the integer tables. -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
open V13.FixedPath V11 V13.Flow Phase Phase.Ellipse Phase.Hessian Phase.Hessian.Tight Inward.Reach.NodeBudget
variable {θ t : ℝ} {v w : Fin 14 → ℝ}
theorem mot_ok (fit : Inputs θ w w) : Mot (mR θ w) (uR θ w) (UL θ w) (UR θ w) := ⟨envR fit,UL_ok fit,UR_ok fit⟩
theorem QT_chk : ∀ c : Fin 13, ∀ k : Fin 11, atIndex (liftRows c) k.val+(O120:ℤ) = QT (Nat.add (Nat.mul 11 c) k) := by decide +kernel
theorem LN_chk : ∀ k : Fin 11, lambdaN k = LNt k ∧ 0 < LNt k := by decide +kernel
theorem Ad_chk : ∀ l : Fin 11, ((adjacent l).castSucc:Fin 13).val = Ad l ∧ ((adjacent l).succ:Fin 13).val = Nat.add (Ad l) 1 := by decide +kernel
theorem q_real (c : Fin 13) (k : Fin 11) : qLift c k = ((QT (Nat.add (Nat.mul 11 c) k):ℝ)-O120)/2^105 := by
  have h : (atIndex (liftRows c) k.val:ℝ)+(O120:ℝ) = QT (Nat.add (Nat.mul 11 c) k) := by exact_mod_cast QT_chk c k
  unfold qLift; rw [← h,show (liftScale:ℝ) = 2^105 by norm_num [liftScale]]; ring
theorem lam_real (k : Fin 11) : lam k = (LNt k:ℝ)/2^80 := by
  unfold lam; rw [(LN_chk k).1]; norm_num [lambdaUnit]
theorem LN_pos (k : Fin 11) : (0:ℝ) < LNt k := by exact_mod_cast (LN_chk k).2
theorem Mn_pos (c : Fin 13) : (0:ℝ) < Mn c := by
  have := (m_ok c 0).2.1; unfold Mr at this
  by_contra h; exact absurd this (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by positivity)))
theorem T105_r : (T105:ℝ) = 2^105 := by norm_num [T105]
theorem absN_r (a : P2) : (absN a:ℝ) = |a.v| := by unfold absN P2.v; exact adN_real _ _
theorem eqN_r (a b : ℕ) : (eqN a b:ℝ) = if a = b then 1 else 0 := by
  unfold eqN
  split
  · rename_i h; rw [h]; simp [adN]
  · rename_i h
    have : Nat.sub 1 (adN a b) = 0 := by unfold adN; simp only [Nat.sub_eq,Nat.add_eq]; omega
    rw [this]; simp
def Dr (l : Fin 11) : ℝ := (DD l:ℝ)
theorem Dr_eq (l : Fin 11) : Dr l = 2^105*(Mn (adjacent l).castSucc*Mn (adjacent l).succ) := by
  unfold Dr DD MM; rw [(Ad_chk l).1,(Ad_chk l).2]; push_cast [Nat.mul_eq,T105_r]; ring
theorem Dr_pos (l : Fin 11) : 0 < Dr l := by rw [Dr_eq]; have := Mn_pos (adjacent l).castSucc; have := Mn_pos (adjacent l).succ; positivity
/-- relative motion of the source density at a cut -/
def eta1 (θ : ℝ) (w : Fin 14 → ℝ) (l : Fin 11) : ℝ := spd θ w l/lam l^2-1
def ep (θ : ℝ) (w : Fin 14 → ℝ) (l : Fin 11) (k : Fin 3) : ℝ := if k = 0 then 0 else eta1 θ w l
theorem eta_le (fit : Inputs θ w w) (l : Fin 11) : |eta1 θ w l| ≤ 0.0042 := by
  have h := (fit.cut l).2.2
  have hl := sq_pos_of_pos (lam_pos l)
  unfold eta1 spd; rw [abs_le]
  constructor
  · have : 0.9958 ≤ sourcePdf (displaced θ w (freeIndex l))/lam l^2 := by rw [le_div_iff₀ hl]; exact h.1
    linarith
  · have : sourcePdf (displaced θ w (freeIndex l))/lam l^2 ≤ 1.0042 := by rw [div_le_iff₀ hl]; exact h.2
    linarith
theorem kap_ok (fit : Inputs θ w w) (l : Fin 11) (k : Fin 3) : |1+ep θ w l k| ≤ (kapN k:ℝ)/10000 ∧ |ep θ w l k| ≤ (muN k:ℝ)/10000 := by
  have h := eta_le fit l
  have h' : |1+eta1 θ w l| ≤ 1.0042 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  unfold ep
  fin_cases k
  · have a : kapN 0 = 10000 := rfl; have b : muN 0 = 0 := rfl
    simp only [Fin.zero_eta,if_true,Fin.val_zero,a,b]; norm_num
  · have a : kapN 1 = 10042 := rfl; have b : muN 1 = 42 := rfl
    rw [if_neg (by decide)]
    exact ⟨h'.trans (by change _ ≤ ((kapN 1:ℕ):ℝ)/10000; rw [a]; norm_num),h.trans (by change _ ≤ ((muN 1:ℕ):ℝ)/10000; rw [b]; norm_num)⟩
  · have a : kapN 2 = 10042 := rfl; have b : muN 2 = 42 := rfl
    rw [if_neg (by decide)]
    exact ⟨h'.trans (by change _ ≤ ((kapN 2:ℕ):ℝ)/10000; rw [a]; norm_num),h.trans (by change _ ≤ ((muN 2:ℕ):ℝ)/10000; rw [b]; norm_num)⟩
def x0 (i : Fin 13) (l : Fin 11) (c : Fin 13) (k : Fin 3) : ℝ := (Xc i l c k).v/Dr l
theorem xr_eq (i : Fin 13) (l : Fin 11) (c : Fin 13) (k : Fin 3) : xr θ w i l c k = x0 i l c k*(1+ep θ w l k) := by
  have hl := (LN_pos l).ne'
  have h₁ := (Mn_pos (adjacent l).castSucc).ne'
  have h₂ := (Mn_pos (adjacent l).succ).ne'
  have h₁' : (Mn (adjacent l):ℝ) ≠ 0 := h₁
  have h₂' : (Mn ((adjacent l:ℕ)+1):ℝ) ≠ 0 := h₂
  have hs : spd θ w l = lam l^2*(1+eta1 θ w l) := by unfold eta1; have := (lam_pos l).ne'; field_simp; ring
  obtain ⟨a₁,a₂⟩ := Ad_chk l
  unfold x0; rw [Dr_eq]
  fin_cases k
  · change qLift c l-qLift i l = (psc (MM l) ⟨QT (Nat.add (Nat.mul 11 c) l),QT (Nat.add (Nat.mul 11 i) l)⟩:P2).v/_*(1+0)
    rw [psc_v,q_real,q_real]; unfold MM; rw [← a₂,← a₁]; unfold P2.v; push_cast [Nat.mul_eq]; field_simp; (try ring)
  · change (if c = (adjacent l).succ then -(spd θ w l/Mr c) else 0) = (⟨0,Nat.mul (eqN c (Nat.add (Ad l) 1)) (Nat.mul (Nat.mul (LNt l) (LNt l)) (Nat.mul T105 (Mn (Ad l))))⟩:P2).v/_*(1+eta1 θ w l)
    rw [← a₂,← a₁]; unfold P2.v; push_cast [Nat.mul_eq,eqN_r,T105_r]
    by_cases hc : c = (adjacent l).succ
    · rw [if_pos hc,if_pos (by rw [hc]),hs,lam_real,hc]; unfold Mr; field_simp; (try ring)
    · rw [if_neg hc,if_neg (fun h => hc (Fin.ext h))]; simp
  · change (if c = (adjacent l).castSucc then spd θ w l/Mr c else 0) = (⟨Nat.mul (eqN c (Ad l)) (Nat.mul (Nat.mul (LNt l) (LNt l)) (Nat.mul T105 (Mn (Nat.add (Ad l) 1)))),0⟩:P2).v/_*(1+eta1 θ w l)
    rw [← a₂,← a₁]; unfold P2.v; push_cast [Nat.mul_eq,eqN_r,T105_r]
    by_cases hc : c = (adjacent l).castSucc
    · rw [if_pos hc,if_pos (by rw [hc]),hs,lam_real,hc]; unfold Mr; field_simp; (try ring)
    · rw [if_neg hc,if_neg (fun h => hc (Fin.ext h))]; simp
def mi (e p : Fin 2) (k : Fin 3) : ℕ := 6*e+3*p+k
theorem mi_eq (e p : Fin 2) (k : Fin 3) : mi e p k/6 = e ∧ mi e p k/3%2 = p ∧ mi e p k%3 = k := by unfold mi; omega
theorem cem_eq (i : Fin 13) (e p : Fin 2) (k : Fin 3) : cem i (mi e p k) = cel (2*i+e) p := by
  obtain ⟨h₁,h₂,_⟩ := mi_eq e p k
  change cel (2*i+mi e p k/6) (mi e p k/3%2) = _; rw [h₁,h₂]
theorem Xh_eq (i : Fin 13) (l : Fin 11) (e p : Fin 2) (k : Fin 3) : (Xh i l (mi e p k)).v/Dr l = exX (x0 i l) (cel (2*i+e) p) k := by
  have h₃ : Nat.mod (mi e p k) 3 = k := (mi_eq e p k).2.2
  unfold Xh exX; rw [cem_eq,h₃,psc_v]
  split
  · rename_i h
    have : cin (cel (2*i+e) p) = 1 := by unfold cin; simp only [Nat.sub_eq]; omega
    rw [this,Nat.cast_one,one_mul]; rfl
  · rename_i h
    have : cin (cel (2*i+e) p) = 0 := by unfold cin; simp only [Nat.sub_eq]; omega
    rw [this,Nat.cast_zero,zero_mul,zero_div]
theorem flatN (g : ℕ → ℝ) : ∑ m ∈ range 12, g m = ∑ e : Fin 2, ∑ p : Fin 2, ∑ k : Fin 3, g (mi e p k) := by
  simp only [Fin.sum_univ_two,Fin.sum_univ_three,sum_range_succ,range_zero,sum_empty]
  norm_num [mi]; ring
/-- the general combination -/
theorem comb_ok (fit : Inputs θ w w) (i : Fin 13) (l : Fin 11) {SS' : Fin 13 → Fin 3 → ℝ} {N A : Fin 2 → Fin 2 → Fin 3 → ℝ} {ρ L : ℕ → ℕ}
    (h₁ : ∀ c k, |SS' c k-∑ e : Fin 2, ∑ p : Fin 2, if cel (2*i+e) p = c then N e p k else 0| ≤ (FTt (39*i+(3*c+k)):ℝ)/2^100)
    (h₂ : ∀ e p k, |N e p k-A e p k| ≤ (ρ (mi e p k):ℝ)/2^64 ∧ |A e p k| ≤ (L (mi e p k):ℝ)/2^64) :
    |∑ c, ∑ k, xr θ w i l c k*SS' c k-(∑ e : Fin 2, ∑ p : Fin 2, ∑ k : Fin 3, (Xh i l (mi e p k)).v/Dr l*A e p k)| ≤ (rrN i l ρ L:ℝ)/(Dr l*(2^64*2^36)*10000) ∧
    |∑ e : Fin 2, ∑ p : Fin 2, ∑ k : Fin 3, (Xh i l (mi e p k)).v/Dr l*A e p k| ≤ (wwN i l L:ℝ)/(Dr l*2^64) := by
  have hD := Dr_pos l
  have C := combo (n:=fun e p => cel (2*i+e) p) (x:=x0 i l) (ε:=ep θ w l) (κ:=fun k => (kapN k:ℝ)/10000) (μ:=fun k => (muN k:ℝ)/10000) (S:=SS')
    (φ:=fun c k => (FTt (39*i+(3*c+k)):ℝ)/2^100) (N:=N) (A:=A) (ρ:=fun e p k => (ρ (mi e p k):ℝ)/2^64) (L:=fun e p k => (L (mi e p k):ℝ)/2^64)
    (fun k => (kap_ok fit l k).1) (fun k => (kap_ok fit l k).2) h₁ (fun e p k _ => h₂ e p k)
  simp only [← xr_eq,← Xh_eq] at C
  refine ⟨C.1.trans (le_of_eq ?_),C.2.trans (le_of_eq ?_)⟩
  · have e₁ : (rrN i l ρ L:ℝ) = (∑ c : Fin 13, ∑ k : Fin 3, |(Xc i l c k).v| *((kapN k:ℝ)*(FTt (39*i+(3*c+k)):ℝ)))+
        ∑ e : Fin 2, ∑ p : Fin 2, ∑ k : Fin 3, |(Xh i l (mi e p k)).v| *(((kapN k:ℝ)*ρ (mi e p k)+(muN k:ℝ)*L (mi e p k))*2^36) := by
      unfold rrN farN
      rw [Nat.add_eq,Nat.cast_add,runN_sum,runN_sum,Nat.cast_sum,Nat.cast_sum,sum_range,flatN]
      congr 1
      · refine sum_congr rfl fun c _ => ?_
        rw [runN_sum,Nat.cast_sum,sum_range]
        exact sum_congr rfl fun k _ => by push_cast [Nat.mul_eq,absN_r]; rfl
      · refine sum_congr rfl fun e _ => sum_congr rfl fun p _ => sum_congr rfl fun k _ => ?_
        have h₃ : Nat.mod (mi e p k) 3 = k := (mi_eq e p k).2.2
        rw [h₃]; push_cast [Nat.mul_eq,Nat.add_eq,absN_r]; rw [show (T36:ℝ) = 2^36 by norm_num [T36]]
    rw [e₁,add_div]
    congr 1
    · rw [sum_div]; refine sum_congr rfl fun c _ => ?_
      rw [sum_div]; refine sum_congr rfl fun k _ => ?_
      unfold x0; rw [abs_div,abs_of_pos hD,div_mul_div_comm,div_mul_div_comm,show (2:ℝ)^100 = 2^64*2^36 by norm_num]; congr 1; ring
    · rw [sum_div]; refine sum_congr rfl fun e _ => ?_
      rw [sum_div]; refine sum_congr rfl fun p _ => ?_
      rw [sum_div]; refine sum_congr rfl fun k _ => ?_
      rw [abs_div,abs_of_pos hD]; field_simp; (try ring)
  · unfold wwN; rw [runN_sum,Nat.cast_sum,flatN,sum_div]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_div]; refine sum_congr rfl fun p _ => ?_
    rw [sum_div]; refine sum_congr rfl fun k _ => ?_
    rw [abs_div,abs_of_pos hD]; push_cast [Nat.mul_eq,absN_r]; field_simp
end Wits.Gaussian.V14.Red.EP
