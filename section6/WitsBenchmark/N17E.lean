/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.N17D

@[expose] public section

/-! Fast E.17: risk rows, mass ratios and credits in natural numbers. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Wits.Gaussian.V14.Outer (interval_mass_pos)
open Col (seqN seqN_eq BT colV claim)
open Risk (RT valHi valLo leafHi leafLo dHi dLo)
open Red (blt_iff ble_iff risks)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
variable {G : Book} {TT : ℝ → ℝ} {a p q κ : ℝ} {C : FN} {x : Env} {c₁ c₂ : ℕ} {g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ}

/-! ### Rows of the risk tables -/
theorem enc_eq (x : ℕ) : ((enc x:ℕ):ℤ) = dLo x+4503599627370496 := by
  unfold enc dLo
  change ((x+4503599627370496*(1-(1-x)):ℕ):ℤ) = _
  rcases Nat.eq_zero_or_pos x with h|h
  · subst h;rfl
  rw [show Nat.ble 1 x = true from ble_iff.mpr h,show 1-(1-x) = 1 by omega]
  simp
def rlT (i : ℕ) (t : RT) : ℕ := RT.rec (motive := fun _ => ℕ) 0 (fun s m N => enc (Nat.mul (Nat.land (Nat.shiftRight N (Nat.mul 40 (Nat.sub i s))) 1099511627775) (Nat.sub 1 (Nat.sub i m))))
  (fun _ _ _ _ _ => 0) t
theorem rlT_row (i K : ℕ) (t : RT) : rlT i (Red.row t K) = enc (t.at leafLo K i) := by
  induction t with
  | nil => rfl
  | leaf s m N =>
    change enc (Nat.land (Nat.shiftRight N (40*(i-s))) 1099511627775*(1-(i-m))) = enc (leafLo s m N i)
    unfold leafLo
    cases h : Nat.ble i m
    · have : ¬ i ≤ m := fun hh => by rw [ble_iff.mpr hh] at h;exact Bool.noConfusion h
      rw [show 1-(i-m) = 0 by omega,Nat.mul_zero];rfl
    have := ble_iff.mp h
    rw [show 1-(i-m) = 1 by omega,Nat.mul_one];rfl
  | node p a b ha hb =>
    change rlT i (cond (Nat.ble p K) (Red.row b K) (Red.row a K)) = enc (cond (Nat.ble p K) (b.at leafLo K i) (a.at leafLo K i))
    cases Nat.ble p K
    · exact ha
    exact hb
theorem rlE_eq {K i : ℕ} (hK : K < 320) : ((rlE C K i:ℕ):ℤ) = valLo C.L i ((K:ℤ)-160)+4503599627370496 := by
  change ((rlT i (Red.row C.L K):ℕ):ℤ) = _
  rw [rlT_row,enc_eq]
  unfold valLo
  rw [show Int.toNat ((K:ℤ)-160+160) = K by omega,show Nat.ble 320 K = false by
    rw [Bool.eq_false_iff];exact fun h => absurd (ble_iff.mp h) (by omega)]
  rfl
def rhT (i : ℕ) (t : RT) : ℕ := RT.rec (motive := fun _ => ℕ) 281474976710656 (fun s m N => dcH (Nat.land (Nat.shiftRight N (Nat.mul 40 (Nat.sub (Nat.sub i (Nat.sub i m)) s))) 1099511627775) (Nat.sub s i))
  (fun _ _ _ _ _ => 281474976710656) t
theorem dcH_ge (x y : ℕ) : dHi x ≤ dcH x y ∧ (0 < y → 281474976710656 ≤ dcH x y) := by
  unfold dcH dHi
  change _ ≤ x+281474976710656*((1-x)+y) ∧ (_ → _ ≤ x+281474976710656*((1-x)+y))
  refine ⟨?_,fun h => by omega⟩
  cases h : Nat.ble 1 x
  · have : ¬ 1 ≤ x := fun hh => by rw [ble_iff.mpr hh] at h;exact Bool.noConfusion h
    change 281474976710656 ≤ _
    omega
  exact Nat.le_add_right _ _
theorem rhT_row (i K : ℕ) (t : RT) : dHi (t.at leafHi K i) ≤ rhT i (Red.row t K) := by
  induction t with
  | nil => exact le_rfl
  | leaf s m N =>
    change dHi (leafHi s m N i) ≤ dcH (Nat.land (Nat.shiftRight N (40*(i-(i-m)-s))) 1099511627775) (s-i)
    unfold leafHi
    cases h : Nat.ble s i
    · have : ¬ s ≤ i := fun hh => by rw [ble_iff.mpr hh] at h;exact Bool.noConfusion h
      exact (dcH_ge _ _).2 (by omega)
    refine le_trans (le_of_eq ?_) (dcH_ge _ _).1
    change dHi (Nat.land (Nat.shiftRight N (40*(cond (Nat.ble i m) i m-s))) 1099511627775) = _
    congr 5
    cases h' : Nat.ble i m
    · have : ¬ i ≤ m := fun hh => by rw [ble_iff.mpr hh] at h';exact Bool.noConfusion h'
      change m = _
      omega
    have := ble_iff.mp h'
    change i = _
    omega
  | node p a b ha hb =>
    change dHi (cond (Nat.ble p K) (b.at leafHi K i) (a.at leafHi K i)) ≤ rhT i (cond (Nat.ble p K) (Red.row b K) (Red.row a K))
    cases Nat.ble p K
    · exact ha
    exact hb
theorem rhE_ge {K i : ℕ} (hK : K < 320) : valHi C.H i ((K:ℤ)-160) ≤ ((rhE C K i:ℕ):ℤ) := by
  change _ ≤ ((rhT i (Red.row C.H K):ℕ):ℤ)
  unfold valHi
  rw [show Int.toNat ((K:ℤ)-160+160) = K by omega,show Nat.ble 320 K = false by
    rw [Bool.eq_false_iff];exact fun h => absurd (ble_iff.mp h) (by omega)]
  exact Int.ofNat_le.mpr (rhT_row i K C.H)
theorem chord_lo {w a b : ℕ} {f g : ℤ} (hw : w ≤ 512) (ha : (a:ℤ) = f+4503599627370496) (hb : (b:ℤ) = g+4503599627370496) :
    ((((512-w)*a+w*b)/512-4503599627370496:ℕ):ℤ) = max 0 (chordDn w f g) := by
  have e : (((512-w)*a+w*b:ℕ):ℤ) = mix w f g+4503599627370496*512 := by
    unfold mix;push_cast [Nat.cast_sub hw];rw [ha,hb];ring
  have h : ((((512-w)*a+w*b)/512:ℕ):ℤ) = chordDn w f g+4503599627370496 := by
    unfold chordDn
    omega
  omega
theorem chord_hi {w a b : ℕ} {f g : ℤ} (hw : w ≤ 512) (ha : f ≤ (a:ℤ)) (hb : g ≤ (b:ℤ)) :
    chordUp w f g ≤ ((((512-w)*a+w*b+511)/512:ℕ):ℤ) := by
  have e : (((512-w)*a+w*b:ℕ):ℤ) = (512-(w:ℤ))*a+w*b := by push_cast [Nat.cast_sub hw];ring
  have h₁ : (512-(w:ℤ))*f ≤ (512-w)*a := mul_le_mul_of_nonneg_left ha (by omega)
  have h₂ : (w:ℤ)*g ≤ w*b := mul_le_mul_of_nonneg_left hb (by omega)
  have h₃ : mix w f g ≤ (((512-w)*a+w*b:ℕ):ℤ) := by rw [e];unfold mix;exact add_le_add h₁ h₂
  unfold chordUp cup
  omega

/-- The two facing risks when the mass ratio is at least `exp (th n w)`. -/
theorem face_lo {H L : ℕ → RT} {c n w : ℕ} (rk : (risks H L).OK) (hH : C.H = H c) (hL : C.L = L c) (s : Spot G TT a p q)
    (hn : n ≤ 178) (hw : w ≤ 512) (h₁ : rn g₁ ≤ μ TT p q-μ TT a p) (h₂ : μ TT p q-μ TT a p ≤ rn g₂)
    (hd : Real.exp (th n w) ≤ weight a p/weight p q)
    (v₁ : rawMoment (centered TT a p) 2 ≤ rd (Risk.vz c:ℤ)) (v₂ : rawMoment (centered TT p q) 2 ≤ rd (Risk.vz c:ℤ)) :
    rn (((512-w)*rlE C (n+140) ((g₂+20971519)/20971520)+w*rlE C (n+141) ((g₂+20971519)/20971520))/512-4503599627370496) ≤
      halfPaid (Adjacent.turn (signal TT p q) 0) ∧
    halfPaid (signal TT a p) ≤ rn ((w*rhE C (179-n) (g₁/20971520)+(512-w)*rhE C (180-n) (g₁/20971520)+511)/512) := by
  have hw' : p ∈ Icc (-34.5:ℝ) 34.5 := ⟨by linarith only [s.hw.1],s.hw.2⟩
  have f₁ : Faced (rd (Risk.vz c:ℤ)) (signal TT a p) (μ TT p q-μ TT a p) (weight p q/weight a p) :=
    ⟨TT,s.ht,a,p,q,s.ha,s.hp,s.hq,s.hn,s.hm,hw',rfl,v₁,v₂,.inl ⟨s.hw.1,rfl,rfl⟩⟩
  have f₂ : Faced (rd (Risk.vz c:ℤ)) (Adjacent.turn (signal TT p q) 0) (μ TT p q-μ TT a p) (weight a p/weight p q) :=
    ⟨TT,s.ht,a,p,q,s.ha,s.hp,s.hq,s.hn,s.hm,hw',rfl,v₁,v₂,.inr ⟨rfl,rfl⟩⟩
  have i₁ : (((g₁/20971520:ℕ):ℤ):ℝ)/100 ≤ μ TT p q-μ TT a p := by
    refine le_trans ?_ h₁
    have := gdn_le (g₁:ℤ)
    rw [rn_rd] at this
    exact this
  have i₂ : μ TT p q-μ TT a p ≤ ((((g₂+20971519)/20971520:ℕ):ℤ):ℝ)/100 := by
    refine h₂.trans ?_
    have := le_gup (g₂:ℤ)
    rw [rn_rd,Red.gup_nat] at this
    exact this
  have wa : 0 < weight a p := interval_mass_pos classical s.hn.1
  have wb : 0 < weight p q := interval_mass_pos classical s.hm.1
  have wi : weight p q/weight a p = (weight a p/weight p q)⁻¹ := (inv_div _ _).symm
  have k₁ : weight p q/weight a p ≤ Real.exp (xr (19-(n:ℤ)) (512-w)) := by
    rw [wi,←th_turn hw,Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hd
  rw [th_xr] at hd
  constructor
  · have h := floor_nn (rk.lo c _ _ _ hw _ _ _ f₂ i₂ hd)
    refine le_trans (le_of_eq ?_) h
    rw [←rn_rd]
    congr 1
    refine chord_lo hw ?_ ?_
    · rw [rlE_eq (by omega),hL]
      congr 1
      change valLo _ _ _ = valLo _ _ _
      congr 1;push_cast;ring
    rw [rlE_eq (by omega),hL]
    congr 1
    change valLo _ _ _ = valLo _ _ _
    congr 1;push_cast;ring
  have h := rk.hi c _ _ _ (Nat.sub_le 512 w) _ _ _ f₁ i₁ k₁
  refine h.trans ?_
  rw [←rn_rd]
  refine rd_mono ?_
  have e : w*rhE C (179-n) (g₁/20971520)+(512-w)*rhE C (180-n) (g₁/20971520) =
      (512-(512-w))*rhE C (179-n) (g₁/20971520)+(512-w)*rhE C (180-n) (g₁/20971520) := by rw [Nat.sub_sub_self hw]
  rw [e]
  refine chord_hi (Nat.sub_le _ _) ?_ ?_
  · refine le_trans (le_of_eq ?_) (rhE_ge (by omega))
    rw [hH]
    change valHi _ _ _ = valHi _ _ _
    congr 1;omega
  refine le_trans (le_of_eq ?_) (rhE_ge (by omega))
  rw [hH]
  change valHi _ _ _ = valHi _ _ _
  congr 1;omega
/-- The two facing risks when the mass ratio is at most `exp (th n w)`. -/
theorem face_hi {H L : ℕ → RT} {c n w : ℕ} (rk : (risks H L).OK) (hH : C.H = H c) (hL : C.L = L c) (s : Spot G TT a p q)
    (hn : n ≤ 178) (hw : w ≤ 512) (h₁ : rn g₁ ≤ μ TT p q-μ TT a p) (h₂ : μ TT p q-μ TT a p ≤ rn g₂)
    (hu : weight a p/weight p q ≤ Real.exp (th n w))
    (v₁ : rawMoment (centered TT a p) 2 ≤ rd (Risk.vz c:ℤ)) (v₂ : rawMoment (centered TT p q) 2 ≤ rd (Risk.vz c:ℤ)) :
    rn ((w*rlE C (179-n) ((g₂+20971519)/20971520)+(512-w)*rlE C (180-n) ((g₂+20971519)/20971520))/512-4503599627370496) ≤
      halfPaid (signal TT a p) ∧
    halfPaid (Adjacent.turn (signal TT p q) 0) ≤ rn (((512-w)*rhE C (n+140) (g₁/20971520)+w*rhE C (n+141) (g₁/20971520)+511)/512) := by
  have hw' : p ∈ Icc (-34.5:ℝ) 34.5 := ⟨by linarith only [s.hw.1],s.hw.2⟩
  have f₁ : Faced (rd (Risk.vz c:ℤ)) (signal TT a p) (μ TT p q-μ TT a p) (weight p q/weight a p) :=
    ⟨TT,s.ht,a,p,q,s.ha,s.hp,s.hq,s.hn,s.hm,hw',rfl,v₁,v₂,.inl ⟨s.hw.1,rfl,rfl⟩⟩
  have f₂ : Faced (rd (Risk.vz c:ℤ)) (Adjacent.turn (signal TT p q) 0) (μ TT p q-μ TT a p) (weight a p/weight p q) :=
    ⟨TT,s.ht,a,p,q,s.ha,s.hp,s.hq,s.hn,s.hm,hw',rfl,v₁,v₂,.inr ⟨rfl,rfl⟩⟩
  have i₁ : (((g₁/20971520:ℕ):ℤ):ℝ)/100 ≤ μ TT p q-μ TT a p := by
    refine le_trans ?_ h₁
    have := gdn_le (g₁:ℤ)
    rw [rn_rd] at this
    exact this
  have i₂ : μ TT p q-μ TT a p ≤ ((((g₂+20971519)/20971520:ℕ):ℤ):ℝ)/100 := by
    refine h₂.trans ?_
    have := le_gup (g₂:ℤ)
    rw [rn_rd,Red.gup_nat] at this
    exact this
  have wa : 0 < weight a p := interval_mass_pos classical s.hn.1
  have wb : 0 < weight p q := interval_mass_pos classical s.hm.1
  have hr : 0 < weight a p/weight p q := div_pos wa wb
  have wi : weight p q/weight a p = (weight a p/weight p q)⁻¹ := (inv_div _ _).symm
  have k₂ : Real.exp (xr (19-(n:ℤ)) (512-w)) ≤ weight p q/weight a p := by
    rw [wi,←th_turn hw,Real.exp_neg]
    exact inv_anti₀ hr hu
  rw [th_xr] at hu
  have e : ∀ A B : ℕ, w*A+(512-w)*B = (512-(512-w))*A+(512-w)*B := fun A B => by rw [Nat.sub_sub_self hw]
  constructor
  · have h := floor_nn (rk.lo c _ _ _ (Nat.sub_le 512 w) _ _ _ f₁ i₂ k₂)
    refine le_trans (le_of_eq ?_) h
    rw [←rn_rd,e]
    congr 1
    refine chord_lo (Nat.sub_le _ _) ?_ ?_
    · rw [rlE_eq (by omega),hL]
      congr 1
      change valLo _ _ _ = valLo _ _ _
      congr 1;omega
    rw [rlE_eq (by omega),hL]
    congr 1
    change valLo _ _ _ = valLo _ _ _
    congr 1;omega
  have h := rk.hi c _ _ _ hw _ _ _ f₂ i₁ hu
  refine h.trans ?_
  rw [←rn_rd]
  refine rd_mono ?_
  refine chord_hi hw ?_ ?_
  · refine le_trans (le_of_eq ?_) (rhE_ge (by omega))
    rw [hH]
    change valHi _ _ _ = valHi _ _ _
    congr 1;omega
  refine le_trans (le_of_eq ?_) (rhE_ge (by omega))
  rw [hH]
  change valHi _ _ _ = valHi _ _ _
  congr 1;omega

/-! ### Mass ratios -/
theorem ratio_eq (s : Spot G TT a p q) : weight a p/weight p q = priorRatio a p/(1-ratioQ p q) ∧ 0 < 1-ratioQ p q ∧ 0 < priorRatio a p := by
  have hQ := Qp p
  have h₁ : Q₀ q < Q₀ p := tail_strict s.hm.1
  have h₂ : Q₀ p < Q₀ a := tail_strict s.hn.1
  have e₃ : 1-ratioQ p q = (Q₀ p-Q₀ q)/Q₀ p := by
    have e₅ : ratioQ p q = Q₀ q/Q₀ p := rfl
    rw [e₅];field_simp
  have e₄ : priorRatio a p = (Q₀ a-Q₀ p)/Q₀ p := rfl
  refine ⟨?_,?_,?_⟩
  · rw [weight_tail s.hn.1,weight_tail s.hm.1,e₃,e₄,div_div_div_cancel_right₀ hQ.ne']
  · rw [e₃];exact div_pos (sub_pos.mpr h₁) hQ
  rw [e₄];exact div_pos (sub_pos.mpr h₂) hQ
theorem ratio_lo {s : Spot G TT a p q} (S : Sit C x c₁ c₂ κ s) (iv : Iv C g₁ L₁ L₂ R₁ R₂)
    (hL : rn L₁ ≤ p-a) (hL' : p-a ≤ rn L₂) (hR : q-p ≤ rn R₂) {n w : ℕ} (hn : n < 180) (hw : w ≤ 512)
    (hV : (Nat.succ (pp n w)*Nat.succ (pp n w))*((C.Qc-qlP ((c₂+R₂+1048575)/1048576))*C.Qa) ≤
      (qlB ((c₁+137440002047-L₁)/1048576)-C.Qa)*C.Qc*4835703278458516698824704000000) :
    Real.exp (th n w) ≤ weight a p/weight p q := by
  obtain ⟨f,t,_,_,kn,_,_⟩ := S
  obtain ⟨e₀,pj,pb⟩ := ratio_eq s
  have cp := f.pos kn
  have hp₀ : 0 ≤ q-p := by have := s.hm.1;linarith only [this]
  have b₁ := (prior_box cp ⟨hL,hL'⟩ (rn_nn _)).1
  have j₁ := (next_box cp (L:=0) ⟨hp₀,hR⟩ le_rfl).1
  have hR₂ : 0 < rn R₂ := by have := s.hm.1;linarith only [this,hR]
  have k₁ := t.lo (c₂+R₂)
  rw [rn_add] at k₁
  have hL₂ : L₁ ≤ L₂ := by
    have := hL.trans hL'
    rw [←rn_rd,←rn_rd,rd_le_iff] at this
    exact_mod_cast this
  have k₂ := t.loB c₁ L₁ (by have := iv.l₂;have := f.n₂;omega)
  generalize qlP ((c₂+R₂+1048575)/1048576) = qy at *
  generalize qlB ((c₁+137440002047-L₁)/1048576) = qa at *
  have qA := f.hQa t
  have qC := f.hQc t
  have pA : (0:ℝ) < C.Qa := (mul_pos t.pos (Qp _)).trans_le qA
  have pC : (0:ℝ) < C.Qc := (mul_pos t.pos (Qp _)).trans_le qC
  have r₁ : 1-ratioQ p q ≤ ((C.Qc-qy:ℕ):ℝ)/C.Qc := by
    have h₁ : (qy:ℝ)/C.Qc ≤ Q₀ (rn c₂+rn R₂)/Q₀ (rn c₂) := by
      rw [←mul_div_mul_left (Q₀ (rn c₂+rn R₂)) _ t.pos.ne']
      exact div_le_div₀ (mul_pos t.pos (Qp _)).le k₁ (mul_pos t.pos (Qp _)) qC
    have h₂ : Q₀ (rn c₂+rn R₂)/Q₀ (rn c₂) ≤ ratioQ p q := j₁
    have h₃ := div_le_div_of_nonneg_right (sub_ge C.Qc qy) pC.le
    rw [sub_div,div_self pC.ne'] at h₃
    linarith only [h₁,h₂,h₃]
  have hD : (0:ℝ) < ((C.Qc-qy:ℕ):ℝ) := by
    have := pj.trans_le r₁
    rwa [lt_div_iff₀ pC,zero_mul] at this
  have hE : Real.exp (th n w) ≤ rh (Nat.succ (pp n w))*rh (Nat.succ (pp n w)) := by
    rw [←half_sq]
    exact mul_le_mul (pp_up hn hw) (pp_up hn hw) (Real.exp_pos _).le (rh_nn _)
  have h₄ : (rh (Nat.succ (pp n w))*rh (Nat.succ (pp n w)))*(((C.Qc-qy:ℕ):ℝ)*C.Qa) ≤ ((qa-C.Qa:ℕ):ℝ)*C.Qc := by
    have h : (((Nat.succ (pp n w)*Nat.succ (pp n w))*((C.Qc-qy)*C.Qa):ℕ):ℝ) ≤ (((qa-C.Qa)*C.Qc*4835703278458516698824704000000:ℕ):ℝ) := by exact_mod_cast hV
    have e : (rh (Nat.succ (pp n w))*rh (Nat.succ (pp n w)))*(((C.Qc-qy:ℕ):ℝ)*C.Qa) =
        (((Nat.succ (pp n w)*Nat.succ (pp n w))*((C.Qc-qy)*C.Qa):ℕ):ℝ)/4835703278458516698824704000000 := by
      unfold rh;push_cast;ring
    rw [e,div_le_iff₀ (by norm_num)]
    refine h.trans (le_of_eq ?_)
    push_cast;ring
  have h₅ := (mul_le_mul_of_nonneg_right hE (mul_pos hD pA).le).trans h₄
  have h₆ : 0 < ((qa-C.Qa:ℕ):ℝ) := by
    have := (mul_pos (Real.exp_pos (th n w)) (mul_pos hD pA)).trans_le h₅
    exact (mul_pos_iff_of_pos_right pC).mp this
  have h₇ : C.Qa < qa := by
    have : 0 < qa-C.Qa := by exact_mod_cast h₆
    omega
  rw [Nat.cast_sub h₇.le] at h₅
  have r₂ : ((qa:ℝ)-C.Qa)/C.Qa ≤ priorRatio a p := by
    refine le_trans ?_ b₁
    unfold priorRatio
    have h₁ : (qa:ℝ)/C.Qa ≤ Q₀ (rn c₁-rn L₁)/Q₀ (rn c₁) := by
      rw [←mul_div_mul_left (Q₀ (rn c₁-rn L₁)) _ t.pos.ne']
      exact div_le_div₀ (mul_pos t.pos (Qp _)).le k₂ (mul_pos t.pos (Qp _)) qA
    rw [sub_div,sub_div,div_self pA.ne',div_self (Qp _).ne']
    exact sub_le_sub_right h₁ _
  rw [e₀,le_div_iff₀ pj]
  refine (mul_le_mul_of_nonneg_left r₁ (Real.exp_pos _).le).trans (le_trans ?_ r₂)
  rw [le_div_iff₀ pA,mul_assoc,mul_comm (_/_) _,mul_div_assoc',←mul_div_assoc,div_le_iff₀ pC]
  refine le_trans (le_of_eq (by ring)) h₅
theorem ratio_hi {s : Spot G TT a p q} (S : Sit C x c₁ c₂ κ s) (iv : Iv C g₁ L₁ L₂ R₁ R₂)
    (hL : rn L₁ ≤ p-a) (hL' : p-a ≤ rn L₂) (hR : rn R₁ ≤ q-p) {n w : ℕ} (hn : n < 180) (hw : w ≤ 512)
    (hV : (qhB ((c₂+137438953472-L₂)/1048576)-C.Qd)*C.Qb*4835703278458516698824704000000 ≤
      (Nat.pred (pp n w)*Nat.pred (pp n w))*((C.Qb-qhP ((c₁+R₁)/1048576))*C.Qd)) :
    weight a p/weight p q ≤ Real.exp (th n w) := by
  obtain ⟨f,t,_,_,kn,_,_⟩ := S
  obtain ⟨e₀,pj,pb⟩ := ratio_eq s
  have cp := f.pos kn
  have b₁ := (prior_box cp ⟨hL,hL'⟩ (rn_nn _)).2
  have j₁ := (next_box (U:=q-p) cp ⟨hR,le_rfl⟩ (rn_nn _)).2
  have k₁ := t.hi (c₁+R₁)
  rw [rn_add] at k₁
  have k₂ := t.hiB c₂ L₂ (by have := iv.l₂;have := f.n₂;omega)
  generalize qhP ((c₁+R₁)/1048576) = qr at *
  generalize qhB ((c₂+137438953472-L₂)/1048576) = qx at *
  have qB := f.hQb t
  have qD := f.hQd t
  have pB : (0:ℝ) < C.Qb := by exact_mod_cast f.pb
  have pD : (0:ℝ) < C.Qd := by exact_mod_cast f.pd
  have r₁ : ((C.Qb:ℝ)-qr)/C.Qb ≤ 1-ratioQ p q := by
    have h₁ : Q₀ (rn c₁+rn R₁)/Q₀ (rn c₁) ≤ (qr:ℝ)/C.Qb := by
      rw [←mul_div_mul_left (Q₀ (rn c₁+rn R₁)) _ t.pos.ne']
      exact div_le_div₀ (Nat.cast_nonneg _) k₁ pB qB
    have h₂ : ratioQ p q ≤ Q₀ (rn c₁+rn R₁)/Q₀ (rn c₁) := j₁
    rw [sub_div,div_self pB.ne']
    linarith only [h₁,h₂]
  have r₂ : priorRatio a p ≤ ((qx-C.Qd:ℕ):ℝ)/C.Qd := by
    refine b₁.trans ?_
    unfold priorRatio
    have h₁ : Q₀ (rn c₂-rn L₂)/Q₀ (rn c₂) ≤ (qx:ℝ)/C.Qd := by
      rw [←mul_div_mul_left (Q₀ (rn c₂-rn L₂)) _ t.pos.ne']
      exact div_le_div₀ (Nat.cast_nonneg _) k₂ pD qD
    refine le_trans ?_ (div_le_div_of_nonneg_right (sub_ge qx C.Qd) pD.le)
    rw [sub_div,sub_div,div_self pD.ne',div_self (Qp _).ne']
    exact sub_le_sub_right h₁ _
  have hX : (0:ℝ) < ((qx-C.Qd:ℕ):ℝ) := by
    have := pb.trans_le r₂
    rwa [lt_div_iff₀ pD,zero_mul] at this
  have hE : rh (Nat.pred (pp n w))*rh (Nat.pred (pp n w)) ≤ Real.exp (th n w) := by
    rw [←half_sq]
    exact mul_le_mul (pp_dn hn hw) (pp_dn hn hw) (rh_nn _) (Real.exp_pos _).le
  have h₄ : ((qx-C.Qd:ℕ):ℝ)*C.Qb ≤ (rh (Nat.pred (pp n w))*rh (Nat.pred (pp n w)))*(((C.Qb-qr:ℕ):ℝ)*C.Qd) := by
    have h : (((qx-C.Qd)*C.Qb*4835703278458516698824704000000:ℕ):ℝ) ≤ (((Nat.pred (pp n w)*Nat.pred (pp n w))*((C.Qb-qr)*C.Qd):ℕ):ℝ) := by exact_mod_cast hV
    have e : (rh (Nat.pred (pp n w))*rh (Nat.pred (pp n w)))*(((C.Qb-qr:ℕ):ℝ)*C.Qd) =
        (((Nat.pred (pp n w)*Nat.pred (pp n w))*((C.Qb-qr)*C.Qd):ℕ):ℝ)/4835703278458516698824704000000 := by
      unfold rh;push_cast;ring
    rw [e,le_div_iff₀ (by norm_num)]
    refine le_trans (le_of_eq ?_) h
    push_cast;ring
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_right hE (mul_nonneg (Nat.cast_nonneg (C.Qb-qr)) pD.le))
  have h₆ : 0 < ((C.Qb-qr:ℕ):ℝ) := by
    have h := (mul_pos hX pB).trans_le h₅
    exact (mul_pos_iff_of_pos_right pD).mp ((mul_pos_iff_of_pos_left (Real.exp_pos _)).mp h)
  have h₇ : qr < C.Qb := by
    have : 0 < C.Qb-qr := by exact_mod_cast h₆
    omega
  rw [Nat.cast_sub h₇.le] at h₅
  rw [e₀,div_le_iff₀ pj]
  refine r₂.trans (le_trans ?_ (mul_le_mul_of_nonneg_left r₁ (Real.exp_pos _).le))
  rw [div_le_iff₀ pD,mul_assoc,mul_comm (_/_) _,mul_div_assoc',←mul_div_assoc,le_div_iff₀ pB]
  refine h₅.trans (le_of_eq (by ring))
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
