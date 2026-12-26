/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17LoKer

@[expose] public section

/-! E.17, risk tables by an analytic mesh, lower side, step 6: the test of one row of lower prices. -/
open Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 2000

/-! ### Digits -/
theorem digit_gen {Q : ℕ} {T : ℕ → ℕ} (h₁ : ∀ q, T q < B96^426) (h₂ : ∀ q j, dig (T q) j ≤ 2^45) {N s : ℕ} {F : ℕ → ℕ} {w : ℕ → ℕ → ℕ} (hN : 0 < N) (hs : s+N ≤ 426)
    (hF : ∀ q, F q = ∑ i ∈ range N, w q i*B96^(N-1-i)) (hw : ∑ q ∈ range Q, ∑ i ∈ range N, w q i ≤ 2^48) :
    dig (∑ q ∈ range Q, T q*F q) (N-1+s) = ∑ q ∈ range Q, ∑ i ∈ range N, w q i*dig (T q) (i+s) := by
  have k := corr_all (b:=B96) (A:=2^45) Q (fun q j => dig (T q) j) w 426 N s hN hs (fun q j => h₂ q j)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hw) (by rw [B96_eq];norm_num))
  have e (q : ℕ) : T q = ∑ j ∈ range 426, dig (T q) j*B96^j := by
    have := digits_eq (b:=B96) (by rw [B96_eq];positivity) 426 (T q) (h₁ q)
    simp only [dig_eq]
    exact this
  have e₂ : ∑ q ∈ range Q, T q*F q = ∑ q ∈ range Q, (∑ j ∈ range 426, dig (T q) j*B96^j)*(∑ i ∈ range N, w q i*B96^(N-1-i)) :=
    sum_congr rfl fun q _ => by rw [hF q,←e q]
  rw [dig_eq,e₂]
  exact k

theorem tail_lt {b : ℕ} (d : ℕ → ℕ) : ∀ J : ℕ, (∀ i, i < J → d i < b) → ∑ i ∈ range J, d i*b^(J-1-i) < b^J
  | 0,_ => by simp
  | J+1,h => by
    have ih := tail_lt d J (fun i hi => h i (by omega))
    have e : ∑ i ∈ range (J+1), d i*b^(J+1-1-i) = b*∑ i ∈ range J, d i*b^(J-1-i)+d J := by
      rw [sum_range_succ,mul_sum]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        have := Finset.mem_range.mp hi
        rw [show J+1-1-i = J-1-i+1 by omega,pow_succ];ring
      simp
    rw [e]
    have h₁ := h J (by omega)
    have h₂ : b*(∑ i ∈ range J, d i*b^(J-1-i)+1) ≤ b*b^J := Nat.mul_le_mul_left b ih
    rw [pow_succ,mul_comm (b^J) b]
    linarith only [h₁,h₂]
/-- The last knots of a packed row are cut off. -/
theorem cut_row {w : ℕ → ℕ} {N J : ℕ} (hJ : J ≤ N) (hw : ∀ i, i < N → w i < B96) :
    Nat.shiftRight (∑ i ∈ range N, w i*B96^(N-1-i)) (Nat.mul 96 J) = ∑ i ∈ range (N-J), w i*B96^(N-J-1-i) := by
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le' hJ
  rw [Nat.add_sub_cancel]
  have e : ∑ i ∈ range (M+J), w i*B96^(M+J-1-i) = B96^J*∑ i ∈ range M, w i*B96^(M-1-i)+∑ i ∈ range J, w (M+i)*B96^(J-1-i) := by
    rw [sum_range_add,mul_sum]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [show M+J-1-i = J+(M-1-i) by omega,pow_add];ring
    refine sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [show M+J-1-(M+i) = J-1-i by omega]
  have t := tail_lt (b:=B96) (fun i => w (M+i)) J (fun i hi => hw _ (by omega))
  have s : Nat.shiftRight (∑ i ∈ range (M+J), w i*B96^(M+J-1-i)) (Nat.mul 96 J) = (∑ i ∈ range (M+J), w i*B96^(M+J-1-i))/B96^J := by
    rw [B96_eq,←pow_mul]
    exact Nat.shiftRight_eq_div_pow _ _
  have b₀ : 0 < B96^J := by rw [B96_eq];positivity
  rw [s,e,Nat.mul_add_div b₀,Nat.div_eq_of_lt t,add_zero]

/-! ### Prices -/
/-- Eight bits. -/
def g8 (G K : ℕ) : ℕ := Nat.land (Nat.shiftRight G (Nat.mul 8 K)) 255
theorem g8_le (G K : ℕ) : g8 G K ≤ 255 := Nat.and_le_right
/-- One price for one multiplier. -/
def tsL (A B C T g : ℕ) : Bool := Nat.ble (Nat.add (Nat.shiftLeft T 76) (Nat.mul 125 (Nat.add (Nat.mul (Nat.mul 512 g) B) (Nat.mul 65536 C))))
  (Nat.add (Nat.mul (Nat.mul 125 A) (Nat.mul g (Nat.sub 512 g))) (Bool.rec 0 340282366920938463463374607431768211456 (Nat.beq T 0)))
/-- The part of a price that depends on the column. -/
def cX (Cc Xh ex tp K : ℕ) : ℕ := Nat.add Cc (Nat.succ (Nat.shiftRight (Nat.mul Xh (atE ex (Nat.mul 2 (Nat.sub tp K)))) 100))
/-- One leaf, for the multipliers of the two pairs of columns. -/
def prL (X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ DA DB Cc Xh ex G tp i K s m N : ℕ) : Bool := also
  (tsL (dig (px X₀ X₁ X₂ X₃ K) (Nat.add DA (Nat.shiftRight K 2))) (dig (px Y₀ Y₁ Y₂ Y₃ K) (Nat.add DB (Nat.shiftRight K 2))) (cX Cc Xh ex tp K) (leafLo s m N i) (g8 G K))
  (tsL (dig (px X₀ X₁ X₂ X₃ K) (Nat.add DA (Nat.shiftRight K 2))) (dig (px Y₀ Y₁ Y₂ Y₃ K) (Nat.add DB (Nat.shiftRight K 2))) (cX Cc Xh ex tp K) (leafLo s m N i) (g8 G (Nat.pred K)))
def mix5 (L : ℕ → ℕ → ℕ) (r F₁ F₂ F₃ F₄ F₅ : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (L 1 r) F₁) (Nat.mul (L 2 r) F₂))
  (Nat.add (Nat.mul (L 3 r) F₃) (Nat.mul (L 4 r) F₄))) (Nat.mul (L 5 r) F₅)
theorem mix5_eq (L : ℕ → ℕ → ℕ) (r : ℕ) (F : ℕ → ℕ) : mix5 L r (F 1) (F 2) (F 3) (F 4) (F 5) = ∑ q ∈ range 5, L (q+1) r*F (q+1) := by
  simp only [sum_range_succ,sum_range_zero]
  change L 1 r*F 1+L 2 r*F 2+(L 3 r*F 3+L 4 r*F 4)+L 5 r*F 5 = _
  ring
/-- All prices of the columns `lo ≤ K ≤ tp`. -/
def finL (L : ℕ → ℕ → ℕ) (DA DB J Cc Xh ex G : ℕ) (t : RT) (i lo tp F₀ F₁ F₂ F₃ F₄ F₅ S : ℕ) : Bool :=
  also (Nat.ble S 281474976710656) (
    force (Nat.shiftRight F₀ (Nat.mul 96 J)) fun H =>
    force (Nat.mul (L 0 0) H) fun X₀ => force (Nat.mul (L 0 1) H) fun X₁ => force (Nat.mul (L 0 2) H) fun X₂ => force (Nat.mul (L 0 3) H) fun X₃ =>
    force (mix5 L 0 F₁ F₂ F₃ F₄ F₅) fun Y₀ => force (mix5 L 1 F₁ F₂ F₃ F₄ F₅) fun Y₁ =>
    force (mix5 L 2 F₁ F₂ F₃ F₄ F₅) fun Y₂ => force (mix5 L 3 F₁ F₂ F₃ F₄ F₅) fun Y₃ =>
    tw lo (Nat.succ tp) (prL X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ DA DB Cc Xh ex G tp i) t 0 320)

theorem dLo_nat (T : ℕ) : (dLo T:ℝ)*2^76 = T*2^76-(Bool.rec 0 340282366920938463463374607431768211456 (Nat.beq T 0):ℕ) := by
  cases T with
  | zero =>
    change (((-4503599627370496:ℤ)):ℝ)*2^76 = ((0:ℕ):ℝ)*2^76-((340282366920938463463374607431768211456:ℕ):ℝ)
    norm_num
  | succ T =>
    have h₁ : dLo (T+1) = Int.ofNat (T+1) := by
      unfold dLo
      rw [Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.zero_le T))]
      rfl
    have h₂ : Nat.beq (T+1) 0 = false := rfl
    rw [h₁,h₂]
    change _ = _-((0:ℕ):ℝ)
    rw [Nat.cast_zero,sub_zero]
    simp

theorem tsL_ok {A B C T g : ℕ} {a b c : ℝ} (hg : g ≤ 255) (h : tsL A B C T g = true) (hA : (A:ℝ) ≤ a*2^84) (hB : b*2^84 ≤ B) (hC : c*2^84 ≤ C) :
    (dLo T:ℝ)/2097152000 ≤ (2*((g:ℝ)/256)-((g:ℝ)/256)^2)*a-2*((g:ℝ)/256)*b-c := by
  have h := le_of_ble h
  have d := dLo_nat T
  generalize (Bool.rec (motive := fun _ => ℕ) 0 340282366920938463463374607431768211456 (Nat.beq T 0) : ℕ) = z at h d
  have h : ((_:ℕ):ℝ) ≤ _ := Nat.cast_le.mpr h
  rw [Nat.add_eq,Nat.cast_add,shl_eq,Nat.add_eq] at h
  simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show g ≤ 512 by omega)] at h
  push_cast at h
  have g₀ : (0:ℝ) ≤ g := Nat.cast_nonneg g
  have g₁ : (g:ℝ) ≤ 255 := by exact_mod_cast hg
  have h₁ := mul_le_mul_of_nonneg_left hA (show 0 ≤ (g:ℝ)*(512-g) by nlinarith only [g₀,g₁])
  have h₂ := mul_le_mul_of_nonneg_left hB (show 0 ≤ 512*(g:ℝ) by positivity)
  rw [div_le_iff₀ (by norm_num)]
  refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 2^76 by positivity)
  rw [d]
  norm_num at h h₁ h₂ hC ⊢
  linarith only [h,h₁,h₂,hC]

theorem cX_ok {Cc Xh ex tp K : ℕ} {y e : ℝ} (hE : EOK ex) (h₁ : K ≤ tp) (h₂ : tp ≤ 320) (hX : XL tp y*2^84 ≤ Xh) (y₀ : 0 ≤ y) (hc : e*2^84 ≤ Cc) :
    (XL K y+e)*2^84 ≤ cX Cc Xh ex tp K := by
  have a := (hE (2*(tp-K)) (by omega)).1
  have X₀ : 0 ≤ XL tp y := by unfold XL;positivity
  have m := mul_le_mul hX a (by positivity) (Nat.cast_nonneg _)
  have q : XL K y = XL tp y*Real.exp (-(((2*(tp-K):ℕ):ℝ)/10)) := by
    unfold XL
    rw [mul_assoc (0.1996*y),←Real.exp_add,Nat.cast_mul,Nat.cast_sub h₁]
    congr 2
    push_cast;ring
  have s : XL K y*2^84 ≤ (Nat.succ (Nat.shiftRight (Nat.mul Xh (atE ex (Nat.mul 2 (Nat.sub tp K)))) 100):ℕ) := by
    refine succ_shr ?_
    rw [Nat.mul_eq,Nat.cast_mul,q]
    refine le_trans (le_of_eq ?_) m
    ring
  unfold cX
  rw [Nat.add_eq,Nat.cast_add]
  linarith only [s,hc]

/-- First knot apart, counted 19 times in the upper weights. -/
def fstL (zc g₁ g₂ g₃ E de f h₁ h₂ hL c₃ c₄ e₁ e₂ e₃ e₄ e₅ e₆ : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (n P R p q e r a b : ℕ) : Bool :=
  lpL zc g₁ g₂ g₃ E de f h₁ h₂ hL c₃ c₄ e₁ e₂ e₃ e₄ e₅ e₆ k n (up P R) (up R e₃) (dn p q) (dn q e₆) (up e e₁) (up r e₂) (up a e₄) (up b e₅)
      (Nat.shiftRight p 40)
      (kw 10007 100 (Nat.mul 19 P) (kS g₁ g₂ g₃ E de (Nat.succ n) e r a b))
      (kw 10002 100 (Nat.mul 19 P) (kE zc f r))
      (kw c₃ 104 (Nat.mul 19 P) (kH h₁ h₂ hL r e))
      (kw c₄ 104 (Nat.mul 19 P) (kH h₁ h₂ hL r e))
      (kw 10002 100 (Nat.mul 19 P) (kZ zc r))
      (six 0 (Nat.shiftRight p 40)
        (kw 10007 100 (Nat.mul 19 P) (kS g₁ g₂ g₃ E de (Nat.succ n) e r a b))
        (kw 10002 100 (Nat.mul 19 P) (kE zc f r))
        (kw c₃ 104 (Nat.mul 19 P) (kH h₁ h₂ hL r e))
        (kw c₄ 104 (Nat.mul 19 P) (kH h₁ h₂ hL r e))
        (kw 10002 100 (Nat.mul 19 P) (kZ zc r)))
def CL.fst (o : CL) := fstL o.zc o.g₁ o.g₂ o.g₃ o.E o.de o.f o.h₁ o.h₂ o.hL o.c₃ o.c₄ o.e₁ o.e₂ o.e₃ o.e₄ o.e₅ o.e₆
theorem CL.fst_eq (o : CL) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (n P R p q e r a b : ℕ) :
    o.fst k n P R p q e r a b = o.go k n (up P R) (up R o.e₃) (dn p q) (dn q o.e₆) (up e o.e₁) (up r o.e₂) (up a o.e₄) (up b o.e₅) (o.w (n+1) (19*P) p e r a b)
      (six 0 (o.w (n+1) (19*P) p e r a b 0) (o.w (n+1) (19*P) p e r a b 1) (o.w (n+1) (19*P) p e r a b 2) (o.w (n+1) (19*P) p e r a b 3) (o.w (n+1) (19*P) p e r a b 4) (o.w (n+1) (19*P) p e r a b 5)) := rfl

theorem fstL_ok {o : CL} {p : Par} {y : ℝ} {z N : ℕ} (hy : 4.2 ≤ y) (h : o.Ok p y z N) (hp : p.Ok) {k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (hN : 2 ≤ N)
    {P R p' q e r a b : ℕ} (s : SL p y (-z) P R p' q e r a b) (H : o.fst k (N-2) P R p' q e r a b = true) :
    ∃ w : ℕ → ℕ → ℕ, (∀ v i, i < N → Bd v ((if v = 0 then 1 else mu N i)*p.OL y (-z+i) v*2^40) (w v i)) ∧
      ∃ F : ℕ → ℕ, (∀ v, F v = ∑ i ∈ range N, w v i*B96^(N-1-i)) ∧
      k (F 0) (F 1) (F 2) (F 3) (F 4) (F 5) (∑ v ∈ range 6, ∑ i ∈ range N, w v i) = true := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Nat.add_sub_cancel,CL.fst_eq,six_eq,zero_add] at H
  have hj : (((-z:ℤ)):ℝ) = ((N+2:ℕ):ℝ)-1-z-((N+1:ℕ):ℝ) := by push_cast;ring
  obtain ⟨w,hw,F,hF,hk⟩ := goL_ok hy h hp N _ _ (s.next hp hy h) (by push_cast;ring) H
  refine ⟨fun v i => Nat.casesOn i (o.w (N+1) (19*P) p' e r a b v) (fun i => w v i),fun v i hi => ?_,F,fun v => ?_,?_⟩
  · cases i with
    | zero =>
      rw [mu,if_pos (rfl : 0 = 0),Nat.cast_zero,add_zero]
      exact weightsL_ok hy h hp s hj (by norm_num) (by push_cast;ring) v
    | succ i =>
      have := hw v i (by omega)
      have e : (-z:ℤ)+1+(i:ℤ) = -z+((i+1:ℕ):ℤ) := by push_cast;ring
      have e' : mu (N+2) (i+1) = if i = N then 31 else 1 := by
        unfold mu
        rw [if_neg (Nat.succ_ne_zero i)]
        congr 1
        exact propext (by omega)
      rw [e] at this
      rw [e']
      exact this
  · rw [hF v,sum_range_succ' _ (N+1)]
    simp only [Nat.sub_zero]
    change _ = _+o.w (N+1) (19*P) p' e r a b v*B96^(N+1)
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    congr 2
    omega
  have e : ∑ v ∈ range 6, ∑ i ∈ range (N+2), (Nat.casesOn i (o.w (N+1) (19*P) p' e r a b v) (fun i => w v i):ℕ) =
      ∑ v ∈ range 6, o.w (N+1) (19*P) p' e r a b v+∑ v ∈ range 6, ∑ i ∈ range (N+1), w v i := by
    rw [←sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_range_succ' _ (N+1)]
    exact add_comm _ _
  rw [e]
  exact hk

/-- The prices of a row are below the row values, for the multipliers of both pairs. -/
theorem pricesL_ok {o : CL} {p : Par} {y : ℝ} {z N J lo tp i Cc Xh ex G : ℕ} {L : ℕ → ℕ → ℕ} {t : RT} (hy : 4.2 ≤ y) (h : o.Ok p y z N) (hp : p.Ok) (hN : 2 ≤ N)
    (hJ : J < N) (hL : Lit L) (hE : EOK ex) {P R p' q e r a b : ℕ} (s : SL p y (-z) P R p' q e r a b) (hz : z ≤ 210) (hM : tp/4+210-z+N ≤ 426)
    (h1 : 1 ≤ i) (hs : sgl t 0 320 = true) (h3 : tp < 320)
    (hC : (farL y+5e-10)*2^84 ≤ Cc) (hX : XL tp y*2^84 ≤ Xh)
    (H : o.fst (finL L (N-J-1+(210-z)) (N-1+(210-z)) J Cc Xh ex G t i lo tp) (N-2) P R p' q e r a b = true) :
    ∀ K, lo ≤ K → K ≤ tp → (dLo (t.at leafLo K i):ℝ)/2097152000 ≤ p.V (Dl L) z N (N-J) ((g8 G K:ℝ)/256) K y ∧
      (dLo (t.at leafLo K i):ℝ)/2097152000 ≤ p.V (Dl L) z N (N-J) ((g8 G (Nat.pred K):ℝ)/256) K y := by
  have y₀ : 0 ≤ y := by linarith only [hy]
  obtain ⟨w,hw,F,hF,hk⟩ := fstL_ok hy h hp hN s H
  unfold finL at hk
  simp only [force_eq] at hk
  obtain ⟨hS,hk⟩ := also_true hk
  have hS : ∑ v ∈ range 6, ∑ i ∈ range N, w v i ≤ 2^48 := (le_of_ble hS).trans (by norm_num)
  have hS₀ : ∑ i ∈ range N, w 0 i ≤ 2^48 := (single_le_sum (f:=fun v => ∑ i ∈ range N, w v i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show 0 < 6 by norm_num))).trans hS
  have hS₅ : ∑ v ∈ range 5, ∑ i ∈ range N, w (v+1) i ≤ 2^48 := by
    rw [sum_range_succ'] at hS
    exact (Nat.le_add_right _ _).trans hS
  have hw₀ (i : ℕ) (hi : i < N) : w 0 i < B96 := by
    refine lt_of_le_of_lt ((single_le_sum (f:=fun i => w 0 i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)).trans hS₀) ?_
    rw [B96_eq];norm_num
  have cF := cut_row (w:=w 0) hJ.le hw₀
  rw [←hF 0] at cF
  intro K h₁ h₂
  have h₂' : K/4 ≤ tp/4 := Nat.div_le_div_right h₂
  refine tw_ok (P:=fun K x => K ≤ tp → (dLo x:ℝ)/2097152000 ≤ p.V (Dl L) z N (N-J) ((g8 G K:ℝ)/256) K y ∧
      (dLo x:ℝ)/2097152000 ≤ p.V (Dl L) z N (N-J) ((g8 G (Nat.pred K):ℝ)/256) K y) leafLo i (lo0 h1) ?_ hs hk K (Nat.zero_le K) (by omega) h₁ (by omega) h₂
  intro K s m M k₁ _ hh k₂
  have k₃ : K/4 ≤ tp/4 := Nat.div_le_div_right k₂
  unfold prL at hh
  rw [px_eq (fun r => Nat.mul (L 0 r) (Nat.shiftRight (F 0) (Nat.mul 96 J))),px_eq (fun r => mix5 L r (F 1) (F 2) (F 3) (F 4) (F 5)),shr2,mix5_eq,
    show Nat.mul (L 0 (K%4)) (Nat.shiftRight (F 0) (Nat.mul 96 J)) = L 0 (K%4)*Nat.shiftRight (F 0) (Nat.mul 96 J) from rfl,cF] at hh
  have dB := digit_gen (Q:=5) (T:=fun q => L (q+1) (K%4)) (N:=N) (s:=210-z+K/4) (F:=fun q => F (q+1)) (w:=fun q => w (q+1)) (fun q => hL.size _ _) (fun q j => hL.le _ _ _)
    (by omega) (by omega) (fun q => hF (q+1)) hS₅
  have dA := digit_gen (Q:=1) (T:=fun _ => L 0 (K%4)) (N:=N-J) (s:=210-z+K/4) (F:=fun _ => ∑ i ∈ range (N-J), w 0 i*B96^(N-J-1-i)) (w:=fun _ => w 0) (fun q => hL.size _ _) (fun q j => hL.le _ _ _)
    (by omega) (by omega) (fun q => rfl) (by
      rw [sum_range_one]
      exact (sum_le_sum_of_subset (range_mono (Nat.sub_le N J))).trans hS₀)
  rw [sum_range_one,sum_range_one] at dA
  have ea : Nat.add (N-J-1+(210-z)) (K/4) = N-J-1+(210-z+K/4) := by rw [Nat.add_eq];ring
  have eb : Nat.add (N-1+(210-z)) (K/4) = N-1+(210-z+K/4) := by rw [Nat.add_eq];ring
  rw [ea,eb,dA,dB] at hh
  obtain ⟨t₁,t₂⟩ := also_true hh
  have ed (q i : ℕ) : Dl L q (K+840-4*z+4*i) = dig (L q (K%4)) (i+(210-z+K/4)) := by
    unfold Dl
    congr 2 <;> omega
  have hA : ((∑ i ∈ range (N-J), w 0 i*dig (L 0 (K%4)) (i+(210-z+K/4)):ℕ):ℝ) ≤ AS (Dl L) z (N-J) (K+840-4*z) y*2^84 := by
    unfold AS
    rw [Nat.cast_sum,sum_mul]
    refine sum_le_sum fun i hi => ?_
    have := hw 0 i (by have := Finset.mem_range.mp hi;omega)
    rw [Bd,if_pos rfl,if_pos rfl] at this
    unfold dg
    rw [ed,Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    simp only [Par.OL];ring
  have hB : p.BS (Dl L) z N (K+840-4*z) y*2^84 ≤ ((∑ q ∈ range 5, ∑ i ∈ range N, w (q+1) i*dig (L (q+1) (K%4)) (i+(210-z+K/4)):ℕ):ℝ) := by
    have e : p.BS (Dl L) z N (K+840-4*z) y = ∑ i ∈ range N, mu N i*p.QL (Dl L) y (-z+i) (K+840-4*z+4*i) := by
      rw [mu_sum hN]
      unfold Par.BS
      simp only [Nat.cast_zero,add_zero,mul_zero]
    rw [e,sum_comm,Nat.cast_sum,sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [Par.QL_eq,mul_sum,sum_mul,Nat.cast_sum]
    refine sum_le_sum fun q _ => ?_
    have := hw (q+1) i (Finset.mem_range.mp hi)
    rw [Bd,if_neg (Nat.succ_ne_zero q),if_neg (Nat.succ_ne_zero q)] at this
    unfold dg
    rw [ed,Nat.cast_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _))
    ring
  have hC' := cX_ok (y:=y) (e:=farL y+5e-10) hE k₂ h3.le hX y₀ hC
  have e (g : ℝ) : p.V (Dl L) z N (N-J) g K y = (2*g-g^2)*AS (Dl L) z (N-J) (K+840-4*z) y-2*g*p.BS (Dl L) z N (K+840-4*z) y-(XL K y+(farL y+5e-10)) := by
    unfold Par.V;ring
  rw [e,e]
  exact ⟨tsL_ok (g8_le _ _) t₁ hA hB hC',tsL_ok (g8_le _ _) t₂ hA hB hC'⟩

/-! ### Constants of a row -/
def dL (e a d : ℕ) : ℕ := Nat.div (Nat.mul e a) d
theorem dL_ok {Y V : ℝ} {e a d : ℕ} (hd : 0 < d) (h : (e:ℝ) ≤ Y*2^160) (hV : V*d = Y*2^160*a) : (dL e a d:ℝ) ≤ V := by
  have h₁ := div_lo (Nat.mul e a) d
  have d₀ : (0:ℝ) < d := Nat.cast_pos.mpr hd
  unfold dL
  refine h₁.trans ?_
  rw [div_le_iff₀ d₀,hV,Nat.mul_eq,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

variable {kn C₀ C₁ kk ke lq m z N lo tp i : ℕ}
/-- All constants of a row, then the pass. `iT` is the row of the prices. -/
def rowLo (L : ℕ → ℕ → ℕ) (ex : ℕ) (t : RT) (kn C₀ C₁ kk ke lq z N J G lo tp iT i : ℕ) : Bool :=
  force (dc kn (Nat.mul 370147328 i) 10000) fun g₁ =>
  force (dc kn (Nat.mul 36700160 i) 1000) fun g₂ =>
  force (dc kn 1850736640 1000) fun g₃ =>
  force (Nat.div (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul 400 i) (Nat.mul i i)) 20000) (Nat.mul 8000 (Nat.sub N (Nat.succ z)))) (Nat.mul 1048576 kn)) 10000) fun E =>
  force (dc kn 8388608 10) fun de =>
  force (dc kn 68157440 100) fun f =>
  force (dc (exHi i 0 200) (Nat.mul 1765 kn) (Nat.mul 1000 P140)) fun h₁ =>
  force (dc (exHi 0 i 200) (Nat.mul 65 kn) (Nat.mul 100 P140)) fun h₂ =>
  force (Nat.mul 2097152 kn) fun hL =>
  force (dc (exHi 20 0 i) 1 S100) fun e₁ =>
  force (dc (exHi 0 20 i) 1 S100) fun e₂ =>
  force (dc (exHi 0 1600 (Nat.mul i i)) 1 S100) fun e₃ =>
  force (dc (exHi (Nat.mul 10 kk) 0 i) 1 S100) fun e₄ =>
  force (dc (exHi 0 (Nat.mul 10 ke) i) 1 S100) fun e₅ =>
  force (dL (exLo 0 1600 (Nat.mul i i)) 1 S100) fun e₆ =>
  force (dc (exHi (Nat.mul 16000 (Nat.mul z (Nat.mul i i))) (Nat.add (Nat.mul (Nat.mul i i) (Nat.mul i i)) (Nat.mul 64000000 (Nat.mul z z))) (Nat.mul 80000 (Nat.mul i i)))
    1595772 120892581961462917470617600000000000) fun P =>
  force (dc (exHi (Nat.mul 8000 z) (Nat.add (Nat.mul i i) 4000) (Nat.mul 5 (Nat.mul i i))) 1 S100) fun R =>
  force (dL (exLo (Nat.mul 16000 (Nat.mul z (Nat.mul i i))) (Nat.add (Nat.mul (Nat.mul i i) (Nat.mul i i)) (Nat.mul 64000000 (Nat.mul z z))) (Nat.mul 80000 (Nat.mul i i)))
    (Nat.mul 159557650784 i) 120892581961462917470617600000000000000) fun p =>
  force (dL (exLo (Nat.mul 8000 z) (Nat.add (Nat.mul i i) 4000) (Nat.mul 5 (Nat.mul i i))) 1 S100) fun q =>
  force (dc (exHi (Nat.mul i i) (Nat.mul 8000 z) (Nat.mul 400 i)) 1 S100) fun e =>
  force (dc (exHi (Nat.mul 8000 z) (Nat.mul i i) (Nat.mul 400 i)) 1 S100) fun r =>
  force (dc (exHi 0 (Nat.mul (Nat.add (Nat.mul i i) (Nat.mul 8000 z)) kk) (Nat.mul 800 i)) (Nat.mul kn C₀) V160) fun a =>
  force (dc (exHi (Nat.mul (Nat.add (Nat.mul i i) (Nat.mul 8000 z)) ke) 0 (Nat.mul 800 i)) (Nat.mul kn C₁) (Nat.mul 1024 V160)) fun b =>
  force (Nat.add 9671406556917034 (dc (exHi 2100 (Nat.mul 5 i) 100) 67 7555786372591432341913600000000)) fun Cc =>
  force (dc (exHi (Nat.mul 2000 tp) (Nat.add 320000 (Nat.mul i i)) 10000) (Nat.mul 1996 i) 75557863725914323419136000000) fun Xh =>
  fstL 36317027395115680 g₁ g₂ g₃ E de f h₁ h₂ hL (Nat.mul 10002 (Nat.sub 16 lq)) (Nat.mul 10002 lq) e₁ e₂ e₃ e₄ e₅ e₆
    (finL L (Nat.add (Nat.pred (Nat.sub N J)) (Nat.sub 210 z)) (Nat.add (Nat.pred N) (Nat.sub 210 z)) J Cc Xh ex G t iT lo tp) (Nat.sub N 2) P R p q e r a b

def cl (kn kk ke lq z N i : ℕ) : CL := ⟨36317027395115680,dc kn (Nat.mul 370147328 i) 10000,dc kn (Nat.mul 36700160 i) 1000,dc kn 1850736640 1000,
  Nat.div (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul 400 i) (Nat.mul i i)) 20000) (Nat.mul 8000 (Nat.sub N (Nat.succ z)))) (Nat.mul 1048576 kn)) 10000,
  dc kn 8388608 10,dc kn 68157440 100,dc (exHi i 0 200) (Nat.mul 1765 kn) (Nat.mul 1000 P140),dc (exHi 0 i 200) (Nat.mul 65 kn) (Nat.mul 100 P140),Nat.mul 2097152 kn,
  Nat.mul 10002 (Nat.sub 16 lq),Nat.mul 10002 lq,dc (exHi 20 0 i) 1 S100,dc (exHi 0 20 i) 1 S100,dc (exHi 0 1600 (Nat.mul i i)) 1 S100,
  dc (exHi (Nat.mul 10 kk) 0 i) 1 S100,dc (exHi 0 (Nat.mul 10 ke) i) 1 S100,dL (exLo 0 1600 (Nat.mul i i)) 1 S100⟩

theorem exl_one {a b q : ℕ} (hq : 0 < q) (hp : b ≤ 1000*q+a) : (dL (exLo a b q) 1 S100:ℝ) ≤ Real.exp (((a:ℝ)-b)/q)*2^60 :=
  dL_ok S_pos (exLo_ok hq hp) (by rw [S100_eq];push_cast;ring)

theorem cl_ok (h : PR kn C₀ C₁ kk ke lq m) (hi : 420 ≤ i) (hi' : i ≤ 1210) (hz : z+1 ≤ N) : (cl kn kk ke lq z N i).Ok (pz kn C₀ C₁ kk ke lq m) ((i:ℝ)/100) z N := by
  have i₀ : 0 < i := by omega
  have i₁ : (0:ℝ) < i := by exact_mod_cast i₀
  have p₁ : 0 < P140 := by unfold P140;norm_num
  have r₁ : (P140:ℝ) = 2^140 := by unfold P140;norm_num
  have a₃ := h.lq
  have l₁ : ((16-lq:ℕ):ℝ) = 16-lq := by rw [Nat.cast_sub a₃];rfl
  have kk' := h.kk
  have ke' := h.ke
  unfold pz
  constructor <;> dsimp only [cl]
  · norm_num
  · refine dc_one (by norm_num) ?_
    simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring
  · refine dc_one (by norm_num) ?_
    simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring
  · exact dc_one (by norm_num) (by push_cast;ring)
  · refine (div_lo _ _).trans (le_of_eq ?_)
    have : ((Nat.sub N (Nat.succ z):ℕ):ℝ) = N-(z+1) := by rw [show Nat.sub N (Nat.succ z) = N-(z+1) from rfl,Nat.cast_sub hz];push_cast;ring
    simp only [Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add,this];push_cast;ring
  · exact dc_one (by norm_num) (by push_cast;ring)
  · exact dc_one (by norm_num) (by push_cast;ring)
  · refine dc_ok (Nat.mul_pos (by norm_num) p₁) (ex_at (x:=(i:ℝ)/100/2) (by norm_num) (by omega) (by push_cast;ring)) ?_
    simp only [Nat.mul_eq,Nat.cast_mul,r₁];push_cast;ring
  · refine dc_ok (Nat.mul_pos (by norm_num) p₁) (ex_at (x:=-((i:ℝ)/100/2)) (by norm_num) (by omega) (by push_cast;ring)) ?_
    simp only [Nat.mul_eq,Nat.cast_mul,r₁];push_cast;ring
  · refine le_of_eq ?_
    simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring
  · refine le_of_eq ?_
    simp only [Nat.mul_eq,Nat.sub_eq,Nat.cast_mul,l₁];push_cast;ring
  · refine le_of_eq ?_
    simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring
  · refine le_trans (le_of_eq ?_) (ex_one i₀ (by omega))
    congr 2;push_cast;field_simp;norm_num
  · refine le_trans (le_of_eq ?_) (ex_one i₀ (by omega))
    congr 2;push_cast;field_simp;norm_num
  · refine le_trans (le_of_eq ?_) (ex_one (Nat.mul_pos i₀ i₀) (Nat.zero_le _))
    congr 2;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)
  · refine le_trans (le_of_eq ?_) (ex_one i₀ (by simp only [Nat.mul_eq];omega))
    congr 2;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)
  · refine le_trans (le_of_eq ?_) (ex_one i₀ (Nat.zero_le _))
    congr 2;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)
  refine (exl_one (Nat.mul_pos i₀ i₀) (show 1600 ≤ 1000*(i*i)+0 by nlinarith only [hi])).trans (le_of_eq ?_)
  congr 2;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)

theorem sl_ok (h : PR kn C₀ C₁ kk ke lq m) (hi : 420 ≤ i) (hi' : i ≤ 1210) (hz : z ≤ 100) : SL (pz kn C₀ C₁ kk ke lq m) ((i:ℝ)/100) (-z)
    (dc (exHi (Nat.mul 16000 (Nat.mul z (Nat.mul i i))) (Nat.add (Nat.mul (Nat.mul i i) (Nat.mul i i)) (Nat.mul 64000000 (Nat.mul z z))) (Nat.mul 80000 (Nat.mul i i)))
      1595772 120892581961462917470617600000000000)
    (dc (exHi (Nat.mul 8000 z) (Nat.add (Nat.mul i i) 4000) (Nat.mul 5 (Nat.mul i i))) 1 S100)
    (dL (exLo (Nat.mul 16000 (Nat.mul z (Nat.mul i i))) (Nat.add (Nat.mul (Nat.mul i i) (Nat.mul i i)) (Nat.mul 64000000 (Nat.mul z z))) (Nat.mul 80000 (Nat.mul i i)))
      (Nat.mul 159557650784 i) 120892581961462917470617600000000000000)
    (dL (exLo (Nat.mul 8000 z) (Nat.add (Nat.mul i i) 4000) (Nat.mul 5 (Nat.mul i i))) 1 S100)
    (dc (exHi (Nat.mul i i) (Nat.mul 8000 z) (Nat.mul 400 i)) 1 S100)
    (dc (exHi (Nat.mul 8000 z) (Nat.mul i i) (Nat.mul 400 i)) 1 S100)
    (dc (exHi 0 (Nat.mul (Nat.add (Nat.mul i i) (Nat.mul 8000 z)) kk) (Nat.mul 800 i)) (Nat.mul kn C₀) V160)
    (dc (exHi (Nat.mul (Nat.add (Nat.mul i i) (Nat.mul 8000 z)) ke) 0 (Nat.mul 800 i)) (Nat.mul kn C₁) (Nat.mul 1024 V160)) := by
  have i₀ : 0 < i := by omega
  have i₁ : (0:ℝ) < i := by exact_mod_cast i₀
  have v₀ : 0 < V160 := by unfold V160;norm_num
  have hx : kx ((i:ℝ)/100) (-z) = ((i:ℝ)^2-8000*z)/(200*i) := by unfold kx;push_cast;field_simp;(try ring)
  have k₁ := h.kk
  have k₂ := h.ke
  have z₃ : i*i ≤ i*1210 := Nat.mul_le_mul_left i hi'
  have z₄ : 420*i ≤ i*i := Nat.mul_le_mul_right i hi
  have e' : (((Nat.mul 16000 (Nat.mul z (Nat.mul i i)):ℕ):ℝ)-(Nat.add (Nat.mul (Nat.mul i i) (Nat.mul i i)) (Nat.mul 64000000 (Nat.mul z z)):ℕ))/(Nat.mul 80000 (Nat.mul i i):ℕ) =
      -((((i:ℝ)^2-8000*z)/(200*i))^2/2) := by
    simp only [Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add];push_cast;field_simp;(try ring)
  have q₀ : 0 < Nat.mul 80000 (Nat.mul i i) := Nat.mul_pos (by norm_num) (Nat.mul_pos i₀ i₀)
  constructor
  · unfold nd
    rw [hx]
    have e := exHi_ok (a:=Nat.mul 16000 (Nat.mul z (Nat.mul i i))) (b:=Nat.add (Nat.mul (Nat.mul i i) (Nat.mul i i)) (Nat.mul 64000000 (Nat.mul z z))) q₀ (by
        have := Nat.mul_le_mul_right (i*i) hz
        simp only [Nat.mul_eq,Nat.add_eq];omega)
    rw [e'] at e
    have r := mul_le_mul_of_nonneg_right root_range.2 (Real.exp_pos (-((((i:ℝ)^2-8000*z)/(200*i))^2/2))).le
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r (show (0:ℝ) ≤ 0.4 by norm_num)) (by positivity)) ?_
    exact dc_ok (by norm_num) e (by push_cast;ring)
  · rw [hx]
    refine le_trans (le_of_eq ?_) (ex_one (Nat.mul_pos (by norm_num) (Nat.mul_pos i₀ i₀)) (by simp only [Nat.mul_eq,Nat.add_eq];nlinarith only [hz,hi]))
    congr 2;simp only [Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add];push_cast;field_simp;(try ring)
  · unfold nd
    rw [hx]
    have e := exLo_ok (a:=Nat.mul 16000 (Nat.mul z (Nat.mul i i))) (b:=Nat.add (Nat.mul (Nat.mul i i) (Nat.mul i i)) (Nat.mul 64000000 (Nat.mul z z))) q₀ (by
        have h₁ := Nat.mul_le_mul hz hz
        have h₂ := Nat.mul_le_mul hi hi
        have h₃ := Nat.mul_le_mul_right (i*i) (Nat.mul_le_mul hi' hi')
        simp only [Nat.mul_eq,Nat.add_eq];nlinarith only [h₁,h₂,h₃])
    rw [e'] at e
    have r := mul_le_mul_of_nonneg_right root_range.1 (Real.exp_pos (-((((i:ℝ)^2-8000*z)/(200*i))^2/2))).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r (show (0:ℝ) ≤ 0.4 by norm_num))
      (show 0 ≤ (i:ℝ)/100 by positivity)) (show (0:ℝ) ≤ 0.99988 by norm_num)) (by positivity))
    refine dL_ok (by norm_num) e ?_
    simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring
  · rw [hx]
    refine (exl_one (Nat.mul_pos (by norm_num) (Nat.mul_pos i₀ i₀)) (by simp only [Nat.mul_eq,Nat.add_eq];nlinarith only [hz,hi])).trans (le_of_eq ?_)
    congr 2;simp only [Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add];push_cast;field_simp;(try ring)
  · rw [hx]
    refine le_trans (le_of_eq ?_) (ex_one (Nat.mul_pos (by norm_num) i₀) (by simp only [Nat.mul_eq];omega))
    congr 2;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)
  · rw [hx]
    refine le_trans (le_of_eq ?_) (ex_one (Nat.mul_pos (by norm_num) i₀) (by simp only [Nat.mul_eq];omega))
    congr 2;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;field_simp;(try ring)
  · rw [hx]
    refine dc_ok v₀ (ex_at (Nat.mul_pos (by norm_num) i₀) (Nat.zero_le _)
      (show _ = -(pz kn C₀ C₁ kk ke lq m).k₀*((i:ℝ)/100-((i:ℝ)^2-8000*z)/(200*i)) from ?_)) ?_
    · unfold pz;simp only [Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add];push_cast;field_simp;(try ring)
    rw [V160_eq];unfold pz;simp only [Nat.mul_eq,Nat.cast_mul];ring
  rw [hx]
  refine dc_ok (Nat.mul_pos (by norm_num) v₀) (ex_at (Nat.mul_pos (by norm_num) i₀) (by
      have h₁ : (i*i+8000*z)*ke ≤ (i*1210+8000*100)*12 := Nat.mul_le_mul (by omega) k₂
      simp only [Nat.mul_eq,Nat.add_eq];omega)
    (show _ = (pz kn C₀ C₁ kk ke lq m).κ*((i:ℝ)/100-((i:ℝ)^2-8000*z)/(200*i)) from ?_)) ?_
  · unfold pz;simp only [Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add];push_cast;field_simp;(try ring)
  rw [show ((Nat.mul 1024 V160:ℕ):ℝ) = 1024*2^160 by rw [Nat.mul_eq,Nat.cast_mul,V160_eq];norm_num];unfold pz;simp only [Nat.mul_eq,Nat.cast_mul];ring

theorem rowLo_ok {L : ℕ → ℕ → ℕ} {t : RT} {ex J G iT : ℕ} (h : PR kn C₀ C₁ kk ke lq m) (hL : Lit L) (hE : EOK ex) (hi₀ : 420 ≤ i) (hi' : i ≤ 1210) (hz : z ≤ 100) (hN : 2 ≤ N)
    (hz₁ : z+1 ≤ N) (hJ : J < N) (hM : tp/4+210-z+N ≤ 426) (h1 : 1 ≤ iT) (hs : sgl t 0 320 = true) (h3 : tp < 320)
    (H : rowLo L ex t kn C₀ C₁ kk ke lq z N J G lo tp iT i = true) :
    ∀ K, lo ≤ K → K ≤ tp → (dLo (t.at leafLo K iT):ℝ)/2097152000 ≤ (pz kn C₀ C₁ kk ke lq m).V (Dl L) z N (N-J) ((g8 G K:ℝ)/256) K ((i:ℝ)/100) ∧
      (dLo (t.at leafLo K iT):ℝ)/2097152000 ≤ (pz kn C₀ C₁ kk ke lq m).V (Dl L) z N (N-J) ((g8 G (Nat.pred K):ℝ)/256) K ((i:ℝ)/100) := by
  unfold rowLo at H
  simp only [force_eq] at H
  have hy : 4.2 ≤ (i:ℝ)/100 := by
    have : (420:ℝ) ≤ i := by exact_mod_cast hi₀
    linarith only [this]
  refine pricesL_ok hy (cl_ok h hi₀ hi' hz₁) h.ok hN hJ hL hE (sl_ok h hi₀ hi' hz) (by omega) hM h1 hs h3 ?_ ?_ H
  · have h₁ : farL ((i:ℝ)/100)*2^84 ≤ dc (exHi 2100 (Nat.mul 5 i) 100) 67 7555786372591432341913600000000 := by
      refine dc_ok (Y:=Real.exp (-5*((i:ℝ)/100-4.2))) (by norm_num) (ex_at (by norm_num) (by omega) (by rw [Nat.mul_eq,Nat.cast_mul];push_cast;ring)) ?_
      unfold farL;push_cast;ring
    rw [Nat.add_eq,Nat.cast_add]
    have h₂ : (5e-10:ℝ)*2^84 ≤ (9671406556917034:ℕ) := by norm_num
    linarith only [h₁,h₂]
  refine dc_ok (Y:=Real.exp (2*(((tp:ℝ)-160)/10)-((i:ℝ)/100)^2)) (by norm_num) (ex_at (by norm_num) (by simp only [Nat.mul_eq,Nat.add_eq];omega) ?_) ?_
  · simp only [Nat.mul_eq,Nat.add_eq,Nat.cast_mul,Nat.cast_add];push_cast;ring
  unfold XL;simp only [Nat.mul_eq,Nat.cast_mul];push_cast;ring

/-! ### Lower tables from literals -/
/-- A cell of a lower table; zeros need no test. -/
def tsZ (E F i j n D₀ D₁ : ℕ) : Bool := Bool.rec (testDn E F 1 (fun _ => i) (fun _ => j) n D₀ D₁) true (Nat.beq (Nat.add D₀ D₁) 0)
theorem tsZ_ok {E i j n D₀ D₁ : ℕ} {u : ℝ} (hT : EOK E) (hn : n < 1001) (h : tsZ E (Nat.mul 64 (Nat.add i j)) i j n D₀ D₁ = true) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) :
    (1-u)*(D₀/2^44)+u*(D₁/2^44) ≤ psum 1 (fun _ => i) (fun _ => j) (((n:ℝ)+u)/10) := by
  unfold tsZ at h
  rcases c : Nat.beq (Nat.add D₀ D₁) 0 with _|_
  · rw [c] at h
    exact testDn_ok hT (fun _ _ => le_rfl) hn h u₀ u₁
  have e : D₀+D₁ = 0 := Nat.eq_of_beq_eq_true c
  obtain rfl : D₀ = 0 := by omega
  obtain rfl : D₁ = 0 := by omega
  unfold psum
  rw [sum_range_one]
  have := mono_pos i j (((n:ℝ)+u)/10)
  simp only [Nat.cast_zero,zero_div,mul_zero,add_zero]
  exact this.le
def loTest (E i j : ℕ) (T : ℕ → ℕ) : Bool := also
  (allB 700 fun n => tsZ E (Nat.mul 64 (Nat.add i j)) i j n (Dt T (Nat.add 1000 n)) (Dt T (Nat.add 1001 n)))
  (allB 1000 fun n => tsZ E (Nat.mul 64 (Nat.add j i)) j i n (Dt T (Nat.sub 1000 n)) (Dt T (Nat.sub 999 n)))
theorem loTest_ok {E i j : ℕ} {T : ℕ → ℕ} (hE : EOK E) (h : loTest E i j T = true) : LoTab 1 (fun _ => i) (fun _ => j) (fun i => dig (T (i%4)) (i/4)) := by
  obtain ⟨h₁,h₂⟩ := also_true h
  have h₁ := allB_ok h₁
  have h₂ := allB_ok h₂
  have e : (fun i => dig (T (i%4)) (i/4)) = Dt T := funext fun i => (Dt_eq T i).symm
  rw [e]
  intro m hm u u₀ u₁
  rcases Nat.lt_or_ge m 1000 with h|h
  · have k := tsZ_ok hE (by omega) (h₂ (999-m) (by omega)) (sub_nonneg.mpr u₁) (by linarith only [u₀])
    rw [flip_at h u,neg_div,psum_neg]
    rw [show Nat.sub 1000 (999-m) = m+1 by rw [Nat.sub_eq];omega,show Nat.sub 999 (999-m) = m by rw [Nat.sub_eq];omega] at k
    linarith only [k]
  have k := tsZ_ok hE (by omega) (h₁ (m-1000) (by omega)) u₀ u₁
  rw [show Nat.add 1000 (m-1000) = m by rw [Nat.add_eq];omega,show Nat.add 1001 (m-1000) = m+1 by rw [Nat.add_eq];omega,Nat.cast_sub h] at k
  push_cast at k
  exact k
theorem packL_ok {m : ℕ} {a b c d e f : ℕ → ℕ} (ha : LoTab 1 (fun _ => 2) (fun _ => 0) (fun i => dig (a (i%4)) (i/4))) (hb : UpTab 2 1 (fun i => dig (b (i%4)) (i/4)))
    (hc : UpTab 1 1 (fun i => dig (c (i%4)) (i/4))) (hd : UpTab (m+2) 0 (fun i => dig (d (i%4)) (i/4)))
    (he : UpTab (m+3) 0 (fun i => dig (e (i%4)) (i/4))) (hf : UpTab 2 0 (fun i => dig (f (i%4)) (i/4))) : TabsL m (Dl (pack6 a b c d e f)) :=
  ⟨ha,hb,hc,hd,he,hf⟩

end Wits.Gaussian.V14.R17
end
