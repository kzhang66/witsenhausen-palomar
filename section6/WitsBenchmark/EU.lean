/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.ER

@[expose] public section

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option maxRecDepth 10000
/-! Endpoint matrix, part 9: a cell as test cell. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
open B3
noncomputable section
/-- the three tests, without the unit factor of the density -/
def ker (y μ t : ℝ) : ℝ := (1+(t-μ)*(y-t))*gg (y-t)
def edg (y μ t : ℝ) : ℝ := (t-μ)*gg (y-t)
def slo (y μ t : ℝ) : ℝ := (t-μ)*(1+(t-μ)*(y-t)/2)*gg (y-t)
def FV.at (F : FV) : Fin 6 → B3 := ![F.a0,F.a1,F.a2,F.a3,F.a4,F.a5]
/-- unit of the radii -/
def UU : ℝ := S^2*2^100
structure TestOK (y μ Cc σ eL eR x g : ℝ) (f : Fin 6 → ℝ) (F V : FV) (L : List ℕ) : Prop where
  node : ∀ (i : Fin 6) t d', |t-Cc-d'| ≤ σ → |d'|+σ ≤ 0.1375 →
    |ker y μ t*f i-g*(kap x d'*((1+d'*x-d'^2)*((F.at i).c/S)+(x-d')*((V.at i).c/S)))| ≤ L.getD i 0/UU
  left : ∀ (i : Fin 6) t, |t-Cc-eL| ≤ σ → |edg y μ t*f i-g*(kap x eL*((V.at i).c/S+eL*((F.at i).c/S)))| ≤ L.getD (6+i) 0/UU
  right : ∀ (i : Fin 6) t, |t-Cc-eR| ≤ σ → |edg y μ t*f i-g*(kap x eR*((V.at i).c/S+eR*((F.at i).c/S)))| ≤ L.getD (12+i) 0/UU
  sleft : ∀ t, |t-Cc-eL| ≤ σ → |slo y μ t-((L.getD 18 0:ℝ)-L.getD 19 0)/UU| ≤ L.getD 20 0/UU
  sright : ∀ t, |t-Cc-eR| ≤ σ → |slo y μ t-((L.getD 21 0:ℝ)-L.getD 22 0)/UU| ≤ L.getD 23 0/UU
/-- the table value of the Gaussian -/
def PHok (ph n : ℕ) : Prop := 1 ≤ ph ∧ |gg ((n:ℝ)/125)*2^100-(ph:ℝ)| ≤ (ph:ℝ)/10^10
theorem gg_even {x : ℝ} {n : ℕ} (h : |x| = n/125) : gg x = gg ((n:ℝ)/125) := by unfold gg; rw [← h,sq_abs]
/-- the actual Gaussian at a test point against the table -/
theorem gauss_near {y x Cc t d' s : ℝ} {ph n et : ℕ} (hp : PHok ph n) (hx : |x| = n/125) (hx' : |x| ≤ 8.85) (hy : y = Cc+x) (hs : s ≤ 0.00088)
    (ht : |t-Cc-d'| ≤ s) (hd : |d'|+s ≤ 0.1375) (he : (eta s x+5/10^6)*S ≤ et) :
    0 < kap x d' ∧ |gg (y-t)-(ph:ℝ)/2^100*kap x d'| ≤ ((et:ℝ)-1000)/S*((ph:ℝ)/2^100*kap x d') := by
  have hS := S_pos
  obtain ⟨h₁,h₂⟩ := atom8 (x:=x) hx' hs ht hd
  rw [show x-(t-Cc) = y-t by rw [hy]; ring] at h₂
  have hη := eta_pos ((abs_nonneg _).trans ht) x
  have hη' := eta_small ((abs_nonneg _).trans ht) hs hx'
  have he' : eta s x+4/10^6 ≤ ((et:ℝ)-1000)/S := by
    rw [le_div_iff₀ hS]; rw [show (S:ℝ) = 1099511627776 by norm_num [S]] at he ⊢; linarith
  have hg : |gg x-(ph:ℝ)/2^100| ≤ 1/10^10*((ph:ℝ)/2^100) := by
    rw [gg_even hx,show gg ((n:ℝ)/125)-(ph:ℝ)/2^100 = (gg ((n:ℝ)/125)*2^100-(ph:ℝ))/2^100 by field_simp,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^100),
      div_le_iff₀ (by positivity)]
    refine hp.2.trans (le_of_eq ?_); field_simp; (try ring)
  change 0 < kap x d' at h₁
  change |gg (y-t)-gg x*kap x d'| ≤ eta s x*(gg x*kap x d') at h₂
  refine ⟨h₁,?_⟩
  set κ := kap x d'
  set g : ℝ := ph/2^100
  have hg0 : 0 ≤ g := by positivity
  have h₃ := (abs_le.mp hg)
  have h₄ : gg x*κ ≤ (1+1/10^10)*(g*κ) := by nlinarith
  have h₅ : |gg x*κ-g*κ| ≤ 1/10^10*(g*κ) := by rw [← sub_mul,abs_mul,abs_of_pos h₁]; nlinarith
  refine (abs_sub_le _ (gg x*κ) _).trans ?_
  have h₆ : 0 ≤ g*κ := by positivity
  have h₇ : eta s x*(gg x*κ) ≤ eta s x*((1+1/10^10)*(g*κ)) := by gcongr
  nlinarith [mul_le_mul_of_nonneg_right he' h₆]
theorem ball_at {ν t s : ℝ} {nu : B3} (h : nu.Holds ν) {a : B3} {e : ℝ} {sg : ℕ} (ha : e*S = a.c) (hsg : s*S = sg) (har : a.r = sg+1) (ht : |t-e| ≤ s) :
    (add3 nu a).Holds (ν+t) := by
  refine h.add ?_
  unfold Holds
  rw [← ha,← sub_mul,abs_mul,abs_of_pos S_pos,har]
  push_cast
  rw [← hsg]
  have := mul_le_mul_of_nonneg_right ht S_pos.le
  linarith
/-- the radius list -/
def radL (F : FV) (ph kp kf be l r et : ℕ) (dl dr sl sr : B3) : List ℕ :=
  [ph*(kbN kp kf*F.a0.r+rkN kp kf be et*mag F.a0+64*kp),ph*(kbN kp kf*F.a1.r+rkN kp kf be et*mag F.a1+64*kp),ph*(kbN kp kf*F.a2.r+rkN kp kf be et*mag F.a2+64*kp),
   ph*(kbN kp kf*F.a3.r+rkN kp kf be et*mag F.a3+64*kp),ph*(kbN kp kf*F.a4.r+rkN kp kf be et*mag F.a4+64*kp),ph*(kbN kp kf*F.a5.r+rkN kp kf be et*mag F.a5+64*kp),
   ph*(kbN l (dl.p+dl.n)*F.a0.r+rkN l (dl.p+dl.n) dl.r et*mag F.a0+64*l),ph*(kbN l (dl.p+dl.n)*F.a1.r+rkN l (dl.p+dl.n) dl.r et*mag F.a1+64*l),
   ph*(kbN l (dl.p+dl.n)*F.a2.r+rkN l (dl.p+dl.n) dl.r et*mag F.a2+64*l),ph*(kbN l (dl.p+dl.n)*F.a3.r+rkN l (dl.p+dl.n) dl.r et*mag F.a3+64*l),
   ph*(kbN l (dl.p+dl.n)*F.a4.r+rkN l (dl.p+dl.n) dl.r et*mag F.a4+64*l),ph*(kbN l (dl.p+dl.n)*F.a5.r+rkN l (dl.p+dl.n) dl.r et*mag F.a5+64*l),
   ph*(kbN r (dr.p+dr.n)*F.a0.r+rkN r (dr.p+dr.n) dr.r et*mag F.a0+64*r),ph*(kbN r (dr.p+dr.n)*F.a1.r+rkN r (dr.p+dr.n) dr.r et*mag F.a1+64*r),
   ph*(kbN r (dr.p+dr.n)*F.a2.r+rkN r (dr.p+dr.n) dr.r et*mag F.a2+64*r),ph*(kbN r (dr.p+dr.n)*F.a3.r+rkN r (dr.p+dr.n) dr.r et*mag F.a3+64*r),
   ph*(kbN r (dr.p+dr.n)*F.a4.r+rkN r (dr.p+dr.n) dr.r et*mag F.a4+64*r),ph*(kbN r (dr.p+dr.n)*F.a5.r+rkN r (dr.p+dr.n) dr.r et*mag F.a5+64*r),
   ph*l*sl.p,ph*l*sl.n,ph*l*(shr (et*mag sl)+1+sl.r),ph*r*sr.p,ph*r*sr.n,ph*r*(shr (et*mag sr)+1+sr.r)]
theorem rad_eq (F : FV) (ph kp kf be l r et : ℕ) (dl dr sl sr : B3) :
    (Nat.add (Nat.mul ph (rowN (kbN kp kf) (rkN kp kf be et) kp (packL X (rad F)) (packL X (mags F))))
     (Nat.add (Nat.mul (Nat.pow X 6) (Nat.mul ph (rowN (kbN l (Nat.add dl.p dl.n)) (rkN l (Nat.add dl.p dl.n) dl.r et) l (packL X (rad F)) (packL X (mags F)))))
     (Nat.add (Nat.mul (Nat.pow X 12) (Nat.mul ph (rowN (kbN r (Nat.add dr.p dr.n)) (rkN r (Nat.add dr.p dr.n) dr.r et) r (packL X (rad F)) (packL X (mags F)))))
      (Nat.mul (Nat.pow X 18) (packL X [Nat.mul (Nat.mul ph l) sl.p,Nat.mul (Nat.mul ph l) sl.n,Nat.mul (Nat.mul ph l) (Nat.add (Nat.add (shr (Nat.mul et (mag sl))) 1) sl.r),
        Nat.mul (Nat.mul ph r) sr.p,Nat.mul (Nat.mul ph r) sr.n,Nat.mul (Nat.mul ph r) (Nat.add (Nat.add (shr (Nat.mul et (mag sr))) 1) sr.r)])))))
     = packL X (radL F ph kp kf be l r et dl dr sl sr) := by
  simp only [radL,rowN,packL,hr,rad,mags,Nat.add_eq,Nat.mul_eq,Nat.pow_eq]
  generalize kbN kp kf = b₁; generalize rkN kp kf be et = b₂
  generalize kbN l (dl.p+dl.n) = b₃; generalize rkN l (dl.p+dl.n) dl.r et = b₄
  generalize kbN r (dr.p+dr.n) = b₅; generalize rkN r (dr.p+dr.n) dr.r et = b₆
  generalize X = Z
  ring
theorem slB_ok {D' x τ : ℝ} {dl xb e : B3} (h₁ : dl.Holds D') (h₂ : xb.Holds x) (h₃ : e.Holds τ) : (slB dl xb e).Holds (D'*(1+D'*(x-τ)/2)) := by
  have h := h₁.mul (Holds.one.add ((h₁.mul (h₂.add h₃.neg)).frac (k:=1) (d:=2) (by norm_num)))
  unfold slB
  convert h using 1
  push_cast; ring
/-- one slope digit triple -/
theorem slope_ok {T κ v : ℝ} {ph l et : ℕ} {sl : B3} (hT : |T-(ph:ℝ)/2^100*κ| ≤ ((et:ℝ)-1000)/S*((ph:ℝ)/2^100*κ))
    (hl : κ*S ≤ l ∧ (l:ℝ) ≤ κ*S+6) (hκ1 : 0.26 ≤ κ) (hv : sl.Holds v) :
    |v*T-(((ph*l*sl.p:ℕ):ℝ)-(ph*l*sl.n:ℕ))/UU| ≤ (ph*l*(shr (et*mag sl)+1+sl.r):ℕ)/UU := by
  have hS := S_pos
  have hg : (0:ℝ) ≤ (ph:ℝ)/2^100 := by positivity
  set g := (ph:ℝ)/2^100 with hgd
  have h₁ : |g*κ-g*(l/S)| ≤ 24/S*(g*κ) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hg,show κ-l/S = (κ*S-l)/S by field_simp,abs_div,abs_of_pos hS]
    have : |κ*S-l| ≤ 6 := abs_le.mpr ⟨by linarith,by linarith⟩
    calc g*(|κ*S-l|/S) ≤ g*(6/S) := by gcongr
      _ ≤ g*(24*κ/S) := by gcongr; linarith
      _ = _ := by ring
  have hgk : 0 ≤ g*κ := by positivity
  have hlS : κ ≤ l/S := by rw [le_div_iff₀ hS]; exact hl.1
  have h₂ : |T-g*(l/S)| ≤ et/S*(g*(l/S)) := by
    refine (abs_sub_le _ (g*κ) _).trans ((add_le_add hT h₁).trans ?_)
    rw [← add_mul,← add_div]
    calc ((et:ℝ)-1000+24)/S*(g*κ) ≤ et/S*(g*κ) := by gcongr; linarith
      _ ≤ _ := by gcongr
  have h₃ := mag_ok hv
  have h₄ : |v-sl.c/S| ≤ sl.r/S := by rw [le_div_iff₀ hS]; exact c_div hv
  have h₅ := shr_up (et*mag sl)
  have h₆ : |v| ≤ (mag sl:ℕ)/S := by rwa [le_div_iff₀ hS]
  have hgl : 0 ≤ g*(l/S) := by positivity
  have e₁ : (((ph*l*sl.p:ℕ):ℝ)-(ph*l*sl.n:ℕ))/UU = g*(l/S)*(sl.c/S) := by
    unfold UU B3.c; push_cast; rw [hgd]; field_simp; (try ring)
  have hw (w : ℕ) : ((ph*l*w:ℕ):ℝ)/UU = g*(l/S)*((w:ℝ)/S) := by
    unfold UU; push_cast; rw [hgd,div_mul_div_comm,div_mul_div_comm]; congr 1; ring
  have e₂ : ((ph*l*(shr (et*mag sl)+1+sl.r):ℕ):ℝ)/UU = g*(l/S)*((((shr (et*mag sl):ℕ):ℝ)+1+sl.r)/S) := by
    rw [hw]; push_cast; rfl
  rw [e₁,e₂,show v*T-g*(l/S)*(sl.c/S) = v*(T-g*(l/S))+g*(l/S)*(v-sl.c/S) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hgl]
  have h₇ : ((et:ℝ)*(mag sl:ℕ))/S ≤ (shr (et*mag sl):ℕ)+1 := by rw [div_le_iff₀ hS]; push_cast at h₅; linarith
  calc |v| *|T-g*(l/S)|+g*(l/S)*|v-sl.c/S| ≤ (mag sl:ℕ)/S*(et/S*(g*(l/S)))+g*(l/S)*(sl.r/S) := by gcongr
    _ = g*(l/S)*((((et:ℝ)*(mag sl:ℕ))/S+sl.r)/S) := by ring
    _ ≤ _ := by gcongr
theorem dN_ok : 0.1375*(S:ℝ) ≤ dN := by norm_num [S,dN]
/-- both constants of the bulk rows -/
theorem be_ok {ν x τ d' s : ℝ} {nu : B3} {sg xq : ℕ} (hν : nu.Holds ν) (hs : s*S = sg) (hx : |x| *S ≤ xq) (hτ : |τ-d'| ≤ s) (hd : |d'|+s ≤ 0.1375) :
    |(1+(ν+τ)*(x-τ))-(1+(nu.c/S+d')*(x-d'))| *S ≤ beN nu sg xq := by
  have hS := S_pos
  have hs0 := (abs_nonneg _).trans hτ
  have h₁ : |ν-nu.c/S| ≤ nu.r/S := by rw [le_div_iff₀ hS]; exact c_div hν
  have h₂ : |nu.c/S| ≤ ((nu.p:ℝ)+nu.n)/S := by rw [abs_div,abs_of_pos hS]; exact div_le_div_of_nonneg_right (c_abs nu) hS.le
  have hτ' : |τ| ≤ 0.1375 := by have := abs_add_le (τ-d') d'; rw [sub_add_cancel] at this; linarith
  have hx' : |x| ≤ xq/S := by rwa [le_div_iff₀ hS]
  have hδ : (0.1375:ℝ) ≤ dN/S := by rw [le_div_iff₀ hS]; exact dN_ok
  have hsS : s = sg/S := by rw [eq_div_iff hS.ne']; exact hs
  have b₁ := shr_up (Nat.mul (Nat.add nu.r sg) (Nat.add xq dN))
  have b₂ := shr_up (Nat.mul (Nat.add (Nat.add nu.p nu.n) dN) sg)
  unfold beN
  set a₁ := shr (Nat.mul (Nat.add nu.r sg) (Nat.add xq dN))
  set a₂ := shr (Nat.mul (Nat.add (Nat.add nu.p nu.n) dN) sg)
  push_cast [Nat.add_eq,Nat.mul_eq] at b₁ b₂ ⊢
  have e₁ : |ν+τ-nu.c/S-d'| ≤ nu.r/S+sg/S := by
    rw [show ν+τ-nu.c/S-d' = (ν-nu.c/S)+(τ-d') by ring]
    exact (abs_add_le _ _).trans (add_le_add h₁ (hsS ▸ hτ))
  have e₂ : |x-τ| ≤ xq/S+dN/S := (abs_sub _ _).trans (add_le_add hx' (hτ'.trans hδ))
  have e₃ : |nu.c/S+d'| ≤ ((nu.p:ℝ)+nu.n)/S+dN/S := (abs_add_le _ _).trans (add_le_add h₂ (by linarith))
  have e₄ : |d'-τ| ≤ sg/S := by rw [abs_sub_comm]; exact hsS ▸ hτ
  rw [show (1+(ν+τ)*(x-τ))-(1+(nu.c/S+d')*(x-d')) = (ν+τ-nu.c/S-d')*(x-τ)+(nu.c/S+d')*(d'-τ) by ring]
  have h := (abs_add_le ((ν+τ-nu.c/S-d')*(x-τ)) ((nu.c/S+d')*(d'-τ))).trans (add_le_add
    ((abs_mul _ _).le.trans (mul_le_mul e₁ e₂ (abs_nonneg _) (by positivity))) ((abs_mul _ _).le.trans (mul_le_mul e₃ e₄ (abs_nonneg _) (by positivity))))
  refine (mul_le_mul_of_nonneg_right h hS.le).trans ?_
  have e : (((nu.r:ℝ)/S+sg/S)*(xq/S+dN/S)+(((nu.p:ℝ)+nu.n)/S+dN/S)*(sg/S))*S = (((nu.r:ℝ)+sg)*(xq+dN)+((nu.p:ℝ)+nu.n+dN)*sg)/S := by field_simp; (try ring)
  rw [e,div_le_iff₀ hS]
  linarith
theorem kf_ok {ν x d' s : ℝ} {nu t : B3} {xq : ℕ} (hν : nu.Holds ν) (hx : |x| *S ≤ xq) (ht : t.Holds (1+ν*x)) (hs0 : 0 ≤ s) (hd : |d'|+s ≤ 0.1375) :
    |1+(nu.c/S+d')*(x-d')| *S ≤ kfN t nu xq := by
  have hS := S_pos
  have h₁ : |ν-nu.c/S| ≤ nu.r/S := by rw [le_div_iff₀ hS]; exact c_div hν
  have h₂ : |nu.c/S| ≤ ((nu.p:ℝ)+nu.n)/S := by rw [abs_div,abs_of_pos hS]; exact div_le_div_of_nonneg_right (c_abs nu) hS.le
  have hx' : |x| ≤ xq/S := by rwa [le_div_iff₀ hS]
  have hδ : (0.1375:ℝ) ≤ dN/S := by rw [le_div_iff₀ hS]; exact dN_ok
  have hd' : |d'| ≤ dN/S := by linarith
  have h₃ : |1+ν*x| ≤ (mag t:ℕ)/S := by rw [le_div_iff₀ hS]; exact mag_ok ht
  have b₁ := shr_up (Nat.mul nu.r xq)
  have b₂ := shr_up (Nat.mul dN (Nat.add (Nat.add xq (Nat.add nu.p nu.n)) dN))
  unfold kfN
  set a₁ := shr (Nat.mul nu.r xq)
  set a₂ := shr (Nat.mul dN (Nat.add (Nat.add xq (Nat.add nu.p nu.n)) dN))
  push_cast [Nat.add_eq,Nat.mul_eq] at b₁ b₂ ⊢
  rw [show 1+(nu.c/S+d')*(x-d') = (1+ν*x)-(ν-nu.c/S)*x+d'*(x-nu.c/S-d') by ring]
  have e₁ : |(ν-nu.c/S)*x| ≤ nu.r/S*(xq/S) := (abs_mul _ _).le.trans (mul_le_mul h₁ hx' (abs_nonneg _) (by positivity))
  have e₂ : |x-nu.c/S-d'| ≤ xq/S+((nu.p:ℝ)+nu.n)/S+dN/S := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hx' h₂)) hd')
  have e₃ : |d'*(x-nu.c/S-d')| ≤ dN/S*(xq/S+((nu.p:ℝ)+nu.n)/S+dN/S) := (abs_mul _ _).le.trans (mul_le_mul hd' e₂ (abs_nonneg _) (by positivity))
  have h := (abs_add_le ((1+ν*x)-(ν-nu.c/S)*x) (d'*(x-nu.c/S-d'))).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₃ e₁)) e₃)
  refine (mul_le_mul_of_nonneg_right h hS.le).trans ?_
  have e : ((mag t:ℕ)/S+(nu.r:ℝ)/S*(xq/S)+dN/S*(xq/S+((nu.p:ℝ)+nu.n)/S+dN/S))*S = (mag t:ℕ)+((nu.r:ℝ)*xq+dN*(xq+((nu.p:ℝ)+nu.n)+dN))/S := by field_simp; (try ring)
  rw [e]
  have : ((nu.r:ℝ)*xq+dN*(xq+((nu.p:ℝ)+nu.n)+dN))/S ≤ a₁+1+(a₂+1) := by rw [div_le_iff₀ hS]; linarith
  linarith
theorem shr_lt {x a : ℕ} (h : x < 2^40*a) : shr x < a := by
  have : shr x = x/2^40 := Nat.shiftRight_eq_div_pow _ _
  rw [this]; exact Nat.div_lt_of_lt_mul h
theorem row_size {ph a b be et r g : ℕ} (h₁ : ph < 2^101) (h₂ : a < 2^52) (h₃ : b < 2^52) (h₄ : be < 2^52) (h₅ : et < 2^41) (h₆ : r < 2^52) (h₇ : g < 2^52) :
    ph*(kbN a b*r+rkN a b be et*g+64*a) < 2^225 := by
  have k₁ : kbN a b ≤ 2^64 := by
    have : shr (Nat.mul a b) < 2^64 := shr_lt (by have := Nat.mul_lt_mul'' h₂ h₃; exact this.trans_le (by norm_num))
    exact this
  have k₂ : shr (Nat.mul et (Nat.add b be)) < 2^54 := shr_lt (by
    have : b+be < 2^53 := by omega
    have := Nat.mul_lt_mul'' h₅ this; exact this.trans_le (by norm_num))
  have k₃ : rkN a b be et ≤ 2^68 := by
    unfold rkN
    set q := shr (Nat.mul et (Nat.add b be))
    have : shr (Nat.mul a (Nat.add (Nat.add q 1) be)) < 2^68 := shr_lt (by
      have : q+1+be < 2^55 := by omega
      have := Nat.mul_lt_mul'' h₂ this; exact this.trans_le (by norm_num))
    exact this
  have k₄ : kbN a b*r ≤ 2^64*2^52 := Nat.mul_le_mul k₁ h₆.le
  have k₅ : rkN a b be et*g ≤ 2^68*2^52 := Nat.mul_le_mul k₃ h₇.le
  have k₆ : kbN a b*r+rkN a b be et*g+64*a < 2^121 := by omega
  exact (Nat.mul_lt_mul'' h₁ k₆).trans_le (by norm_num)
theorem slope_size {ph l et g p : ℕ} (h₁ : ph < 2^101) (h₂ : l < 2^52) (h₅ : et < 2^41) (h₆ : p < 2^52) (h₇ : g < 2^52) :
    ph*l*p < 2^225 ∧ ph*l*(shr (et*g)+1+p) < 2^225 := by
  have k₁ : ph*l < 2^101*2^52 := Nat.mul_lt_mul'' h₁ h₂
  have k₂ : shr (et*g) < 2^54 := shr_lt (by have := Nat.mul_lt_mul'' h₅ h₇; exact this.trans_le (by norm_num))
  constructor
  · exact (Nat.mul_lt_mul'' k₁ h₆).trans_le (by norm_num)
  · have : shr (et*g)+1+p < 2^55 := by omega
    exact (Nat.mul_lt_mul'' k₁ this).trans_le (by norm_num)
theorem testK_spec {Q : Nat → Prop} {Z : Prop} {m u μ d : Fin 13 → Fin 48 → ℝ} {C M σ eL eR : Fin 13 → ℝ} {y s : ℝ} {D : CD} {c : Fin 13} {n xq ph : ℕ}
    {v : CV} {nu xb t : B3} {f : Fin 6 → ℝ} {F : FV} {k : Nat → Nat → Nat → Nat}
    (h : Src m u μ d C M σ) (hD : CDok μ d (σ c) (eL c) (eR c) D c s) (hn : n ≤ 1100) (hy : y = C c+s*(n/125))
    (hν : Z → nu.Holds (C c-Mu m u y)) (hx : xb.Holds (s*(n/125))) (ht : Z → t.Holds (1+(C c-Mu m u y)*(s*(n/125)))) (hq : |s*(n/125)| *S ≤ xq) (hp : PHok ph n)
    (hF : Z → ∀ i, (F.at i).Holds (f i)) (hv : Z → CVok m u C M y c (σ c) (eL c) (eR c) (s*(n/125)) (Po μ d c (s*(n/125)) 0) v)
    (hk : ∀ V L z, L.length = 24 → (Z → TestOK y (Mu m u y) (C c) (σ c) (eL c) (eR c) (s*(n/125)) (ph/2^100) f F V L) →
      (z < 2^52 → ph < 2^101 → v.et < 2^41 → (∀ a ∈ mags F, a < 2^52) → (∀ a ∈ cen V, a < 2^52) ∧ ∀ a ∈ L, a < 2^225) →
      Q (k (Nat.mul (Nat.add (packL Y (cen F)) (Nat.mul (Nat.pow Y 12) (packL Y (cen V)))) (Nat.mul ph (geo (Nat.mul n X)))) (packL X L) z)) :
    Q (testK D v nu xb t n xq ph F k) := by
  have hS := S_pos
  have hxn := hD.x n
  have hx8 : |s*((n:ℝ)/125)| ≤ 8.85 := by
    rw [hxn]; have : (n:ℝ) ≤ 1100 := by exact_mod_cast hn
    linarith
  have hs0 := h.s0 c
  have hs1 := h.s1 c
  set x := s*((n:ℝ)/125)
  set ν := C c-Mu m u y
  unfold testK testV
  apply fz_all; intro v0 hv0 _ _
  apply fz_all; intro v1 hv1 _ _
  apply fz_all; intro v2 hv2 _ _
  unfold test1
  apply fz_all; intro v3 hv3 _ _
  apply fz_all; intro v4 hv4 _ _
  apply fz_all; intro v5 hv5 _ _
  have hV (i : Fin 6) : |((⟨v0,v1,v2,v3,v4,v5⟩:FV).at i).c/S-nu.c/S*((F.at i).c/S)| *S ≤ 1 := by
    have e : ((⟨v0,v1,v2,v3,v4,v5⟩:FV).at i).c = (mul3 nu (F.at i)).c := by
      fin_cases i
      exacts [hv0,hv1,hv2,hv3,hv4,hv5]
    have h₁ := mul3_c nu (F.at i)
    rw [e,show ∀ t:ℝ, |t| *(S:ℝ) = |t*S| from fun t => by rw [abs_mul,abs_of_pos hS],
      show ((mul3 nu (F.at i)).c/S-nu.c/S*((F.at i).c/S))*S = ((mul3 nu (F.at i)).c*S-nu.c*(F.at i).c)/S by field_simp; (try ring),
      abs_div,abs_of_pos hS,div_le_one hS]
    exact h₁
  generalize (⟨v0,v1,v2,v3,v4,v5⟩:FV) = V at hV ⊢
  unfold test2
  apply bnd_spec; apply bnd_spec; apply bnd_spec
  apply fz_all; intro dl hdl₁ hdl₂ hdl₃
  apply fz_all; intro dr hdr₁ hdr₂ hdr₃
  have hdl (hz : Z) (τ : ℝ) (hτ : |τ-eL c| ≤ σ c) : dl.Holds (ν+τ) := by
    have := ball_at (hν hz) (a:=⟨D.elp,D.eln,Nat.add D.sg 1⟩) hD.el hD.sg rfl hτ
    unfold Holds at this ⊢; rwa [hdl₁,hdl₂]
  have hdr (hz : Z) (τ : ℝ) (hτ : |τ-eR c| ≤ σ c) : dr.Holds (ν+τ) := by
    have := ball_at (hν hz) (a:=⟨D.erp,D.ern,Nat.add D.sg 1⟩) hD.er hD.sg rfl hτ
    unfold Holds at this ⊢; rwa [hdr₁,hdr₂]
  have hball {e τ : ℝ} {p q : ℕ} (h₁ : e*S = (p:ℝ)-q) (hτ : |τ-e| ≤ σ c) : (⟨p,q,Nat.add D.sg 1⟩:B3).Holds τ := by
    unfold Holds; rw [show B3.c ⟨p,q,Nat.add D.sg 1⟩ = e*S from h₁.symm,← sub_mul,abs_mul,abs_of_pos hS]
    push_cast [Nat.add_eq]; rw [← hD.sg]
    have := mul_le_mul_of_nonneg_right hτ hS.le; linarith
  apply fz_all; intro sl hsl₁ hsl₂ _
  apply fz_all; intro sr hsr₁ hsr₂ _
  have hsl (hz : Z) (τ : ℝ) (hτ : |τ-eL c| ≤ σ c) : sl.Holds ((ν+τ)*(1+(ν+τ)*(x-τ)/2)) := by
    have := slB_ok (hdl hz τ hτ) hx (hball hD.el hτ)
    unfold Holds at this ⊢; rwa [hsl₁,hsl₂]
  have hsr (hz : Z) (τ : ℝ) (hτ : |τ-eR c| ≤ σ c) : sr.Holds ((ν+τ)*(1+(ν+τ)*(x-τ)/2)) := by
    have := slB_ok (hdr hz τ hτ) hx (hball hD.er hτ)
    unfold Holds at this ⊢; rwa [hsr₁,hsr₂]
  unfold test3
  apply bnd_spec; apply bnd_spec; apply bnd_spec; apply bnd_spec
  unfold test4
  rw [rad_eq]
  have hkn (d' : ℝ) (h₁ : |d'| ≤ 0.1375) := kap_num hxn hn h₁
  have hbn (hz : Z) (τ d' : ℝ) (h₁ : |τ-d'| ≤ σ c) (h₂ : |d'|+σ c ≤ 0.1375) := be_ok (hν hz) hD.sg hq h₁ h₂
  have hfn (hz : Z) (d' : ℝ) (h₂ : |d'|+σ c ≤ 0.1375) := kf_ok (hν hz) hq (ht hz) hs0 h₂
  generalize Nat.add (Nat.shiftRight (hr KL n) 90) 4 = kp at hkn ⊢
  generalize kfN t nu xq = kf at hfn ⊢
  generalize beN nu D.sg xq = be at hbn ⊢
  have hg : (0:ℝ) ≤ (ph:ℝ)/2^100 := by positivity
  apply hk _ _ _ rfl
  · intro ho
    have hv' := hv ho
    have hF' := hF ho
    have h1000 : ((v.et:ℝ)-1000)/S ≤ v.et/S := div_le_div_of_nonneg_right (by linarith) hS.le
    -- rows
    have hed {eT : ℝ} {l : ℕ} {dd : B3} (h₂ : |eT|+σ c ≤ 0.1375) (hl : kap x eT*S ≤ l) (hdd : ∀ τ, |τ-eT| ≤ σ c → dd.Holds (ν+τ))
        (hc : dd.c = nu.c+eT*S) (hdn : (dd.p:ℝ)+dd.n = |dd.c|) (i : Fin 6) (t : ℝ) (h₁ : |t-C c-eT| ≤ σ c) :
        |edg y (Mu m u y) t*f i-(ph:ℝ)/2^100*(kap x eT*((V.at i).c/S+eT*((F.at i).c/S)))| ≤
          (ph:ℝ)/2^100*(((kbN l (dd.p+dd.n):ℕ):ℝ)*(F.at i).r+(rkN l (dd.p+dd.n) dd.r v.et:ℕ)*(mag (F.at i):ℕ)+64*l)/S^2 := by
      obtain ⟨g₁,g₂⟩ := gauss_near hp hxn hx8 hy hs1 h₁ h₂ hv'.et
      have g₃ := g₂.trans (mul_le_mul_of_nonneg_right h1000 (mul_nonneg hg g₁.le))
      have hcd : dd.c/S = nu.c/S+eT := by rw [hc]; field_simp
      have := row_ok (kp:=l) (kf:=dd.p+dd.n) (be:=dd.r) (L:=ν+(t-C c)) (L':=dd.c/S) (v':=(V.at i).c/S+eT*((F.at i).c/S)) (q:=1) hg g₁.le g₃ hl (c_div (hdd _ h₁))
        (by rw [abs_div,abs_of_pos hS,div_mul_cancel₀ _ hS.ne',← hdn]; push_cast; exact le_rfl) (hF' i)
        (by rw [hcd,show (V.at i).c/S+eT*((F.at i).c/S)-(nu.c/S+eT)*((F.at i).c/S) = (V.at i).c/S-nu.c/S*((F.at i).c/S) by ring]; exact hV i) (by norm_num)
      rwa [show gg (y-t)*(ν+(t-C c))*f i = edg y (Mu m u y) t*f i by simp only [edg,ν]; ring] at this
    have cv (w : ℝ) : (ph:ℝ)/2^100*w/S^2 = ph*w/UU := by unfold UU; rw [div_mul_eq_mul_div,div_div,mul_comm ((S:ℝ)^2)]
    have hcl : dl.c = nu.c+eL c*S := by rw [hdl₁,hD.el]; simp only [add3,B3.c,Nat.add_eq]; push_cast; ring
    have hcr : dr.c = nu.c+eR c*S := by rw [hdr₁,hD.er]; simp only [add3,B3.c,Nat.add_eq]; push_cast; ring
    rw [← hdl₁] at hdl₃
    rw [← hdr₁] at hdr₃
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i t' d' h₁ h₂
      obtain ⟨g₁,g₂⟩ := gauss_near hp hxn hx8 hy hs1 h₁ h₂ hv'.et
      have g₃ := g₂.trans (mul_le_mul_of_nonneg_right h1000 (mul_nonneg hg g₁.le))
      have hd1 : |d'| ≤ 0.1375 := by linarith
      have := row_ok (L:=1+(ν+(t'-C c))*(x-(t'-C c))) (L':=1+(nu.c/S+d')*(x-d')) (v':=(1+d'*x-d'^2)*((F.at i).c/S)+(x-d')*((V.at i).c/S)) (q:=64)
        hg g₁.le g₃ (hkn d' hd1) (hbn ho _ d' h₁ h₂) (hfn ho d' h₂) (hF' i)
        (by
          rw [show (1+d'*x-d'^2)*((F.at i).c/S)+(x-d')*((V.at i).c/S)-(1+(nu.c/S+d')*(x-d'))*((F.at i).c/S) = (x-d')*((V.at i).c/S-nu.c/S*((F.at i).c/S)) by ring,
            abs_mul,mul_assoc]
          have : |x-d'| ≤ 64 := (abs_sub _ _).trans (by linarith)
          have h1 := hV i
          generalize |(V.at i).c/S-nu.c/S*((F.at i).c/S)| *(S:ℝ) = w at h1 ⊢
          have h0 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (x-d'))
          linarith) le_rfl
      rw [show gg (y-t')*(1+(ν+(t'-C c))*(x-(t'-C c)))*f i = ker y (Mu m u y) t'*f i by
        simp only [ker,ν]; rw [show y-t' = x-(t'-C c) by rw [hy]; ring]; ring,cv] at this
      refine this.trans (le_of_eq ?_)
      fin_cases i <;> · simp only [radL,List.getD_cons_succ,List.getD_cons_zero,FV.at]; push_cast; rfl
    · intro i t' h₁
      have := hed hD.dl hv'.l.1 (hdl ho) hcl hdl₃ i t' h₁
      rw [cv] at this
      refine this.trans (le_of_eq ?_)
      fin_cases i <;> · simp only [radL,List.getD_cons_succ,List.getD_cons_zero,FV.at]; push_cast; rfl
    · intro i t' h₁
      have := hed hD.dr hv'.r.1 (hdr ho) hcr hdr₃ i t' h₁
      rw [cv] at this
      refine this.trans (le_of_eq ?_)
      fin_cases i <;> · simp only [radL,List.getD_cons_succ,List.getD_cons_zero,FV.at]; push_cast; rfl
    · intro t' h₁
      obtain ⟨g₁,g₂⟩ := gauss_near hp hxn hx8 hy hs1 h₁ hD.dl hv'.et
      have := slope_ok g₂ hv'.l (kap_low hx8 (by linarith [hD.dl])) (hsl ho _ h₁)
      rwa [show (ν+(t'-C c))*(1+(ν+(t'-C c))*(x-(t'-C c))/2)*gg (y-t') = slo y (Mu m u y) t' by
        simp only [slo,ν]; rw [show y-t' = x-(t'-C c) by rw [hy]; ring]; ring] at this
    · intro t' h₁
      obtain ⟨g₁,g₂⟩ := gauss_near hp hxn hx8 hy hs1 h₁ hD.dr hv'.et
      have := slope_ok g₂ hv'.r (kap_low hx8 (by linarith [hD.dr])) (hsr ho _ h₁)
      rwa [show (ν+(t'-C c))*(1+(ν+(t'-C c))*(x-(t'-C c))/2)*gg (y-t') = slo y (Mu m u y) t' by
        simp only [slo,ν]; rw [show y-t' = x-(t'-C c) by rw [hy]; ring]; ring] at this
  · intro hz h₁ h₂ h₃
    simp only [mag,packL,hr,cen,Nat.add_eq,Nat.mul_eq,one_mul,add_zero,mul_zero] at hz
    refine ⟨?_,?_⟩
    · simp only [cen,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
    simp only [mags,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at h₃
    obtain ⟨m0,m1,m2,m3,m4,m5⟩ := h₃
    have rr (b : B3) (hb : mag b < 2^52) : b.r < 2^52 := by simp only [mag,Nat.add_eq] at hb; omega
    have ha₁ : kp < 2^52 := by omega
    have ha₂ : kf < 2^52 := by omega
    have ha₃ : be < 2^52 := by omega
    have ha₄ : v.l < 2^52 := by omega
    have ha₅ : v.r < 2^52 := by omega
    have ha₆ : dl.p+dl.n < 2^52 := by omega
    have ha₇ : dr.p+dr.n < 2^52 := by omega
    have ha₈ : dl.r < 2^52 := by omega
    have ha₉ : dr.r < 2^52 := by omega
    have hb₁ : mag sl < 2^52 := by simp only [mag,Nat.add_eq]; omega
    have hb₂ : mag sr < 2^52 := by simp only [mag,Nat.add_eq]; omega
    have hb₃ : sl.p < 2^52 := by omega
    have hb₄ : sl.n < 2^52 := by omega
    have hb₅ : sr.p < 2^52 := by omega
    have hb₆ : sr.n < 2^52 := by omega
    simp only [radL,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨row_size h₁ ha₁ ha₂ ha₃ h₂ (rr _ m0) m0,row_size h₁ ha₁ ha₂ ha₃ h₂ (rr _ m1) m1,row_size h₁ ha₁ ha₂ ha₃ h₂ (rr _ m2) m2,
      row_size h₁ ha₁ ha₂ ha₃ h₂ (rr _ m3) m3,row_size h₁ ha₁ ha₂ ha₃ h₂ (rr _ m4) m4,row_size h₁ ha₁ ha₂ ha₃ h₂ (rr _ m5) m5,
      row_size h₁ ha₄ ha₆ ha₈ h₂ (rr _ m0) m0,row_size h₁ ha₄ ha₆ ha₈ h₂ (rr _ m1) m1,row_size h₁ ha₄ ha₆ ha₈ h₂ (rr _ m2) m2,
      row_size h₁ ha₄ ha₆ ha₈ h₂ (rr _ m3) m3,row_size h₁ ha₄ ha₆ ha₈ h₂ (rr _ m4) m4,row_size h₁ ha₄ ha₆ ha₈ h₂ (rr _ m5) m5,
      row_size h₁ ha₅ ha₇ ha₉ h₂ (rr _ m0) m0,row_size h₁ ha₅ ha₇ ha₉ h₂ (rr _ m1) m1,row_size h₁ ha₅ ha₇ ha₉ h₂ (rr _ m2) m2,
      row_size h₁ ha₅ ha₇ ha₉ h₂ (rr _ m3) m3,row_size h₁ ha₅ ha₇ ha₉ h₂ (rr _ m4) m4,row_size h₁ ha₅ ha₇ ha₉ h₂ (rr _ m5) m5,
      (slope_size h₁ ha₄ h₂ hb₃ hb₁).1,(slope_size h₁ ha₄ h₂ hb₄ hb₁).1,(slope_size h₁ ha₄ h₂ (by omega) hb₁).2,
      (slope_size h₁ ha₅ h₂ hb₅ hb₂).1,(slope_size h₁ ha₅ h₂ hb₆ hb₂).1,(slope_size h₁ ha₅ h₂ (by omega) hb₂).2⟩
end
end Wits.Gaussian.V14.Red.EP
