/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17Band

@[expose] public section

/-! E.17, risk tables by an analytic mesh, lower side: from the tests of a band of gaps to the tables. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk Adjacent
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 2000
variable {C₀ C₁ kk ke lq m z N lo tp a b c n ex J G : ℕ} {t : RT} {L : ℕ → ℕ → ℕ}

/-- The table is a lower bound for the gaps of one cell `[i-1,i]/100`. -/
def CellLo (t : RT) (c i : ℕ) : Prop := ∀ (K : ℕ) (Φ : Measure ℝ) (y r u : ℝ), K < 320 → t.at leafLo K i ≠ 0 → sharpPacket (vR c) Φ y r →
  (i:ℝ)/100-1/100 ≤ y → y ≤ (i:ℝ)/100 → 0 ≤ u → u ≤ 1 → Real.exp (((K:ℝ)-160)/10+u/10) ≤ r →
    (1-u)*((dLo (t.at leafLo K i):ℝ)/2097152000)+u*((dLo (t.at leafLo (K+1) i):ℝ)/2097152000) ≤ halfPaid Φ

/-- Further conditions on the lower side. -/
def geL (C₀ C₁ ke M16 z M J a b : ℕ) : Bool := also (also (also (Nat.ble J M) (Nat.ble (Nat.mul 8000 z) (Nat.add (Nat.mul a a) (Nat.mul 380 a))))
  (Nat.ble (Nat.mul 8000 M) (Nat.add (Nat.add (Nat.mul a a) (Nat.mul 380 a)) (Nat.mul 8000 J))))
  (also (also (Nat.ble C₀ 68719476736) (Nat.ble (Nat.mul (exHi (Nat.mul ke b) 0 400) C₁) 822752278660603021077484591278675252491367932816789931674304512))
    (Nat.ble (Nat.mul 1048576 (Nat.add (Nat.mul 50 M16) (Nat.mul 16 b))) (Nat.mul 3200 C₀)))

structure GL' (C₀ C₁ ke M16 z M J a b : ℕ) : Prop where
  j : J ≤ M
  w₁ : 8000*z ≤ a*a+380*a
  w₂ : 8000*M ≤ a*a+380*a+8000*J
  c₀ : C₀ ≤ 68719476736
  c₁ : exHi (ke*b) 0 400*C₁ ≤ 2^209
  s : 1048576*(50*M16+16*b) ≤ 3200*C₀
theorem geL_ok {M16 M : ℕ} (h : geL C₀ C₁ ke M16 z M J a b = true) : GL' C₀ C₁ ke M16 z M J a b := by
  obtain ⟨h₁,h₂⟩ := also_true h
  obtain ⟨h₁,h₃⟩ := also_true h₁
  obtain ⟨h₁,h₄⟩ := also_true h₁
  obtain ⟨h₂,h₅⟩ := also_true h₂
  obtain ⟨h₂,h₆⟩ := also_true h₂
  exact ⟨le_of_ble h₁,le_of_ble h₄,le_of_ble h₃,le_of_ble h₂,(le_of_ble h₆).trans (by norm_num),le_of_ble h₅⟩

/-- No value below the window at the first row above `a`. -/
def covL (t : RT) (lo a : ℕ) : Bool := tw 0 lo (fun _ s m N => Nat.beq (leafLo s m N (Nat.succ a)) 0) t 0 320
/-- Above the window the values are at most the value of the last column. -/
def domL (t : RT) (tp i : ℕ) : Bool := force (t.at leafLo tp i) fun T => tw (Nat.succ tp) 320 (fun _ s m N => Nat.ble (leafLo s m N i) T) t 0 320

theorem band_lo {M : ℕ} (h9 : ∀ i, t.at leafLo 320 i = 0) (hs : sgl t 0 320 = true) (hg : t.good = true) (hL : Lit L) (hE : EOK ex) (hT : TabsL m (Dl L)) (hP : pars C₀ C₁ kk ke lq m = true)
    (hG : geo z M lo tp a b = true) (hH : geL C₀ C₁ ke (Nat.add (Nat.mul 16 m) lq) z M J a b = true) (hlt : Nat.ble (Nat.succ lo) tp = true)
    (hF : fit (Nat.add (Nat.mul 16 m) lq) a b C₀ C₁ kk ke n = true) (hC : covL t lo a = true)
    (hD : ∀ i, a < i → i ≤ b → domL t tp i = true)
    (hR₀ : rowLo L ex t (kz c) C₀ C₁ kk ke lq z (z+M+1) J G lo tp (a+1) a = true)
    (hR : ∀ i, a < i → i ≤ b → rowLo L ex t (kz c) C₀ C₁ kk ke lq z (z+M+1) J G lo tp i i = true) : ∀ i, a < i → i ≤ b → CellLo t c i := by
  intro i ha hb
  have P := pars_ok hP c
  have Ge := geo_ok hG
  have Hh := geL_ok hH
  have ga := Ge.a₀
  have gb := Ge.b₀
  have gz := Ge.z₁
  have gz' := Ge.z₂
  have g3 := Ge.h₃
  have gh := Ge.h₂
  have jM := Hh.j
  have hlt : lo+1 ≤ tp := le_of_ble hlt
  obtain ⟨v₀,v₁,_⟩ := class_ok c
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
  have row₁ := rowLo_ok (m:=m) P hL hE (by omega) (by omega) gz' (by omega) (by omega) (by omega) (by omega) (by omega) hs (by omega) (hR (j+1) ha hb)
  have row₀ : ∀ K, lo ≤ K → K ≤ tp → (dLo (t.at leafLo K (j+1)):ℝ)/2097152000 ≤ (pz (kz c) C₀ C₁ kk ke lq m).V (Dl L) z (z+M+1) (z+M+1-J) ((g8 G K:ℝ)/256) K ((j:ℝ)/100) ∧
      (dLo (t.at leafLo K (j+1)):ℝ)/2097152000 ≤ (pz (kz c) C₀ C₁ kk ke lq m).V (Dl L) z (z+M+1) (z+M+1-J) ((g8 G (Nat.pred K):ℝ)/256) K ((j:ℝ)/100) := by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with q|rfl
    · have R := rowLo_ok (m:=m) P hL hE (by omega) (by omega) gz' (by omega) (by omega) (by omega) (by omega) (by omega) hs (by omega) (hR j q (by omega))
      intro K k₁ k₂
      obtain ⟨r₁,r₂⟩ := R K k₁ k₂
      have A : (dLo (t.at leafLo K (j+1)):ℝ)/2097152000 ≤ (dLo (t.at leafLo K j):ℝ)/2097152000 := by
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        have := atLo_anti hg K (Nat.le_succ j)
        by_cases z : t.at leafLo K j = 0
        · rw [z] at this ⊢
          rw [Nat.le_zero.mp this]
        rw [dLo_pos z]
        exact dLo_le this
      exact ⟨A.trans r₁,A.trans r₂⟩
    exact rowLo_ok (m:=m) P hL hE (by omega) (by omega) gz' (by omega) (by omega) (by omega) (by omega) (by omega) hs (by omega) hR₀
  have cell (K : ℕ) (k₁ : lo ≤ K) (k₂ : K < tp) (Φ : Measure ℝ) (y r u : ℝ) (hp : sharpPacket (vR c) Φ y r)
      (y₀ : ((j+1:ℕ):ℝ)/100-1/100 ≤ y) (y₁ : y ≤ ((j+1:ℕ):ℝ)/100) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) (hr : Real.exp (((K:ℝ)-160)/10+u/10) ≤ r) :
      (1-u)*((dLo (t.at leafLo K (j+1)):ℝ)/2097152000)+u*((dLo (t.at leafLo (K+1) (j+1)):ℝ)/2097152000) ≤ halfPaid Φ := by
    have ja : a ≤ j := by omega
    have jb : j < b := by omega
    have g := Ge.real ja jb k₁ k₂
    have aj : (a:ℝ) ≤ j := by exact_mod_cast ja
    have bj : (j:ℝ)+1 ≤ b := by exact_mod_cast jb
    have a₀ : (0:ℝ) ≤ a := Nat.cast_nonneg a
    have b₁ : (b:ℝ) ≤ 1210 := by exact_mod_cast gb
    have hS : ∀ y ∈ Set.Icc ((j:ℝ)/100) (((j+1:ℕ):ℝ)/100), ∀ x, 0 ≤ x → x ≤ y+1.65 →
        ((pz (kz c) C₀ C₁ kk ke lq m).m+(pz (kz c) C₀ C₁ kk ke lq m).l)*hiA x-y*loB x ≤
          Sx (pz (kz c) C₀ C₁ kk ke lq m).c₀ (pz (kz c) C₀ C₁ kk ke lq m).c₁ (pz (kz c) C₀ C₁ kk ke lq m).k₀ (pz (kz c) C₀ C₁ kk ke lq m).κ x := by
      intro y hy x x₀ x₁
      have := fit_ok P.kk hF y ⟨(div_le_div_of_nonneg_right (by exact_mod_cast ja) (by norm_num)).trans hy.1,hy.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast jb) (by norm_num))⟩ x x₀ x₁
      have e : ((Nat.add (Nat.mul 16 m) lq:ℕ):ℝ)/16 = m+lq/16 := by rw [Nat.add_eq,Nat.mul_eq];push_cast;ring
      rw [e] at this
      exact this
    have y₀ : (j:ℝ)/100 ≤ y := by push_cast at y₀;linarith only [y₀]
    have θ₀ : 0 ≤ 100*y-j := by linarith only [y₀]
    have θ₁ : 100*y-j ≤ 1 := by push_cast at y₁;linarith only [y₁]
    have g₀ : (0:ℝ) ≤ (g8 G K:ℝ)/256 := by positivity
    have g₁ : (g8 G K:ℝ)/256 ≤ 1 := by
      rw [div_le_one (by norm_num)]
      have : ((g8 G K:ℕ):ℝ) ≤ 255 := by exact_mod_cast g8_le G K
      linarith only [this]
    have sq : (a:ℝ)*a+380*a ≤ j*j+380*j := by nlinarith only [aj,a₀]
    have w₁ : 0.4*(z:ℝ) ≤ ((j:ℝ)/100)^2/2+1.9*((j:ℝ)/100) := by
      have : 8000*(z:ℝ) ≤ a*a+380*a := by exact_mod_cast Hh.w₁
      rw [div_pow,pow_two];linarith only [this,sq]
    have w₂ : 0.4*(((z+M+1-J:ℕ):ℝ)-1-z) ≤ ((j:ℝ)/100)^2/2+1.9*((j:ℝ)/100) := by
      have : 8000*(M:ℝ) ≤ a*a+380*a+8000*J := by exact_mod_cast Hh.w₂
      rw [Nat.cast_sub (by omega),div_pow,pow_two];push_cast;linarith only [this,sq]
    have hc₀ : (C₀:ℝ)/2^20 ≤ 2^16 := by
      have : (C₀:ℝ) ≤ 68719476736 := by exact_mod_cast Hh.c₀
      rw [div_le_iff₀ (by positivity)];norm_num at this ⊢;exact_mod_cast this
    have hc₁ : (C₁:ℝ)/2^30*Real.exp ((ke:ℝ)/4*(((j+1:ℕ):ℝ)/100)) ≤ 2^19 := by
      have h₁ : ((exHi (ke*b) 0 400:ℕ):ℝ)*C₁ ≤ 2^209 := by exact_mod_cast Hh.c₁
      have h₂ := exHi_ok (a:=ke*b) (b:=0) (q:=400) (by norm_num) (by have := Nat.mul_le_mul P.ke gb;omega)
      have h₃ : Real.exp ((ke:ℝ)/4*(((j+1:ℕ):ℝ)/100)) ≤ Real.exp ((((ke*b:ℕ):ℝ)-(0:ℕ))/(400:ℕ)) := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left bj (Nat.cast_nonneg (α:=ℝ) ke)
        push_cast;linarith only [this]
      have h₄ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h₃ (show (0:ℝ) ≤ 2^160 by positivity)).trans h₂) (Nat.cast_nonneg (α:=ℝ) C₁)
      have h₅ := h₄.trans h₁
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 2^160 by positivity)
      norm_num at h₅ ⊢
      linarith only [h₅]
    have hs' : ((m:ℝ)+(lq:ℝ)/16)/4+((j+1:ℕ):ℝ)/100/2 ≤ (C₀:ℝ)/2^20 := by
      have : 1048576*(50*(16*(m:ℝ)+lq)+16*b) ≤ 3200*C₀ := by exact_mod_cast Hh.s
      rw [le_div_iff₀ (by positivity)];push_cast;norm_num;linarith only [this,bj]
    have key := low_cell P.ok hT v₀ v₁ (k_ok c C₀ C₁ kk ke lq m) (N':=z+M+1-J) g.a₀ g.hab g.hb g.hb' (by omega) gz g.hz' g.hz₀ g.hM g.hi g.hK g.hK' (Nat.sub_le _ _)
      w₁ w₂ g.hx hc₀ hc₁ hs' hS g₀ g₁ θ₀ θ₁ u₀ u₁ (show y = _ by push_cast;ring) hp hr
    have s₁ := (row₀ K k₁ k₂.le).1
    have s₂ := (row₁ K k₁ k₂.le).1
    have s₃ := (row₀ (K+1) (by omega) k₂).2
    have s₄ := (row₁ (K+1) (by omega) k₂).2
    rw [show Nat.pred (K+1) = K from rfl] at s₃ s₄
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr u₁)) (mul_le_mul_of_nonneg_left ?_ u₀)) key
    · have h₁ := mul_le_mul_of_nonneg_left s₁ (sub_nonneg.mpr θ₁)
      have h₂ := mul_le_mul_of_nonneg_left s₂ θ₀
      linarith only [h₁,h₂]
    have h₁ := mul_le_mul_of_nonneg_left s₃ (sub_nonneg.mpr θ₁)
    have h₂ := mul_le_mul_of_nonneg_left s₄ θ₀
    linarith only [h₁,h₂]
  intro K Φ y r u hK hn hp y₀ y₁ u₀ u₁ hr
  have k₁ : lo ≤ K := by
    refine Nat.le_of_not_gt fun q => ?_
    have z₀ := tw_ok (P:=fun _ x => x = 0) leafLo (Nat.succ a) (lo0 (Nat.succ_pos a)) (fun _ _ _ _ _ _ h => Nat.eq_of_beq_eq_true h) hs hC K (Nat.zero_le K) hK (Nat.zero_le K) q
    have := atLo_anti hg K (show Nat.succ a ≤ j+1 from ha)
    rw [z₀] at this
    exact hn (Nat.le_zero.mp this)
  rcases Nat.lt_or_ge K tp with k₂|k₂
  · exact cell K k₁ k₂ Φ y r u hp y₀ y₁ u₀ u₁ hr
  have dm (K' : ℕ) (h₁ : tp ≤ K') (h₂ : K' ≤ 320) : t.at leafLo K' (j+1) ≤ t.at leafLo tp (j+1) := by
    rcases Nat.lt_or_eq_of_le h₂ with q|rfl
    · rcases Nat.lt_or_eq_of_le h₁ with q'|rfl
      · have d := hD (j+1) ha hb
        rw [domL,force_eq] at d
        exact tw_ok (P:=fun _ x => x ≤ t.at leafLo tp (j+1)) leafLo (j+1) (lo0 (Nat.succ_pos j)) (fun _ _ _ _ _ _ h => le_of_ble h) hs d K' (Nat.zero_le K') q q' q
      exact le_rfl
    rw [h9]
    exact Nat.zero_le _
  have q₁ := dm K k₂ hK.le
  have q₂ := dm (K+1) (by omega) hK
  have ne : t.at leafLo tp (j+1) ≠ 0 := by
    intro e
    rw [e] at q₁
    exact hn (Nat.le_zero.mp q₁)
  have kr : (tp:ℝ) ≤ K := by exact_mod_cast k₂
  have e₁ : ((tp-1:ℕ):ℝ) = tp-1 := by rw [Nat.cast_sub (by omega)];norm_num
  have cl := cell (tp-1) (by omega) (by omega) Φ y r 1 hp y₀ y₁ zero_le_one le_rfl ((Real.exp_le_exp.mpr (by rw [e₁];linarith only [kr,u₀])).trans hr)
  rw [Nat.sub_add_cancel (by omega),dLo_pos ne] at cl
  have p₁ := dLo_le q₁
  have p₂ := dLo_le q₂
  refine le_trans ?_ cl
  have := mul_le_mul_of_nonneg_left p₁ (sub_nonneg.mpr u₁)
  have := mul_le_mul_of_nonneg_left p₂ u₀
  linarith only [this,‹(1-u)*_ ≤ _›]

theorem leafLo_ne {s m N i : ℕ} (h : rowTest s m N = true) (hi : i ≤ m) : leafLo s m N i ≠ 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := rowTest_anti h
  have hv : leafLo s m N i = ent N (i-s) := by
    rw [leafLo,Nat.ble_eq_true_of_le hi];rfl
  rw [hv]
  have := h₃ (i-s) (m-s) (by omega) le_rfl
  omega
theorem leafLo_bot {s m N : ℕ} (hs : 421 ≤ s) (hm : 421 ≤ m) : leafLo s m N 420 = leafLo s m N 421 := by
  rw [leafLo,leafLo,Nat.ble_eq_true_of_le hm,Nat.ble_eq_true_of_le (show 420 ≤ m by omega)]
  rw [Nat.sub_eq,Nat.sub_eq,Nat.sub_eq_zero_of_le hs,Nat.sub_eq_zero_of_le (show 420 ≤ s by omega)]
def shL (s m : ℕ) : Bool := also (Nat.ble 421 s) (also (Nat.ble 421 m) (Nat.ble m 1210))
theorem atLo_bot : ∀ {t : RT} {a b : ℕ}, shp shL t a b = true → ∀ K, t.at leafLo K 420 = t.at leafLo K 421
  | .nil,_,_,_,_ => rfl
  | .leaf s m N,_,_,h,_ => by
    obtain ⟨_,h₂⟩ := also_true h
    obtain ⟨h₁,h₂⟩ := also_true h₂
    obtain ⟨h₂,_⟩ := also_true h₂
    exact leafLo_bot (le_of_ble h₁) (le_of_ble h₂)
  | .node p l r,_,_,h,K => by
    obtain ⟨_,h₂⟩ := also_true h
    obtain ⟨h₁,h₂⟩ := also_true h₂
    change cond (Nat.ble p K) (r.at leafLo K 420) (l.at leafLo K 420) = cond (Nat.ble p K) (r.at leafLo K 421) (l.at leafLo K 421)
    cases Nat.ble p K
    · exact atLo_bot h₁ K
    exact atLo_bot h₂ K

theorem loOK (hg : t.good = true) (hs : shp shL t 0 320 = true) (h0 : ∀ i, t.at leafLo 0 i = 0) (h : ∀ i, 420 < i → i ≤ 1210 → CellLo t c i) : LoOK t c := by
  refine ⟨hg,cols_of (fun K s m N hq hr hK e => ?_) le_rfl hs hg fun _ _ _ _ _ => rfl,h0⟩
  obtain ⟨q₁,q₂⟩ := also_true hq
  obtain ⟨q₂,q₃⟩ := also_true q₂
  have q₂ := le_of_ble q₂
  have q₃ := le_of_ble q₃
  intro Φ y r u hp hy hy' u0 u1 hre i hi
  have hre : Real.exp (((K:ℝ)-160)/10+u/10) ≤ r := by exact_mod_cast hre
  have mono (K j : ℕ) (hj : j ≤ i) : (dLo (t.at leafLo K i):ℝ) ≤ dLo (t.at leafLo K j) := by
    have := atLo_anti hg K hj
    by_cases z : t.at leafLo K j = 0
    · rw [z] at this ⊢
      rw [Nat.le_zero.mp this]
    rw [dLo_pos z]
    exact dLo_le this
  obtain ⟨j,hj⟩ : ∃ j : ℕ, j = ⌈100*y⌉₊ := ⟨_,rfl⟩
  have j₀ : 100*y ≤ j := by rw [hj];exact Nat.le_ceil _
  have j₁ : (j:ℝ) < 100*y+1 := by rw [hj];exact Nat.ceil_lt_add_one (by linarith only [hy])
  have j₂ : j ≤ m := by rw [hj];exact Nat.ceil_le.mpr (by linarith only [hy'])
  have j₃ : j ≤ i := by rw [hj];exact Nat.ceil_le.mpr (by linarith only [hi])
  have j₄ : 420 ≤ j := by
    have : (420:ℝ) ≤ j := by linarith only [j₀,hy]
    exact_mod_cast this
  refine (mixR u0 u1 (mono K j j₃) (mono (K+1) j j₃)).trans ?_
  rcases Nat.lt_or_eq_of_le j₄ with k|rfl
  · exact h j k (by omega) K Φ y r u hK (by rw [e];exact leafLo_ne hr j₂) hp (by linarith only [j₁]) (by linarith only [j₀]) u0 u1 hre
  rw [atLo_bot hs K,atLo_bot hs (K+1)]
  exact h 421 (by norm_num) (by norm_num) K Φ y r u hK (by rw [e];exact leafLo_ne hr q₂) hp (by push_cast;linarith only [hy]) (by push_cast at j₀ ⊢;linarith only [j₀]) u0 u1 hre

end Wits.Gaussian.V14.R17
end
