/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E19ProdDefs
public import WitsBenchmark.W19BaseCell
public import WitsBenchmark.W19Good
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-! What the tests of `E19ProdDefs` say about real numbers: intervals, slopes of Chebyshev series,
row weights, node masses. -/
namespace W19
open Finset
set_option autoImplicit false

/-! ### Intervals: a membership at some marks is an interval at any marks -/
theorem Mem.inside {S S' : Shape} {M : Marks S.L} (M' : Marks S'.L) {x : ℝ} {A W : Q}
    (h : Mem S M 56 x A) (hw : A.inside W = true) : Mem S' M' 56 x W := by
  simp only [Q.inside,Bool.and_eq_true,decide_eq_true_eq,Nat.ble_eq] at hw
  obtain ⟨⟨hb,hc⟩,hr⟩ := hw
  refine ⟨fun _ => 0,fun _ => 0,fun t ht => absurd rfl ht,?_,?_,by simp [norm1],by simp [norm1],?_⟩
  · rw [hb,enc_zero]
  · rw [hc,enc_zero]
  · have h₁ := h.dev
    have h₂ : |((A.a-W.a:ℤ):ℝ)|+(A.dev:ℝ) ≤ W.r := by
      rw [←natAbs_real]
      exact_mod_cast hr
    push_cast at h₂
    have h₃ := abs_sub_le (x*2^56) (A.a:ℝ) (W.a:ℝ)
    simp only [pair,Int.cast_zero,zero_mul,sum_const_zero,add_zero]
    linarith
theorem Q.flat_inside (A : Q) : A.inside A.flat = true := by
  simp [Q.inside,Q.flat]
theorem Mem.flat {S S' : Shape} {M : Marks S.L} (M' : Marks S'.L) {x : ℝ} {A : Q}
    (h : Mem S M 56 x A) : Mem S' M' 56 x A.flat := h.inside M' A.flat_inside

/-! ### Derivative of a Chebyshev series -/
noncomputable def dchebR : ℕ → ℝ → ℝ
  | 0,_ => 0
  | 1,_ => 1
  | n+2,x => 2*(chebR (n+1) x+x*dchebR (n+1) x)-dchebR n x
theorem chebR_deriv (n : ℕ) (x : ℝ) : HasDerivAt (chebR n) (dchebR n x) x := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [show chebR 0 = fun _ => (1:ℝ) from rfl]
    exact hasDerivAt_const x 1
  | one =>
    rw [show chebR 1 = fun y : ℝ => y from rfl]
    exact hasDerivAt_id x
  | more n ih ik =>
    have h := (((hasDerivAt_id x).const_mul 2).mul ik).sub ih
    have e : (fun y => (2*id y)*chebR (n+1) y-chebR n y) = chebR (n+2) := by
      funext y
      rw [chebR]
      rfl
    have e' : 2*1*chebR (n+1) x+2*id x*dchebR (n+1) x-dchebR n x = dchebR (n+2) x := by
      rw [dchebR]
      simp only [id]
      ring
    rw [←e,←e']
    exact h
/-- `∑ T'_{k+i}(x) c_i`. -/
noncomputable def dseriesR (x : ℝ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | _,_,0 => 0
  | k,c,n+1 => c 0*dchebR k x+dseriesR x (k+1) (fun i => c (i+1)) n
theorem seriesR_deriv (n : ℕ) (x : ℝ) (k : ℕ) (c : ℕ → ℝ) :
    HasDerivAt (fun y => seriesR y k c n) (dseriesR x k c n) x := by
  induction n generalizing k c with
  | zero => exact hasDerivAt_const x 0
  | succ n ih =>
    have h := ((chebR_deriv k x).mul_const (c 0)).add (ih (k+1) fun i => c (i+1))
    have e : dchebR k x*c 0+dseriesR x (k+1) (fun i => c (i+1)) n = dseriesR x k c (n+1) := by
      rw [dseriesR]
      ring
    rw [←e]
    exact h

variable {S : Shape} {M : Marks S.L}

theorem slope_ok (hS : S.Fits) (hs : S.s = 56) {x : ℝ} {X : Q} (hx : Mem S M 56 x X) {c : ℕ → ℝ}
    {l : List Q} (hl : HasL S M 56 c l) (k : ℕ) {A B D E O : Q} {o : ℝ}
    (hA : Mem S M 56 (chebR k x) A) (hB : Mem S M 56 (chebR (k+1) x) B)
    (hD : Mem S M 56 (dchebR k x) D) (hE : Mem S M 56 (dchebR (k+1) x) E) (hO : Mem S M 56 o O) :
    Mem S M 56 (o+dseriesR x k c l.length) (S.slope X l A B D E O) := by
  induction l generalizing k c A B D E o O with
  | nil => simpa [dseriesR,Shape.slope] using hO
  | cons P l ih =>
    unfold Shape.slope
    simp only [Q.force_eq]
    have h₁ : Mem S M 56 (chebR (k+2) x) (S.tidy (((S.mul X B).times 2).sub A)) := by
      have h₂ := (((hx.times' hS hs hB).times 2).sub hA).tidy hS
      have h₃ : ((2:ℤ):ℝ)*(x*chebR (k+1) x)-chebR k x = chebR (k+2) x := by
        rw [chebR]
        push_cast
        ring
      rwa [h₃] at h₂
    have h₂ : Mem S M 56 (dchebR (k+2) x) (S.tidy (((B.add (S.mul X E)).times 2).sub D)) := by
      have h₂ := (((hB.add (hx.times' hS hs hE)).times 2).sub hD).tidy hS
      have h₃ : ((2:ℤ):ℝ)*(chebR (k+1) x+x*dchebR (k+1) x)-dchebR k x = dchebR (k+2) x := by
        rw [dchebR]
        push_cast
        ring
      rwa [h₃] at h₂
    have h₃ := hO.add (hl.1.times' hS hs hD)
    have h₄ := ih hl.2 (k+1) hB h₁ hE h₂ h₃
    simp only [List.length_cons,dseriesR]
    rwa [add_assoc] at h₄

variable {G : Geo} {N : Node} {l r d₀ d₁ sh u w : ℝ} {c : ℕ → ℝ}

theorem Geo.slope_ok (hS : S.Fits) (hs : S.s = 56) (hG : GeoOK S M G l r d₀ d₁ sh c)
    (hN : NodeOK N u w) {μ : ℝ} {m : Q} (hm : Mem S M 56 μ m) :
    Mem S M 56 (2*(dseriesR (argR l r μ u) 0 c G.coef.length*(1/(r-l)))) (G.slope S N m) := by
  have hv : Mem S M 56 (argR l r μ u) (G.arg S N m) := by
    have h₁ := (hm.times' hS hs hG.ginv).times 2
    have h₂ : Mem S M 56 u ⟨N.u,0,0,0,0,1⟩ := Mem.const S M 56 (by simpa using hN.hu)
    have h₃ := h₁.add h₂
    have he : ((2:ℤ):ℝ)*(μ*(1/(r-l)))+u = argR l r μ u := by
      unfold argR
      push_cast
      ring
    rwa [he] at h₃
  unfold Geo.slope
  rw [Q.force_eq]
  have h₁ := W19.slope_ok hS hs hv hG.coef 0 (A:=unitQ) (D:=zeroQ) (E:=unitQ)
    (by simpa [chebR] using unitQ_ok S M) (by simpa [chebR] using hv)
    (by simpa [dchebR] using zeroQ_ok S M 56) (by simpa [dchebR] using unitQ_ok S M) (zeroQ_ok S M 56)
  rw [zero_add] at h₁
  have h₂ := (h₁.times' hS hs hG.ginv).times 2
  push_cast at h₂
  exact h₂

theorem slopeTest_ok {x : ℝ} {A : Q} (h : Mem S M 56 x A) (ht : slopeTest A = true) : |x| ≤ 0.06 := by
  unfold slopeTest at ht
  rw [Q.force_eq,Nat.ble_eq] at ht
  have h₁ := h.abs
  have h₂ : (100:ℝ)*A.mag ≤ 6*2^56 := by
    have : ((100*A.mag:ℕ):ℝ) ≤ ((6*ONE:ℕ):ℝ) := by exact_mod_cast ht
    rwa [Nat.cast_mul,Nat.cast_mul,ONE_real,Nat.cast_ofNat,Nat.cast_ofNat] at this
  have h₃ : |x| *2^56 ≤ 0.06*2^56 := by linarith
  exact le_of_mul_le_mul_right h₃ (by positivity)

/-! ### Node masses -/
theorem Geo.mass_ok (hS : S.Fits) (hs : S.s = 56) (hG : GeoOK S M G l r d₀ d₁ sh c)
    (hN : NodeOK N u w) (ci : ℤ) :
    Mem S M 56 (((r+d₁)-(l+d₀))*(w/10)*Real.exp (-0.02*posR l r (mixR d₀ d₁ u) u^2)*Real.exp (-(ci:ℝ)))
      (G.mass S N ci) := by
  have hm := mix_ok hS hG hN
  have hx := (logW_ok hS hs (pos_ok hS hG hN hm)).tidy hS
  have hc : Mem S M 56 (ci:ℝ) ⟨ci*2^56,0,0,0,0,0⟩ := Mem.const S M 56 (by
    push_cast
    norm_num)
  have h := (weight_ok hS hG hN).times' hS hs ((hx.sub hc).gexp hS hs)
  unfold Geo.mass Geo.massAt Geo.logN
  rw [Q.force_eq]
  rwa [sub_eq_add_neg (-0.02*_) (ci:ℝ),Real.exp_add,←mul_assoc] at h

theorem ciOf_le (a : ℤ) : |ciOf a| ≤ 64 := by
  unfold ciOf
  rw [seqZ_eq]
  cases h₁ : decide ((2*a+2^56)/2^57 ≤ -64)
  · cases h₂ : decide (64 ≤ (2*a+2^56)/2^57)
    · have h₁' := of_decide_eq_false h₁
      have h₂' := of_decide_eq_false h₂
      simp only [cond_false]
      rw [abs_le]
      constructor <;> linarith
    · simp only [cond_false,cond_true]
      norm_num
  · simp only [cond_true]
    norm_num

/-- What the mass test says about a nonnegative weight `W`. -/
theorem massFit_ok {W : ℝ} (hW : 0 ≤ W) {B : ℕ} {A : Q} {ci mass dev : ℤ} (hc : |ci| ≤ 64)
    (h : |W*Real.exp (-(ci:ℝ))*2^56-A.a| ≤ (A.dev:ℝ)) (ht : massFit B A ci mass dev = true) :
    0 ≤ mass ∧ |unitR*W-(mass:ℝ)/2^B| ≤ (dev:ℝ)/2^B := by
  simp only [massFit,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨h₁,h₃⟩,h₄⟩ := ht
  have hc' : |((ci*2^56:ℤ):ℝ)| ≤ 2^62 := by
    have h₂ : |ci*2^56| ≤ 64*2^56 := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℤ) < 2^56)]
      exact mul_le_mul_of_nonneg_right hc (by norm_num)
    have h₅ : ((|ci*2^56|:ℤ):ℝ) ≤ ((64*2^56:ℤ):ℝ) := Int.cast_le.mpr h₂
    rw [Int.cast_abs] at h₅
    refine h₅.trans ?_
    norm_num
  have hE := expI_ok hc'
  have he : ((ci*2^56:ℤ):ℝ)/2^56 = ci := by
    push_cast
    ring
  rw [he] at hE
  obtain ⟨hlo,hhi⟩ := hE
  obtain ⟨hN₁,hN₂⟩ := abs_le.mp unit_close
  set lo := (expI (ci*2^56)).lo
  set hi := (expI (ci*2^56)).hi
  set E : ℝ := Real.exp ci*2^60 with hEdef
  set X : ℝ := W*Real.exp (-(ci:ℝ))*2^56 with hXdef
  set V : ℝ := unitR*2^62 with hV
  have hX : unitR*W*2^178 = V*(X*E) := by
    have : Real.exp (-(ci:ℝ))*Real.exp ci = 1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
    calc unitR*W*2^178 = unitR*W*(Real.exp (-(ci:ℝ))*Real.exp ci)*2^178 := by rw [this,mul_one]
      _ = V*(X*E) := by rw [hV,hXdef,hEdef]; ring
  obtain ⟨hX₁,hX₂⟩ := abs_le.mp h
  have hX0 : 0 ≤ X := by positivity
  have r₃ : ((mass:ℝ)-dev)*2^178 ≤ ((unitN:ℝ)-1)*(((A.a-A.dev).toNat:ℕ):ℝ)*lo*2^B := by
    exact_mod_cast h₃
  have r₄ : ((unitN:ℝ)+1)*((A.a:ℝ)+A.dev)*hi*2^B ≤ ((mass:ℝ)+dev)*2^178 := by
    exact_mod_cast h₄
  have hXlo : (((A.a-A.dev).toNat:ℕ):ℝ) ≤ X := by
    rcases le_total 0 (A.a-(A.dev:ℤ)) with h₅ | h₅
    · have h₆ : (((A.a-A.dev).toNat:ℕ):ℝ) = (A.a:ℝ)-A.dev := by
        have := Int.toNat_of_nonneg h₅
        exact_mod_cast this
      rw [h₆]
      linarith
    · rw [Int.toNat_of_nonpos h₅,Nat.cast_zero]
      exact hX0
  have hXhi : X ≤ (A.a:ℝ)+A.dev := by linarith
  have hE0 : 0 ≤ E := by positivity
  have hU1 : (0:ℝ) ≤ (unitN:ℝ)-1 := by norm_num [unitN]
  have hV0 : 0 ≤ V := by linarith
  have l₁ : (((A.a-A.dev).toNat:ℕ):ℝ)*lo ≤ X*E := mul_le_mul hXlo hlo (Nat.cast_nonneg _) hX0
  have l₂ : X*E ≤ ((A.a:ℝ)+A.dev)*hi := mul_le_mul hXhi hhi hE0 (hX0.trans hXhi)
  have l₃ : ((unitN:ℝ)-1)*((((A.a-A.dev).toNat:ℕ):ℝ)*lo) ≤ V*(X*E) :=
    mul_le_mul (by linarith) l₁ (by positivity) hV0
  have l₄ : V*(X*E) ≤ ((unitN:ℝ)+1)*(((A.a:ℝ)+A.dev)*hi) :=
    mul_le_mul (by linarith) l₂ (by positivity) (by linarith)
  have hB : (0:ℝ) < 2^B := by positivity
  have hp : (0:ℝ) < 2^178 := by positivity
  refine ⟨h₁,?_⟩
  have m₁ : ((mass:ℝ)-dev)*2^178 ≤ (unitR*W*2^178)*2^B := by
    refine r₃.trans ?_
    rw [hX,mul_assoc ((unitN:ℝ)-1)]
    exact mul_le_mul_of_nonneg_right l₃ hB.le
  have m₂ : (unitR*W*2^178)*2^B ≤ ((mass:ℝ)+dev)*2^178 := by
    refine le_trans ?_ r₄
    rw [hX,mul_assoc ((unitN:ℝ)+1)]
    exact mul_le_mul_of_nonneg_right l₄ hB.le
  have n₁ : (mass:ℝ)-dev ≤ unitR*W*2^B := le_of_mul_le_mul_right (by linarith) hp
  have n₂ : unitR*W*2^B ≤ (mass:ℝ)+dev := le_of_mul_le_mul_right (by linarith) hp
  have e : unitR*W-(mass:ℝ)/2^B = (unitR*W*2^B-mass)/2^B := by
    field_simp
  rw [e,abs_div,abs_of_pos hB,div_le_div_iff_of_pos_right hB,abs_le]
  constructor <;> linarith

theorem Geo.massTest_ok {B : ℕ} {m d : ℕ → ℤ} (ns : List Node) (k₀ : ℕ)
    (h : G.massTest S B m d k₀ ns = true) (k : ℕ) (hk : k < ns.length) :
    ∃ ci : ℤ, |ci| ≤ 64 ∧ massFit B (G.mass S ns[k] ci) ci (m (k₀+k)) (d (k₀+k)) = true := by
  induction ns generalizing k₀ k with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | cons N ns ih =>
    rw [Geo.massTest,Bool.and_eq_true] at h
    simp only [Q.force_eq,seqZ_eq] at h
    cases k with
    | zero => exact ⟨_,ciOf_le _,h.1⟩
    | succ k =>
      have := ih (k₀+1) h.2 k (by simpa using hk)
      rw [show k₀+1+k = k₀+(k+1) by omega] at this
      exact this

/-! ### Row weights -/
theorem div_up (a : ℕ) {b : ℕ} (hb : 0 < b) : (a:ℝ) ≤ ((a/b+1:ℕ):ℝ)*(b:ℝ) := by
  have h := (Nat.lt_div_mul_add (a:=a) (b:=b) hb).le
  have h₁ : a ≤ (a/b+1)*b := by rwa [Nat.add_mul,Nat.one_mul]
  exact_mod_cast h₁
theorem div_dn (a b : ℕ) : ((a/b:ℕ):ℝ)*(b:ℝ) ≤ (a:ℝ) := by exact_mod_cast Nat.div_mul_le_self a b
theorem fifty : ((50*2^56:ℕ):ℝ) = 50*2^56 := by norm_num
theorem sq_between {x : ℝ} {n d C : ℕ} (hC : 0 < C) (hu : |x| *2^56 ≤ (n:ℝ)+d) (hl : (n:ℝ)-d ≤ |x| *2^56) :
    x^2*2^112 ≤ (((n+d)*(n+d)/C+1:ℕ):ℝ)*(C:ℝ) ∧ (((n-d)*(n-d)/C:ℕ):ℝ)*(C:ℝ) ≤ x^2*2^112 := by
  have hsq : (|x| *2^56)*(|x| *2^56) = x^2*2^112 := by
    rw [←sq_abs x]
    ring
  rw [←hsq]
  constructor
  · refine le_trans ?_ (div_up ((n+d)*(n+d)) hC)
    rw [Nat.cast_mul,Nat.cast_add]
    exact mul_le_mul hu hu (by positivity) (by positivity)
  · refine (div_dn ((n-d)*(n-d)) C).trans ?_
    have h₂ : ((n-d:ℕ):ℝ) ≤ |x| *2^56 := by
      rcases le_total d n with h₃ | h₃
      · rw [Nat.cast_sub h₃]
        exact hl
      · rw [Nat.sub_eq_zero_of_le h₃,Nat.cast_zero]
        positivity
    rw [Nat.cast_mul]
    exact mul_le_mul h₂ h₂ (Nat.cast_nonneg _) (by positivity)

theorem weightTest_ok {x : ℝ} {A : Q} {lam wlo whi : ℕ} (h : |x*2^56-A.a| ≤ (A.dev:ℝ))
    (ht : weightTest A lam wlo whi = true) : 0 < lam ∧
    (wlo:ℝ)/2^36 ≤ unitR/5*Real.exp (-x^2/50)/((lam:ℝ)/(2^132*5^12)) ∧
    unitR/5*Real.exp (-x^2/50)/((lam:ℝ)/(2^132*5^12)) ≤ (whi:ℝ)/2^36 := by
  unfold weightTest at ht
  simp only [seqN_eq,Bool.and_eq_true,decide_eq_true_eq,Nat.ble_eq,Nat.blt_eq] at ht
  obtain ⟨⟨⟨t₁,t₂⟩,t₃⟩,t₄⟩ := ht
  have hp : (0:ℝ) < 2^56 := by positivity
  have hna : (A.a.natAbs:ℝ) = |(A.a:ℝ)| := natAbs_real _
  have hxu : |x| *2^56 ≤ (A.a.natAbs:ℝ)+A.dev := by
    have h₁ := abs_sub_abs_le_abs_sub (x*2^56) (A.a:ℝ)
    rw [abs_mul,abs_of_pos hp] at h₁
    linarith
  have hxl : (A.a.natAbs:ℝ)-A.dev ≤ |x| *2^56 := by
    have h₁ := abs_sub_abs_le_abs_sub (A.a:ℝ) (x*2^56)
    rw [abs_mul,abs_of_pos hp,abs_sub_comm] at h₁
    linarith
  obtain ⟨q₁,q₀⟩ := sq_between (C:=50*2^56) (by norm_num) hxu hxl
  rw [fifty] at q₁ q₀
  generalize (A.a.natAbs+A.dev)*(A.a.natAbs+A.dev)/(50*2^56)+1 = e₁ at t₁ t₃ q₁
  generalize (A.a.natAbs-A.dev)*(A.a.natAbs-A.dev)/(50*2^56) = e₀ at t₄ q₀
  have hE₁ : x^2/50*2^56 ≤ e₁ := by linarith
  have hE₀ : (e₀:ℝ) ≤ x^2/50*2^56 := by linarith
  have h₀₁ : (e₀:ℝ) ≤ e₁ := hE₀.trans hE₁
  have b₁ : |((-(e₁:ℤ):ℤ):ℝ)| ≤ 2^62 := by
    push_cast
    rw [abs_neg,Nat.abs_cast]
    exact_mod_cast t₁
  have b₀ : |((-(e₀:ℤ):ℤ):ℝ)| ≤ 2^62 := by
    push_cast
    rw [abs_neg,Nat.abs_cast]
    exact h₀₁.trans (by exact_mod_cast t₁)
  have g₁ := (expI_ok b₁).1
  have g₀ := (expI_ok b₀).2
  set lo := (expI (-(e₁:ℤ))).lo
  set hi := (expI (-(e₀:ℤ))).hi
  have k₁ : (lo:ℝ) ≤ Real.exp (-x^2/50)*2^60 := by
    refine g₁.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))
    rw [div_le_iff₀ hp]
    push_cast
    linarith
  have k₀ : Real.exp (-x^2/50)*2^60 ≤ hi := by
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)) g₀
    rw [le_div_iff₀ hp]
    push_cast
    linarith
  obtain ⟨u₁,u₂⟩ := abs_le.mp unit_close
  have hu : (0:ℝ) < (unitN:ℝ)-1 := by norm_num [unitN]
  have hl : (0:ℝ) < lam := by exact_mod_cast t₂
  have r₁ : (wlo:ℝ)*lam*(5*2^86) ≤ ((unitN:ℝ)-1)*lo*(2^132*5^12) := by exact_mod_cast t₃
  have r₂ : ((unitN:ℝ)+1)*hi*(2^132*5^12) ≤ (whi:ℝ)*lam*(5*2^86) := by exact_mod_cast t₄
  set E := Real.exp (-x^2/50) with hE
  have hEp : 0 < E := Real.exp_pos _
  have v₁ : ((unitN:ℝ)-1)*lo ≤ (unitR*2^62)*(E*2^60) :=
    mul_le_mul (by linarith) k₁ (Nat.cast_nonneg _) (by linarith)
  have v₂ : (unitR*2^62)*(E*2^60) ≤ ((unitN:ℝ)+1)*hi :=
    mul_le_mul (by linarith) k₀ (by positivity) (by linarith)
  have hD : (0:ℝ) < 2^132*5^12 := by positivity
  have hq : (0:ℝ) < 5*2^122 := by positivity
  have e : unitR/5*E/((lam:ℝ)/(2^132*5^12)) = (unitR*2^62)*(E*2^60)*(2^132*5^12)/(lam*(5*2^122)) := by
    field_simp
    skip
  have e₂ : ∀ y : ℝ, y/2^36 = y*lam*(5*2^86)/(lam*(5*2^122)) := by
    intro y
    field_simp
  have hlq : (0:ℝ) < lam*(5*2^122) := mul_pos hl hq
  refine ⟨t₂,?_,?_⟩
  · rw [e,e₂,div_le_div_iff_of_pos_right hlq]
    exact r₁.trans (mul_le_mul_of_nonneg_right v₁ hD.le)
  · rw [e,e₂,div_le_div_iff_of_pos_right hlq]
    exact (mul_le_mul_of_nonneg_right v₂ hD.le).trans r₂

end W19
