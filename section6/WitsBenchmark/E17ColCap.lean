/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17ColCapT

@[expose] public section

/-! E.17, force columns: the table of remainders and crests is right. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open Adjacent
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option maxRecDepth 20000

theorem hermite_flip (x : ℝ) : ∀ n, |hermite n (-x)| = |hermite n x| := by
  have h : ∀ n, hermite n (-x) = (-1)^n*hermite n x ∧ hermite (n+1) (-x) = (-1)^(n+1)*hermite (n+1) x := by
    intro n
    induction n with
    | zero => constructor <;> simp [hermite]
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      rw [show hermite (n+1+1) (-x) = (-x)*hermite (n+1) (-x)-((n:ℝ)+1)*hermite n (-x) from rfl,
        show hermite (n+1+1) x = x*hermite (n+1) x-((n:ℝ)+1)*hermite n x from rfl,ih.1,ih.2,pow_succ,pow_succ]
      ring
  intro n
  rw [(h n).1,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
theorem hermite_even (n : ℕ) (x : ℝ) : |hermite n x| = |hermite n (|x|)| := by
  rcases abs_cases x with ⟨h,_⟩|⟨h,_⟩
  · rw [h]
  rw [h,hermite_flip]

theorem E_even (x : ℝ) : E x = E |x| := by unfold E;rw [sq_abs]
theorem E_anti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : E y ≤ E x := by
  unfold E
  refine Real.exp_le_exp.mpr ?_
  have := mul_self_le_mul_self hx h
  linarith only [this]
theorem gau_bounds {n : ℕ} (h : n ≤ 16000) :
    E ((n:ℝ)/1000)*340282366920938463463374607431768211456 ≤ (gau n:ℝ)+128 ∧
    (gau n:ℝ)-128 ≤ E ((n:ℝ)/1000)*340282366920938463463374607431768211456 := by
  obtain ⟨a,b⟩ := abs_le.mp (gau_ok h).2
  exact ⟨by linarith only [a],by linarith only [b]⟩

theorem three {P : ℕ → Prop} (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) : ∀ k < 3, P k := by
  intro k hk
  interval_cases k
  exacts [h₀,h₁,h₂]
theorem uTests : ∀ k < 3, uTest k = true := three uTest0 uTest1 uTest2
theorem wTests : ∀ k < 3, wTest k = true := three wTest0 wTest1 wTest2
theorem mTests : ∀ k < 3, mTest k = true := three mTest0 mTest1 mTest2

theorem u_ok {k c : ℕ} (hk : k < 3) (hc : c < 626) {y : ℝ} (h₁ : (c:ℝ)/50 ≤ |y|) (h₂ : |y| ≤ ((c:ℝ)+1)/50) :
    E y*(|hermite (k+6) y|)*340282366920938463463374607431768211456 ≤ (uAt k c:ℝ) := by
  have t := ble_ok (every_ok (uTests k hk) c hc)
  have hb : |(|y|)-((Int.ofNat (20*c+10):ℤ):ℝ)/1000| ≤ ((10:ℕ):ℝ)/1000 := by
    rw [show ((Int.ofNat (20*c+10):ℤ):ℝ) = 20*(c:ℝ)+10 by push_cast;norm_num]
    norm_num
    exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩
  have a := hs_ball hb (k+6)
  have b := (gau_bounds (n:=20*c) (by omega)).1
  have e : E y ≤ E (((20*c:ℕ):ℝ)/1000) := by
    rw [E_even]
    refine E_anti (by positivity) (le_trans (le_of_eq ?_) h₁)
    push_cast
    ring
  rw [hermite_even]
  have t' : (((Int.natAbs (hs (Int.ofNat (20*c+10)) (k+6))+rdN 10 (Int.ofNat (20*c+10)) (k+6):ℕ):ℝ))*((gau (20*c):ℝ)+128) ≤
      (uAt k c:ℝ)*1000^(k+6) := by exact_mod_cast t
  set A := ((Int.natAbs (hs (Int.ofNat (20*c+10)) (k+6))+rdN 10 (Int.ofNat (20*c+10)) (k+6):ℕ):ℝ)
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hp : (0:ℝ) < 1000^(k+6) := by positivity
  rw [le_div_iff₀ hp] at a
  have c₁ := mul_le_mul a ((mul_le_mul_of_nonneg_right e (by norm_num)).trans b)
    (mul_nonneg (E_pos y).le (by norm_num)) hA
  refine le_of_mul_le_mul_right ?_ hp
  refine le_trans (le_of_eq ?_) (c₁.trans t')
  ring

theorem window {j : ℕ} {x v : ℝ} (h₁ : (j:ℝ)/50 ≤ x) (h₂ : x ≤ ((j:ℝ)+1)/50) (hv : |v| ≤ 0.5) :
    ∃ d < 51, ((win j d:ℕ):ℝ)/50 ≤ |x-v| ∧ |x-v| ≤ (((win j d:ℕ):ℝ)+1)/50 := by
  obtain ⟨v₁,v₂⟩ := abs_le.mp hv
  set n := ⌊50*(x-v)⌋
  have f₁ := Int.floor_le (50*(x-v))
  have f₂ := (Int.lt_floor_add_one (50*(x-v))).le
  have hlo : (j:ℤ)-25 ≤ n := Int.le_floor.mpr (by push_cast;linarith only [h₁,v₂])
  have hhi : n ≤ (j:ℤ)+26 := by
    have : (n:ℝ) ≤ ((j+26:ℤ):ℝ) := by push_cast;linarith only [f₁,h₂,v₁]
    exact_mod_cast this
  -- the last point belongs to the cell before
  obtain ⟨m,m₀,m₁,m₂,m₃⟩ : ∃ m : ℤ, (j:ℤ)-25 ≤ m ∧ m ≤ (j:ℤ)+25 ∧ (m:ℝ) ≤ 50*(x-v) ∧ 50*(x-v) ≤ (m:ℝ)+1 := by
    rcases eq_or_lt_of_le hhi with h|h
    · refine ⟨n-1,by omega,by omega,by push_cast;linarith only [f₁],?_⟩
      have : (n:ℝ) = (j:ℝ)+26 := by rw [h];push_cast;ring
      push_cast
      linarith only [this,h₂,v₁]
    exact ⟨n,hlo,by omega,f₁,f₂⟩
  refine ⟨(m-((j:ℤ)-25)).toNat,by omega,?_⟩
  have hd : (((m-((j:ℤ)-25)).toNat:ℕ):ℤ) = m-((j:ℤ)-25) := Int.toNat_of_nonneg (by omega)
  set d := (m-((j:ℤ)-25)).toNat
  unfold win
  rcases hb : Nat.ble 25 (j+d) with _|_
  · have hlt : j+d < 25 := by
      by_contra h
      rw [Nat.ble_eq_true_of_le (not_lt.mp h)] at hb
      exact absurd hb (by decide)
    change (((24-(j+d):ℕ):ℝ))/50 ≤ _ ∧ _ ≤ (((24-(j+d):ℕ):ℝ)+1)/50
    have e : ((24-(j+d):ℕ):ℝ) = -(m:ℝ)-1 := by
      have : ((24-(j+d):ℕ):ℤ) = -m-1 := by omega
      exact_mod_cast this
    have hm : (m:ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    rw [e,abs_of_nonpos (by linarith only [m₃,hm])]
    exact ⟨by linarith only [m₃],by linarith only [m₂]⟩
  have hge := ble_ok hb
  change (((j+d-25:ℕ):ℝ))/50 ≤ _ ∧ _ ≤ (((j+d-25:ℕ):ℝ)+1)/50
  have e : ((j+d-25:ℕ):ℝ) = (m:ℝ) := by
    have : ((j+d-25:ℕ):ℤ) = m := by omega
    exact_mod_cast this
  have hm : (0:ℝ) ≤ m := by exact_mod_cast (by omega : 0 ≤ m)
  rw [e,abs_of_nonneg (by linarith only [m₂,hm])]
  exact ⟨by linarith only [m₂],by linarith only [m₃]⟩

theorem win_lt {j d : ℕ} (hj : j < 600) (hd : d < 51) : win j d < 626 := by
  unfold win
  cases Nat.ble 25 (j+d)
  · change 24-(j+d) < 626;omega
  change j+d-25 < 626;omega

theorem translated_E (m : ℕ) (x v : ℝ) : Adjacent.translated m x v*E x = hermite m (x-v)*E (x-v) := by
  unfold Adjacent.translated E
  rw [mul_assoc,←Real.exp_add]
  congr 2
  ring

/-- The remainder on one cell of `|x|`. -/
theorem rem_cell {j k : ℕ} (hj : j < 600) (hk : k < 3) {x : ℝ} (h₁ : (j:ℝ)/50 ≤ |x|) (h₂ : |x| ≤ ((j:ℝ)+1)/50) :
    Rem k x ((f56 (capE (j+1)) k:ℝ)/16777216) := by
  intro v hv
  have pos : ∀ x v : ℝ, (j:ℝ)/50 ≤ x → x ≤ ((j:ℝ)+1)/50 → |v| ≤ 0.5 →
      E (x-v)*|hermite (k+6) (x-v)| ≤ 11520*((f56 (capE (j+1)) k:ℝ)/16777216)*E x := by
    intro x v h₁ h₂ hv
    obtain ⟨d,hd,w₁,w₂⟩ := window h₁ h₂ hv
    have u := u_ok hk (win_lt hj hd) w₁ w₂
    have t := every_ok (wTests k hk) j hj
    rw [seqN_eq] at t
    have t := ble_ok (every_ok t d hd)
    have g := (gau_bounds (n:=20*(j+1)) (by omega)).2
    have e : E (((20*(j+1):ℕ):ℝ)/1000) ≤ E x := by
      refine E_anti (le_trans (by positivity) h₁) (h₂.trans (le_of_eq ?_))
      push_cast
      ring
    have t' : (uAt k (win j d):ℝ)*16777216 ≤ 11520*(f56 (capE (j+1)) k:ℝ)*((gau (20*(j+1))-128:ℕ):ℝ) := by exact_mod_cast t
    rcases Nat.lt_or_ge (gau (20*(j+1))) 128 with hh|hh
    · rw [Nat.sub_eq_zero_of_le hh.le,Nat.cast_zero,mul_zero] at t'
      have h₃ : E (x-v)*|hermite (k+6) (x-v)| ≤ 0 := by linarith only [t',u]
      exact h₃.trans (mul_nonneg (by positivity) (E_pos x).le)
    rw [Nat.cast_sub hh] at t'
    have hc : (0:ℝ) ≤ 11520*(f56 (capE (j+1)) k:ℝ) := by positivity
    have m := mul_le_mul_of_nonneg_left (g.trans (mul_le_mul_of_nonneg_right e (by norm_num))) hc
    push_cast at t'
    linarith only [u,t',m]
  have main : E (x-v)*|hermite (k+6) (x-v)| ≤ 11520*((f56 (capE (j+1)) k:ℝ)/16777216)*E x := by
    rcases abs_cases x with ⟨h,_⟩|⟨h,_⟩
    · rw [h] at h₁ h₂
      exact pos x v h₁ h₂ hv
    rw [h] at h₁ h₂
    have := pos (-x) (-v) h₁ h₂ (by rwa [abs_neg])
    rw [show -x- -v = -(x-v) by ring,hermite_flip,E_even (-(x-v)),abs_neg,←E_even,E_even (-x),abs_neg,←E_even] at this
    exact this
  refine le_of_mul_le_mul_right ?_ (E_pos x)
  rw [←abs_of_pos (E_pos x),←abs_mul,translated_E,abs_mul,abs_of_pos (E_pos _),abs_of_pos (E_pos _),mul_comm]
  exact main

theorem crest_mono {x y : ℝ} (h : |x| ≤ y) : crest x ≤ crest y := by
  have hy : 0 ≤ y := (abs_nonneg x).trans h
  unfold crest
  rw [abs_of_nonneg hy]
  have h₁ := Real.add_one_le_exp (y/2-|x|/2)
  have h₂ : exp (y/2) = exp (|x|/2)*exp (y/2-|x|/2) := by rw [←Real.exp_add];congr 1;ring
  have h₃ : 1 ≤ exp (|x|/2) := Real.one_le_exp (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (|x|/2)).le
  have h₅ := mul_nonneg (sub_nonneg.mpr h₃) (show 0 ≤ y/2-|x|/2 by linarith only [h])
  rw [←h₂] at h₄
  linarith only [h₄,h₅]

theorem crest_cell {j : ℕ} (hj : j < 600) {x : ℝ} (h : |x| ≤ ((j:ℝ)+1)/50) :
    crest x ≤ (f56 (capE (j+1)) 3:ℝ)/16777216 := by
  refine (crest_mono h).trans ?_
  have hj0 : (0:ℝ) ≤ ((j:ℝ)+1)/50 := by positivity
  obtain ⟨t₁,t₂⟩ := and_split (every_ok cTest' j hj)
  have t₁ := ble_ok t₁
  have t₂ := ble_ok t₂
  have n := nexp_ok (N:=320000*(j+1)) (by omega)
  unfold At at n
  have hx : exp (-(((320000*(j+1):ℕ):ℝ)/32000000)) = (exp (((j:ℝ)+1)/50/2))⁻¹ := by
    rw [←Real.exp_neg,show -(((320000*(j+1):ℕ):ℝ)/32000000) = -(((j:ℝ)+1)/50/2) by push_cast;ring]
  rw [hx] at n
  have n := (abs_le.mp n).2
  unfold crest
  rw [abs_of_nonneg hj0]
  have hX := Real.exp_pos (((j:ℝ)+1)/50/2)
  set X := exp (((j:ℝ)+1)/50/2)
  set D := 25000*f56 (capE (j+1)) 3+16777216*(1100+11*(j+1))-25000*16777216 with hD
  have eD : (D:ℝ) = 25000*(f56 (capE (j+1)) 3:ℝ)+16777216*(1100+11*((j:ℝ)+1))-25000*16777216 := by
    rw [hD,Nat.cast_sub t₂]
    push_cast
    ring
  have hD0 : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have t' : (16777216*1100*6277101735386680763835789423207666416102355444464034512896:ℝ) ≤
      (D:ℝ)*((nexp (320000*(j+1))-17280000000:ℕ):ℝ) := by exact_mod_cast t₁
  have n' : ((nexp (320000*(j+1))-17280000000:ℕ):ℝ) ≤ 6277101735386680763835789423207666416102355444464034512896*X⁻¹ := by
    rcases Nat.lt_or_ge (nexp (320000*(j+1))) 17280000000 with hh|hh
    · rw [Nat.sub_eq_zero_of_le hh.le,Nat.cast_zero]
      positivity
    rw [Nat.cast_sub hh]
    push_cast
    linarith only [n]
  have m := t'.trans (mul_le_mul_of_nonneg_left n' hD0)
  have m' := mul_le_mul_of_nonneg_right m hX.le
  rw [show (D:ℝ)*(6277101735386680763835789423207666416102355444464034512896*X⁻¹)*X =
    D*6277101735386680763835789423207666416102355444464034512896 by
      rw [mul_assoc,inv_mul_cancel_right₀ hX.ne']] at m'
  rw [le_div_iff₀ (by norm_num)]
  linarith only [m',eD]

theorem cap_mono {k : ℕ} (hk : k < 3) : ∀ {i j : ℕ}, 1 ≤ i → i ≤ j → j ≤ 600 → f56 (capE i) k ≤ f56 (capE j) k := by
  intro i j hi h
  induction h with
  | refl => intro _;exact le_rfl
  | step h ih =>
    rename_i m
    have hm : i ≤ m := h
    intro hj
    refine (ih (by omega)).trans ?_
    have t := ble_ok (every_ok (mTests k hk) m (by omega))
    have : Nat.beq m 0 = false := by cases m with
      | zero => omega
      | succ m => rfl
    rw [this] at t
    exact t

theorem capE_zero : capE 0 = capE 1 := beq_get zTest'

/-- The table entry `i` is right for `|x| ≤ i/50`. -/
theorem cap_ok {i : ℕ} (hi : i ≤ 600) : Cap ((i:ℝ)/50) (fun j => f56 (capE i) j) := by
  have key : ∀ i : ℕ, 1 ≤ i → i ≤ 600 → Cap ((i:ℝ)/50) (fun j => f56 (capE i) j) := by
    intro i h₁ hi x hx
    constructor
    · intro k hk
      obtain ⟨j,hj,c₁,c₂⟩ : ∃ j, j+1 ≤ i ∧ (j:ℝ)/50 ≤ |x| ∧ |x| ≤ ((j:ℝ)+1)/50 := by
        have f₁ := Nat.floor_le (show 0 ≤ 50*|x| by positivity)
        have f₂ := (Nat.lt_floor_add_one (50*|x|)).le
        rcases Nat.lt_or_ge ⌊50*|x|⌋₊ i with h|h
        · exact ⟨⌊50*|x|⌋₊,h,by linarith only [f₁],by linarith only [f₂]⟩
        refine ⟨i-1,by omega,?_,?_⟩ <;> rw [Nat.cast_sub h₁]
        · have : (i:ℝ) ≤ (⌊50*|x|⌋₊:ℝ) := by exact_mod_cast h
          push_cast
          linarith only [this,f₁]
        push_cast
        linarith only [hx]
      intro v hv
      refine (rem_cell (by omega) hk c₁ c₂ v hv).trans ?_
      have : (f56 (capE (j+1)) k:ℝ) ≤ f56 (capE i) k := by exact_mod_cast cap_mono hk (by omega) hj hi
      change _ ≤ 11520*((f56 (capE i) k:ℝ)/16777216)
      linarith only [this]
    obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
    exact crest_cell (by omega) (by push_cast at hx;exact hx)
  rcases Nat.eq_zero_or_pos i with rfl|h
  · rw [capE_zero]
    intro x hx
    exact key 1 le_rfl (by norm_num) x (hx.trans (by norm_num))
  exact key i h hi
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
