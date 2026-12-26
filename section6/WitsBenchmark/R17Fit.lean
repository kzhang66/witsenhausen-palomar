/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17UpOne

@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 16: two exponentials above the excess of the near packet,
certified on cells of width 1/128 for a whole band of gaps; tables from literals. -/
open Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData Inward.Reach.Joint.CutData.Sweep Inward.Reach.Joint.CutData.Sweep.Light.Risk Adjacent
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 100000

def dn (a b : ℕ) : ℕ := Nat.shiftRight (Nat.mul a b) 60
theorem dn_ok {A B K : ℝ} {a b : ℕ} (hA : (a:ℝ) ≤ A*K) (hB : (b:ℝ) ≤ B*2^60) (AK : 0 ≤ A*K) : (dn a b:ℝ) ≤ A*B*K := by
  have h₁ := shr_lo (Nat.mul a b) 60
  rw [show ((Nat.mul a b:ℕ):ℝ) = a*b from Nat.cast_mul a b,le_div_iff₀ (by positivity)] at h₁
  have h₂ := mul_le_mul hA hB (Nat.cast_nonneg b) AK
  refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 2^60 by positivity)
  exact h₁.trans (h₂.trans (le_of_eq (by ring)))

/-- `M/16*H+y*(P-N) ≤ S` for both ends of the band. -/
def fg (M ia ib H P N S : ℕ) : Bool := Nat.ble (Nat.add (Nat.mul (Nat.mul 100 M) H) (Nat.mul (Nat.mul 16 ib) (Nat.sub P N)))
  (Nat.add (Nat.mul 1600 S) (Nat.mul (Nat.mul 16 ia) (Nat.sub N P)))
theorem fg_ok {M ia ib H P N S : ℕ} (h : fg M ia ib H P N S = true) : 100*M*(H:ℝ)+16*ib*((P-N:ℕ):ℝ) ≤ 1600*(S:ℝ)+16*ia*((N-P:ℕ):ℝ) := by
  have h : 100*M*H+16*ib*(P-N) ≤ 1600*S+16*ia*(N-P) := le_of_ble h
  exact_mod_cast h
def hm (j h : ℕ) : ℕ := Nat.add (Nat.mul (Nat.add j 33) 9007199254740992) (Nat.sub h (Nat.add 2305843009213693952 (Nat.mul (Nat.add j 33) 9007199254740992)))
def n1 (j : ℕ) : ℕ := Nat.mul (Nat.mul (Nat.sub j 32) (Nat.sub j 32)) 35184372088832
def n2 (j r : ℕ) : ℕ := Nat.add (Nat.mul j 18014398509481984) r
/-- One cell. -/
def fc (M ia ib j a b h : ℕ) : Bool := fg M ia ib (hm j h) 576460752303423488 (n1 j) (Nat.add a b)
def fd (M ia ib j a b h r : ℕ) : Bool := fg M ia ib (hm j h) 4611686018427387904 (n2 j r) (Nat.add a b)

structure FS (c₀ c₁ k₀ κ : ℝ) (j a b h r : ℕ) : Prop where
  a : (a:ℝ) ≤ c₀*Real.exp (-k₀*((j+1)/128))*2^60
  b : (b:ℝ) ≤ c₁*Real.exp (κ*(j/128))*2^60
  h : 2*Real.exp ((j+1)/128/2-1/8)*2^60 ≤ h
  r : (r:ℝ) ≤ 4*Real.exp (-(j/128)/2-1/8)*2^60

theorem fc_ok {c₀ c₁ k₀ κ x y : ℝ} {M ia ib j a b h r : ℕ} (s : FS c₀ c₁ k₀ κ j a b h r) (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (hk : 0 ≤ k₀) (hκ : 0 ≤ κ)
    (t : fc M ia ib j a b h = true) (t' : fd M ia ib j a b h r = true) (y₀ : (ia:ℝ)/100 ≤ y) (y₁ : y ≤ (ib:ℝ)/100) (x₀ : (j:ℝ)/128 ≤ x) (x₁ : x ≤ ((j:ℝ)+1)/128) :
    (M:ℝ)/16*hiA x-y*loB x ≤ Sx c₀ c₁ k₀ κ x := by
  have hx : 0 ≤ x := le_trans (by positivity) x₀
  have M₀ : (0:ℝ) ≤ M := Nat.cast_nonneg M
  obtain ⟨H,hH,b₁⟩ : ∃ H : ℕ, hm j h = H ∧
      hiA x*2^60 ≤ H := by
    refine ⟨_,rfl,?_⟩
    unfold hm
    refine (mul_le_mul_of_nonneg_right (hiA_mono x₁) (by positivity)).trans ?_
    have k := sub_real h (Nat.add 2305843009213693952 (Nat.mul (Nat.add j 33) 9007199254740992))
    have k₂ : (0:ℝ) ≤ (Nat.sub h (Nat.add 2305843009213693952 (Nat.mul (Nat.add j 33) 9007199254740992)):ℕ) := Nat.cast_nonneg _
    rw [Nat.add_eq,Nat.cast_add]
    have k₃ : ((Nat.mul (Nat.add j 33) 9007199254740992:ℕ):ℝ) = (j+33)*9007199254740992 := by rw [Nat.mul_eq,Nat.add_eq];push_cast;rfl
    have k₄ : ((Nat.add 2305843009213693952 (Nat.mul (Nat.add j 33) 9007199254740992):ℕ):ℝ) = 2305843009213693952+(j+33)*9007199254740992 := by rw [Nat.add_eq,Nat.cast_add,k₃];norm_num
    rw [k₄] at k
    rw [k₃]
    unfold hiA
    rw [max_mul_of_nonneg _ _ (by positivity)]
    refine max_le ?_ ?_
    · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right k₂)
      ring
    linarith only [k,s.h]
  have b₂ : (a:ℝ)+b ≤ Sx c₀ c₁ k₀ κ x*2^60 := by
    have h₂ := s.a.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (show -k₀*((j+1)/128) ≤ -k₀*x by linarith only [mul_le_mul_of_nonneg_left x₁ hk])) h₀) (by positivity))
    have h₃ := s.b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left x₀ hκ)) h₁) (by positivity))
    unfold Sx
    linarith only [h₂,h₃]
  have t := fg_ok t
  have t' := fg_ok t'
  rw [hH] at t t'
  have cs : ((Nat.add a b:ℕ):ℝ) = a+b := by rw [Nat.add_eq,Nat.cast_add]
  rw [cs] at t t'
  have key (V : ℝ) (P N : ℕ) (hV : V*2^60 ≤ (P:ℝ)-N) (tt : 100*M*(H:ℝ)+16*ib*((P-N:ℕ):ℝ) ≤ 1600*((a:ℝ)+b)+16*ia*((N-P:ℕ):ℝ)) :
      (M:ℝ)/16*hiA x+y*V ≤ Sx c₀ c₁ k₀ κ x := by
    have q₁ : y*(((P-N:ℕ):ℝ)-((N-P:ℕ):ℝ)) ≤ (ib:ℝ)/100*((P-N:ℕ):ℝ)-(ia:ℝ)/100*((N-P:ℕ):ℝ) := by
      have h₂ := mul_le_mul_of_nonneg_right y₁ (Nat.cast_nonneg (α:=ℝ) (P-N))
      have h₃ := mul_le_mul_of_nonneg_right y₀ (Nat.cast_nonneg (α:=ℝ) (N-P))
      linarith only [h₂,h₃]
    have q₂ : ((P-N:ℕ):ℝ)-((N-P:ℕ):ℝ) = (P:ℝ)-N := by
      rcases le_total P N with hh|hh
      · rw [Nat.sub_eq_zero_of_le hh,Nat.cast_sub hh];push_cast;ring
      rw [Nat.sub_eq_zero_of_le hh,Nat.cast_sub hh];push_cast;ring
    rw [q₂] at q₁
    have y₂ : 0 ≤ y := le_trans (by positivity) y₀
    have q₃ := mul_le_mul_of_nonneg_left hV y₂
    have q₄ := mul_le_mul_of_nonneg_left b₁ M₀
    refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 1600*2^60 by positivity)
    linarith only [q₁,q₃,q₄,tt,b₂]
  have w : -loB x ≤ -loB ((j:ℝ)/128) := neg_le_neg (loB_mono (by positivity) x₀)
  have y₂ : 0 ≤ y := le_trans (by positivity) y₀
  have w' := mul_le_mul_of_nonneg_left w y₂
  suffices hh : (M:ℝ)/16*hiA x+y*(-loB ((j:ℝ)/128)) ≤ Sx c₀ c₁ k₀ κ x by linarith only [hh,w']
  unfold loB
  rcases min_choice ((max ((j:ℝ)/128-1/4) 0)^2/2-1/2) (4*(Real.exp (-((j:ℝ)/128)/2-1/8)-1+(j:ℝ)/128/2)) with e|e
  · rw [e]
    refine key _ _ _ ?_ t
    have : max ((j:ℝ)/128-1/4) 0 = ((j-32:ℕ):ℝ)/128 := by
      rcases le_total j 32 with hh|hh
      · rw [Nat.sub_eq_zero_of_le hh,max_eq_right]
        · simp
        have : (j:ℝ) ≤ 32 := by exact_mod_cast hh
        linarith only [this]
      rw [Nat.cast_sub hh,max_eq_left]
      · push_cast;ring
      have : (32:ℝ) ≤ j := by exact_mod_cast hh
      linarith only [this]
    have c : ((n1 j:ℕ):ℝ) = ((j-32:ℕ):ℝ)*((j-32:ℕ):ℝ)*35184372088832 := by
      rw [n1,Nat.mul_eq,Nat.mul_eq,Nat.sub_eq,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    rw [this,c]
    generalize ((j-32:ℕ):ℝ) = w
    rw [Nat.cast_ofNat]
    exact le_of_eq (by ring)
  rw [e]
  refine key _ _ _ ?_ t'
  have c : ((n2 j r:ℕ):ℝ) = j*18014398509481984+r := by
    rw [n2,Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have := s.r
  rw [c,Nat.cast_ofNat]
  linarith only [this]

def fpG (f : ℕ → ℕ → ℕ → ℕ → Bool) (g : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (e₁ e₂ e₃ e₄ n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih j a b h r => Bool.rec false (Bool.rec false (ih (Nat.succ j) (dn a e₁) (dn b e₂) (up h e₃) (dn r e₄)) (g j a b h r)) (f j a b h)) n
theorem fpG_succ (f : ℕ → ℕ → ℕ → ℕ → Bool) (g : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (e₁ e₂ e₃ e₄ n j a b h r : ℕ) : fpG f g e₁ e₂ e₃ e₄ (n+1) j a b h r =
    Bool.rec false (Bool.rec false (fpG f g e₁ e₂ e₃ e₄ n (Nat.succ j) (dn a e₁) (dn b e₂) (up h e₃) (dn r e₄)) (g j a b h r)) (f j a b h) := rfl
/-- The pass over the cells. -/
def fp (M ia ib e₁ e₂ e₃ e₄ n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ _ _ _ => true)
    (fun _ ih j a b h r => Bool.rec false (Bool.rec false (ih (Nat.succ j) (dn a e₁) (dn b e₂) (up h e₃) (dn r e₄)) (fd M ia ib j a b h r)) (fc M ia ib j a b h)) n
theorem fp_eq (M ia ib e₁ e₂ e₃ e₄ n : ℕ) : fp M ia ib e₁ e₂ e₃ e₄ n = fpG (fc M ia ib) (fd M ia ib) e₁ e₂ e₃ e₄ n := rfl
theorem fp_succ (M ia ib e₁ e₂ e₃ e₄ n j a b h r : ℕ) : fp M ia ib e₁ e₂ e₃ e₄ (n+1) j a b h r =
    Bool.rec false (Bool.rec false (fp M ia ib e₁ e₂ e₃ e₄ n (Nat.succ j) (dn a e₁) (dn b e₂) (up h e₃) (dn r e₄)) (fd M ia ib j a b h r)) (fc M ia ib j a b h) := by
  rw [fp_eq,fp_eq]
  exact fpG_succ (fc M ia ib) (fd M ia ib) e₁ e₂ e₃ e₄ n j a b h r
theorem FS.next {c₀ c₁ k₀ κ : ℝ} {j a b h r e₁ e₂ e₃ e₄ : ℕ} (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁)
    (g₁ : (e₁:ℝ) ≤ Real.exp (-k₀/128)*2^60) (g₂ : (e₂:ℝ) ≤ Real.exp (κ/128)*2^60) (g₃ : Real.exp (1/256)*2^60 ≤ e₃) (g₄ : (e₄:ℝ) ≤ Real.exp (-(1/256))*2^60)
    (s : FS c₀ c₁ k₀ κ j a b h r) : FS c₀ c₁ k₀ κ (Nat.succ j) (dn a e₁) (dn b e₂) (up h e₃) (dn r e₄) := by
  constructor
  · refine (dn_ok s.a g₁ (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc c₀ (Real.exp _) (Real.exp _),←Real.exp_add];congr 3;push_cast;ring
  · refine (dn_ok s.b g₂ (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc c₁ (Real.exp _) (Real.exp _),←Real.exp_add];congr 3;push_cast;ring
  · refine le_trans (le_of_eq ?_) (up_ok s.h g₃ (by positivity) (by positivity) (Real.exp_pos _).le)
    rw [mul_assoc 2 (Real.exp _) (Real.exp _),←Real.exp_add];congr 3;push_cast;ring
  refine (dn_ok s.r g₄ (by positivity)).trans (le_of_eq ?_)
  rw [mul_assoc 4 (Real.exp _) (Real.exp _),←Real.exp_add];congr 3;push_cast;ring
theorem fp_ok {c₀ c₁ k₀ κ : ℝ} {M ia ib e₁ e₂ e₃ e₄ : ℕ} (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁)
    (g₁ : (e₁:ℝ) ≤ Real.exp (-k₀/128)*2^60) (g₂ : (e₂:ℝ) ≤ Real.exp (κ/128)*2^60) (g₃ : Real.exp (1/256)*2^60 ≤ e₃) (g₄ : (e₄:ℝ) ≤ Real.exp (-(1/256))*2^60) :
    ∀ {n j a b h r : ℕ}, FS c₀ c₁ k₀ κ j a b h r → fp M ia ib e₁ e₂ e₃ e₄ n j a b h r = true → ∀ i, j ≤ i → i < j+n →
      ∃ a b h r, FS c₀ c₁ k₀ κ i a b h r ∧ fc M ia ib i a b h = true ∧ fd M ia ib i a b h r = true
  | 0,j,_,_,_,_,_,_,i,hi,hi' => absurd hi' (by omega)
  | n+1,j,a,b,h,r,s,t,i,hi,hi' => by
    rw [fp_succ] at t
    rcases t₁ : fc M ia ib j a b h with _|_
    · rw [t₁] at t;exact absurd t (by simp)
    rw [t₁] at t
    rcases t₂ : fd M ia ib j a b h r with _|_
    · rw [t₂] at t;exact absurd t (by simp)
    rw [t₂] at t
    rcases Nat.eq_or_lt_of_le hi with rfl|hj
    · exact ⟨a,b,h,r,s,t₁,t₂⟩
    exact fp_ok h₀ h₁ g₁ g₂ g₃ g₄ (j:=Nat.succ j) (s.next h₀ h₁ g₁ g₂ g₃ g₄) t i hj (by omega)

/-- Test of a band of gaps `[ia/100,ib/100]`. -/
def fit (M ia ib C₀ C₁ kk ke n : ℕ) : Bool :=
  also (Nat.ble (Nat.mul 32 (Nat.add ib 165)) (Nat.mul 25 n))
  (force (Nat.shiftRight (exLo 0 kk 512) 100) fun e₁ => force (Nat.shiftRight (exLo ke 0 512) 100) fun e₂ =>
  force (dc (exHi 1 0 256) 1 S100) fun e₃ => force (Nat.shiftRight (exLo 0 1 256) 100) fun e₄ =>
  force (Nat.shiftRight (Nat.mul (exLo 0 kk 512) C₀) 120) fun a => force (dc (exHi 0 31 256) 2 S100) fun h => force (Nat.shiftRight (exLo 0 1 8) 98) fun r =>
    fp M ia ib e₁ e₂ e₃ e₄ n 0 a (Nat.shiftLeft C₁ 30) h r)

theorem exs {a b q s : ℕ} {x : ℝ} (hq : 0 < q) (hp : b ≤ 1000*q+a) (hx : ((a:ℝ)-b)/q = x) (hs : s ≤ 160) :
    ((Nat.shiftRight (exLo a b q) s:ℕ):ℝ) ≤ Real.exp x*2^(160-s) := by
  have h₁ := shr_lo (exLo a b q) s
  have h₂ := exLo_ok (a:=a) (b:=b) hq hp
  rw [hx] at h₂
  refine h₁.trans ?_
  rw [div_le_iff₀ (by positivity),mul_assoc,←pow_add,Nat.sub_add_cancel hs]
  exact h₂

theorem fit_ok {M ia ib C₀ C₁ kk ke n : ℕ} (hk : kk ≤ 12) (H : fit M ia ib C₀ C₁ kk ke n = true) :
    ∀ y ∈ Set.Icc ((ia:ℝ)/100) ((ib:ℝ)/100), ∀ x, 0 ≤ x → x ≤ y+1.65 → (M:ℝ)/16*hiA x-y*loB x ≤ Sx (C₀/2^20) (C₁/2^30) (kk/4) (ke/4) x := by
  intro y hy x x₀ x₁
  obtain ⟨H₀,H⟩ := also_true H
  simp only [force_eq] at H
  have H₀ : ((32*(ib+165):ℕ):ℝ) ≤ ((25*n:ℕ):ℝ) := Nat.cast_le.mpr (le_of_ble H₀)
  push_cast at H₀
  have c₀ : (0:ℝ) ≤ C₀/2^20 := by positivity
  have c₁ : (0:ℝ) ≤ C₁/2^30 := by positivity
  have F : FS (C₀/2^20) (C₁/2^30) (kk/4) (ke/4) 0 (Nat.shiftRight (Nat.mul (exLo 0 kk 512) C₀) 120) (Nat.shiftLeft C₁ 30) (dc (exHi 0 31 256) 2 S100) (Nat.shiftRight (exLo 0 1 8) 98) := by
    constructor
    · have h₁ := shr_lo (Nat.mul (exLo 0 kk 512) C₀) 120
      have h₂ := exLo_ok (a:=0) (b:=kk) (q:=512) (by norm_num) (by omega)
      rw [Nat.mul_eq,Nat.cast_mul] at h₁
      refine h₁.trans ?_
      rw [div_le_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)).trans (le_of_eq ?_)
      have : -((kk:ℝ)/4)*(((0:ℕ):ℝ)+1)/128 = (((0:ℕ):ℝ)-kk)/((512:ℕ):ℝ) := by push_cast;ring
      rw [←mul_div_assoc,this]
      ring
    · rw [shl_eq]
      simp only [Nat.cast_zero,zero_div,mul_zero,Real.exp_zero]
      exact le_of_eq (by ring)
    · exact dc_ok S_pos (Y:=Real.exp ((((0:ℕ):ℝ)+1)/128/2-1/8)) (ex_at (by norm_num) (by norm_num) (by push_cast;norm_num)) (by rw [S100_eq];push_cast;ring)
    refine (exs (x:=-(((0:ℕ):ℝ)/128)/2-1/8) (by norm_num) (by norm_num) (by push_cast;norm_num) (by norm_num)).trans (le_of_eq ?_)
    ring
  have xn : x*128 ≤ n := by linarith only [H₀,x₁,hy.2]
  obtain ⟨j,j₀,j₁,j₂⟩ : ∃ j : ℕ, (j:ℝ) ≤ x*128 ∧ x*128 ≤ j+1 ∧ j < 0+n := by
    rcases Nat.lt_or_ge ⌊x*128⌋₊ n with q|q
    · exact ⟨_,Nat.floor_le (by positivity),(Nat.lt_floor_add_one _).le,by omega⟩
    have n₀ : 0 < n := by
      have : (0:ℝ) < n := by linarith only [H₀,Nat.cast_nonneg (α:=ℝ) ib]
      exact_mod_cast this
    have e : ((n-1:ℕ):ℝ) = n-1 := by rw [Nat.cast_sub n₀];norm_num
    have q' : (n:ℝ) ≤ ⌊x*128⌋₊ := Nat.cast_le.mpr q
    have f := Nat.floor_le (show 0 ≤ x*128 by positivity)
    exact ⟨n-1,by rw [e];linarith only [q',f],by rw [e];linarith only [xn],by omega⟩
  obtain ⟨a,b,h,r,s,t,t'⟩ := fp_ok c₀ c₁
    ((exs (x:=-((kk:ℝ)/4)/128) (by norm_num) (by omega) (by push_cast;ring) (by norm_num)).trans (le_of_eq (by norm_num)))
    ((exs (x:=((ke:ℝ)/4)/128) (by norm_num) (by omega) (by push_cast;ring) (by norm_num)).trans (le_of_eq (by norm_num)))
    (dc_ok S_pos (Y:=Real.exp (1/256)) (ex_at (by norm_num) (by norm_num) (by norm_num)) (by rw [S100_eq];push_cast;ring))
    ((exs (x:=-(1/256)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (le_of_eq (by norm_num))) F H j (Nat.zero_le j) j₂
  exact fc_ok s c₀ c₁ (by positivity) (by positivity) t t' hy.1 hy.2 (by linarith only [j₀]) (by linarith only [j₁])

/-! ### Tables from literals -/
def four (a b c d r : ℕ) : ℕ := cond (Nat.beq r 0) a (cond (Nat.beq r 1) b (cond (Nat.beq r 2) c d))
theorem four_all {P : ℕ → Prop} {a b c d : ℕ} (ha : P a) (hb : P b) (hc : P c) (hd : P d) (r : ℕ) : P (four a b c d r) := by
  unfold four
  cases Nat.beq r 0
  · cases Nat.beq r 1
    · cases Nat.beq r 2 <;> assumption
    exact hb
  exact ha
/-- One literal: 426 digits, none above `2^45`. -/
def litTest (X : ℕ) : Bool := also (Nat.beq (Nat.shiftRight X 40896) 0) (allB 426 fun j => Nat.ble (dig X j) 35184372088832)
theorem litTest_ok {X : ℕ} (h : litTest X = true) : X < B96^426 ∧ ∀ j, dig X j ≤ 2^45 := by
  obtain ⟨h₁,h₂⟩ := also_true h
  have e : X/2^40896 = 0 := by
    have := Nat.eq_of_beq_eq_true h₁
    rwa [show Nat.shiftRight X 40896 = X/2^40896 from Nat.shiftRight_eq_div_pow _ _] at this
  have b : (2:ℕ)^40896 = B96^426 := by rw [B96_eq,←pow_mul]
  rw [b] at e
  have k : X < B96^426 := (Nat.div_eq_zero_iff_lt (by rw [B96_eq];positivity)).mp e
  refine ⟨k,fun j => ?_⟩
  rcases Nat.lt_or_ge j 426 with hj|hj
  · exact (le_of_ble (allB_ok h₂ j hj)).trans (by norm_num)
  have : X/B96^j = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le k (Nat.pow_le_pow_right (by rw [B96_eq];positivity) hj))
  rw [dig_eq,this]
  simp

/-- Entry `i` of a table of four literals. -/
def Dt (T : ℕ → ℕ) (i : ℕ) : ℕ := dig (T (Nat.land i 3)) (Nat.shiftRight i 2)
theorem Dt_eq (T : ℕ → ℕ) (i : ℕ) : Dt T i = dig (T (i%4)) (i/4) := by
  unfold Dt
  rw [show Nat.land i 3 = i &&& (2^2-1) from rfl,Nat.and_two_pow_sub_one_eq_mod,show Nat.shiftRight i 2 = i/2^2 from Nat.shiftRight_eq_div_pow _ _]
  norm_num
def upTest (E i j : ℕ) (T : ℕ → ℕ) : Bool := also
  (allB 700 fun n => testUp E i j n (Dt T (Nat.add 1000 n)) (Dt T (Nat.add 1001 n)))
  (allB 1000 fun n => testUp E j i n (Dt T (Nat.sub 1000 n)) (Dt T (Nat.sub 999 n)))
theorem upTest_ok {E i j : ℕ} {T : ℕ → ℕ} (hE : EOK E) (h : upTest E i j T = true) : UpTab i j (fun i => dig (T (i%4)) (i/4)) := by
  obtain ⟨h₁,h₂⟩ := also_true h
  have e : (fun i => dig (T (i%4)) (i/4)) = Dt T := funext fun i => (Dt_eq T i).symm
  rw [e]
  exact upTab_ok hE (allB_ok h₁) (allB_ok h₂)
def expTest (E : ℕ) : Bool := allB 1002 (tryE E)
theorem expTest_ok {E : ℕ} (h : expTest E = true) : EOK E := fun n hn => tryE_ok (by omega) (allB_ok h n hn)

/-- Six tables in one function. -/
def pack6 (a b c d e f : ℕ → ℕ) (q r : ℕ) : ℕ := cond (Nat.beq q 0) (a r) (cond (Nat.beq q 1) (b r) (cond (Nat.beq q 2) (c r)
  (cond (Nat.beq q 3) (d r) (cond (Nat.beq q 4) (e r) (f r)))))
theorem pack6_ok {m : ℕ} {a b c d e f : ℕ → ℕ} (ha : UpTab 2 0 (fun i => dig (a (i%4)) (i/4))) (hb : UpTab 2 1 (fun i => dig (b (i%4)) (i/4)))
    (hc : UpTab 2 2 (fun i => dig (c (i%4)) (i/4))) (hd : UpTab 1 (m+1) (fun i => dig (d (i%4)) (i/4)))
    (he : UpTab 1 (m+2) (fun i => dig (e (i%4)) (i/4))) (hf : UpTab 1 (m+3) (fun i => dig (f (i%4)) (i/4))) : Tabs m (Dl (pack6 a b c d e f)) :=
  ⟨ha,hb,hc,hd,he,hf⟩
theorem pack6_lit {a b c d e f : ℕ → ℕ} (h : ∀ r, (a r < B96^426 ∧ ∀ j, dig (a r) j ≤ 2^45) ∧ (b r < B96^426 ∧ ∀ j, dig (b r) j ≤ 2^45) ∧
    (c r < B96^426 ∧ ∀ j, dig (c r) j ≤ 2^45) ∧ (d r < B96^426 ∧ ∀ j, dig (d r) j ≤ 2^45) ∧ (e r < B96^426 ∧ ∀ j, dig (e r) j ≤ 2^45) ∧ (f r < B96^426 ∧ ∀ j, dig (f r) j ≤ 2^45)) :
    Lit (pack6 a b c d e f) := by
  have k (q r : ℕ) : pack6 a b c d e f q r < B96^426 ∧ ∀ j, dig (pack6 a b c d e f q r) j ≤ 2^45 := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h r
    unfold pack6
    cases Nat.beq q 0
    · cases Nat.beq q 1
      · cases Nat.beq q 2
        · cases Nat.beq q 3
          · cases Nat.beq q 4
            · exact h₆
            exact h₅
          exact h₄
        exact h₃
      exact h₂
    exact h₁
  exact ⟨fun q r => (k q r).1,fun q r => (k q r).2⟩

end Wits.Gaussian.V14.R17
end
