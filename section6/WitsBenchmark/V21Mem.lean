/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V21Dig

@[expose] public section

/-! What a packed value says, and the products of packed values. -/
namespace W21
open W19 Finset
set_option autoImplicit false

abbrev Sh.pa (h : Sh) (l : ℕ) : Prop := l < h.E ∧ l%h.E ≤ h.D
abbrev Sh.pb (h : Sh) (l : ℕ) : Prop := (h.E ≤ l ∧ l < h.E*(1+h.nb)) ∧ l%h.E ≤ h.D
abbrev Sh.pc (h : Sh) (l : ℕ) : Prop := h.E*(1+h.nb) ≤ l ∧ l%h.E ≤ h.D

/-- The stored constants are the right ones; `L₀` is the number of quadratic slots of the marks. -/
structure Sh.Fits (h : Sh) (L₀ : ℕ) : Prop where
  K : h.K = h.k+1
  s : h.s = 40
  k : 100 ≤ h.k
  D : 1 ≤ h.D
  E : h.E = 2*h.D+1
  L : h.L = h.E*(1+h.nb+h.nc)
  KE : h.KE = h.K*h.E
  sc : h.sc = h.K*(h.E*(h.nb+1))
  room : h.nb = 0 ∨ h.nc = L₀
  nbc : h.nb ≤ h.nc
  marks : ∀ m ∈ h.marks, m < h.nb
  nodup : h.marks.Nodup
  prs : ∀ m ∈ h.prs, m < h.nc
  nodup' : h.prs.Nodup
  O : h.O = encN h.K h.L (fun _ => 2^h.k)
  Oa : h.Oa = encN h.K h.E (fun _ => 2^h.k)
  Ob : h.Ob = encN h.K (h.E*h.nb) (fun _ => 2^h.k)
  Ma : h.Ma = 2^(h.K*h.E)-1
  Mb : h.Mb = 2^(h.K*(h.E*h.nb))-1
  Ml : h.Ml = 2^(h.K*(h.E*(1+h.nb)))-1
  OH : h.OH = encN h.K h.L (fun l => if l < h.E*(1+h.nb) then 0 else 2^h.k)
  O3 : h.O3 = encN h.K (h.L+h.E) (fun _ => 2^h.k)
  top : h.top = 2^h.K-1
  half : h.half = 2^h.k
  lim : h.lim = 2^(h.k-2)
  lim2 : h.lim2 = 2^(h.k-1)
  one : h.one = encN h.K h.L (fun _ => 1)
  O2 : h.O2 = encN h.K h.L (fun _ => 2^h.k+2^(h.s-1))
  msk : h.msk = encN h.K h.L (fun _ => 2^(h.K-h.s)-1)
  kk : h.kk = h.k-h.s
  low : h.low = encN h.K h.L (fun _ => 2^h.kk-1)
  lw : h.lw = 2^h.kk-1
  ka : h.ka = encN h.K h.L (fun l => if h.pa l then 2^h.K-1 else 0)
  kb : h.kb = encN h.K h.L (fun l => if h.pb l then 2^h.K-1 else 0)
  kc : h.kc = encN h.K h.L (fun l => if h.pc l then 2^h.K-1 else 0)
  dr : h.dr = encN h.K h.L (fun l => if ¬ l%h.E ≤ h.D then 2^h.K-1 else 0)
  keep : h.keep = encN h.K h.L (fun l => if l%h.E ≤ h.D then 2^h.K-1 else 0)
  fix : h.fix = encN h.K h.L (fun l => if l%h.E ≤ h.D then 2^h.k-2^h.kk else 2^h.k)
  na : (∑ l ∈ range h.L, if h.pa l then 1 else 0) ≤ h.na
  nw : (∑ l ∈ range h.L, if h.pb l then 1 else 0) ≤ h.nw
  nz : (∑ l ∈ range h.L, if h.pc l then 1 else 0) ≤ h.nz
  pad : (∑ l ∈ range h.L, if l%h.E ≤ h.D then 1 else 2) ≤ h.pad
  u : h.u = 2^h.s
  cnt : 1+h.nb+h.nc ≤ h.cnt
  full : h.full = 2^(h.K*h.L)-1
  lowk : h.lowk = encN h.K h.L (fun _ => 2^h.k-1)
  kq : h.kq = encN h.K h.L (fun l => if h.E*(1+h.nb) ≤ l ∧ l%h.E = h.E-1 then 2^h.K-1 else 0)

variable {L₀ : ℕ} {ι : Type}
/-- Values of the blocks. -/
noncomputable def gam (nb : ℕ) (M : Marks L₀) (b : ℕ) : ℝ :=
  if b = 0 then 1 else if b ≤ nb then M.μ (b-1) else M.ν (b-(1+nb))
/-- Values of the lanes. -/
noncomputable def lane (h : Sh) (M : Marks L₀) (σ : ℝ) (l : ℕ) : ℝ := σ^(l%h.E)*gam h.nb M (l/h.E)
/-- A linear slot in use. -/
def Rb (h : Sh) (M : Marks L₀) (l : ℕ) : Prop :=
  h.E ≤ l → l < h.E*(1+h.nb) → M.on (l/h.E-1) ∧ l/h.E-1 ∈ h.marks

theorem gam_le (nb : ℕ) (M : Marks L₀) (b : ℕ) : |gam nb M b| ≤ 1 := by
  unfold gam
  split_ifs
  · simp
  · exact M.μ_le _
  · exact M.ν_le _
theorem lane_le (h : Sh) (M : Marks L₀) {σ : ℝ} (hσ : |σ| ≤ 1) (l : ℕ) : |lane h M σ l| ≤ 1 := by
  unfold lane
  rw [abs_mul,abs_pow]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) hσ) (abs_nonneg _) (gam_le _ _ _)

structure InX (h : Sh) (M : Marks L₀) (σ x : ι → ℝ) (X u w z r : ℕ) : Prop where
  lim : u+w+z < h.lim
  ex : ∃ a b c : ℕ → ℤ, (∀ l, a l ≠ 0 → h.pa l) ∧ (∀ l, b l ≠ 0 → h.pb l ∧ Rb h M l) ∧
    (∀ l, c l ≠ 0 → l < h.L ∧ h.pc l) ∧ (X:ℤ) = (h.O:ℤ) + enc h.K h.L (fun l => a l+b l+c l) ∧
    norm1 h.L a ≤ u ∧ norm1 h.L b ≤ w ∧ norm1 h.L c ≤ z ∧
    ∀ i, |x i*2^h.s - (pair h.L (lane h M (σ i)) a + pair h.L (lane h M (σ i)) b + pair h.L (lane h M (σ i)) c)| ≤ r
/-- The functions `x` of the rows lie in the packed value. -/
def In (h : Sh) (M : Marks L₀) (σ x : ι → ℝ) (P : T) : Prop :=
  T.rec (motive := fun _ => Prop) True (fun X u w z r => InX h M σ x X u w z r) P
structure RawX (h : Sh) (M : Marks L₀) (σ x : ι → ℝ) (p n m r : ℕ) : Prop where
  ex : ∃ t : ℕ → ℤ, (∀ l, t l ≠ 0 → Rb h M l) ∧ (p:ℤ)-(n:ℤ) = enc h.K h.L t ∧ norm1 h.L t ≤ m ∧
    ∀ i, |x i*2^(2*h.s) - pair h.L (lane h M (σ i)) t| ≤ r
def Raw (h : Sh) (M : Marks L₀) (σ x : ι → ℝ) (A : W) : Prop :=
  W.rec (motive := fun _ => Prop) True (fun p n m r => RawX h M σ x p n m r) A

/-! ### Products -/
theorem dm {E e b : ℕ} (he : e < E) : (E*b+e)/E = b ∧ (E*b+e)%E = e :=
  ⟨by rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt he,add_zero],by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt he]⟩
/-- Digits of a shifted product. -/
theorem prod_digits (K L q : ℕ) (f g : ℕ → ℤ) (h : ∀ i j, f i ≠ 0 → g j ≠ 0 → i+j+q < L) :
    ∃ t : ℕ → ℤ, enc K L t = enc K L f*enc K L g*2^(K*q) ∧ norm1 L t ≤ norm1 L f*norm1 L g ∧
      (∀ k, t k ≠ 0 → ∃ i j, f i ≠ 0 ∧ g j ≠ 0 ∧ k = i+j+q) ∧
      ∀ y : ℕ → ℝ, (∀ i j, f i ≠ 0 → g j ≠ 0 → y (i+j+q) = y i*y j) → pair L y t = pair L y f*pair L y g := by
  let t : ℕ → ℤ := fun k => ∑ i ∈ range L, ∑ j ∈ range L, if i+j+q = k then f i*g j else 0
  have key : ∀ {R : Type} [CommRing R] (w : ℕ → R), ∑ k ∈ range L, ((t k:ℤ):R)*w k =
      ∑ i ∈ range L, ∑ j ∈ range L, ((f i:ℤ):R)*((g j:ℤ):R)*w (i+j+q) := by
    intro R _ w
    have h₁ : ∀ k, ((t k:ℤ):R)*w k =
        ∑ i ∈ range L, ∑ j ∈ range L, if i+j+q = k then ((f i:ℤ):R)*((g j:ℤ):R)*w (i+j+q) else 0 := by
      intro k
      simp only [t]
      push_cast
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      split_ifs with hk
      · rw [hk]
      · rw [zero_mul]
    rw [sum_congr rfl fun k _ => h₁ k,sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_ite_eq]
    split_ifs with hk
    · rfl
    by_cases hi : f i = 0
    · rw [hi,Int.cast_zero,zero_mul,zero_mul]
    by_cases hj : g j = 0
    · rw [hj,Int.cast_zero,mul_zero,zero_mul]
    exact absurd (mem_range.mpr (h i j hi hj)) hk
  refine ⟨t,?_,?_,?_,?_⟩
  · have := key (R:=ℤ) (fun k => (2^K:ℤ)^k)
    simp only [Int.cast_id] at this
    unfold enc
    rw [this,sum_mul_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add,pow_add,pow_mul]
    ring
  · have h₁ : ∀ k, |t k| ≤ ∑ i ∈ range L, ∑ j ∈ range L, if i+j+q = k then |f i| *|g j| else 0 := by
      intro k
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      split_ifs
      · rw [abs_mul]
      · rw [abs_zero]
    unfold norm1
    refine (sum_le_sum fun k _ => h₁ k).trans ?_
    rw [sum_comm,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [sum_ite_eq]
    split_ifs
    · exact le_rfl
    · positivity
  · intro k hk
    by_contra hn
    push_neg at hn
    refine hk (sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_)
    split_ifs with he
    · by_cases hi : f i = 0
      · rw [hi,zero_mul]
      by_cases hj : g j = 0
      · rw [hj,mul_zero]
      exact absurd he.symm (hn i j hi hj)
    · rfl
  · intro y hy
    have := key (R:=ℝ) y
    unfold pair
    rw [this,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : f i = 0
    · simp [hi]
    by_cases hj : g j = 0
    · simp [hj]
    rw [hy i j hi hj]
    ring

variable {h : Sh} {M : Marks L₀} {σ x y : ι → ℝ}

theorem dlt {a b E : ℕ} (hE : 0 < E) : a/E < b ↔ a < E*b := by rw [Nat.div_lt_iff_lt_mul hE,mul_comm]
/-- A constant lane times any lane. -/
theorem lane_a (hf : h.Fits L₀) {i j : ℕ} (hi : h.pa i) (hj : j%h.E ≤ h.D) :
    (i+j)/h.E = j/h.E ∧ (i+j)%h.E = i+j%h.E ∧ ∀ σ, lane h M σ (i+j) = lane h M σ i*lane h M σ j := by
  have hE := hf.E
  have hi' : i%h.E = i := Nat.mod_eq_of_lt hi.1
  have hi₂ := hi.2
  rw [hi'] at hi₂
  have h₁ := dm (E:=h.E) (e:=i+j%h.E) (b:=j/h.E) (by omega)
  have h₂ : h.E*(j/h.E)+(i+j%h.E) = i+j := by have := Nat.div_add_mod j h.E; omega
  rw [h₂] at h₁
  refine ⟨h₁.1,h₁.2,fun σ => ?_⟩
  unfold lane
  rw [h₁.1,h₁.2,hi',Nat.div_eq_of_lt hi.1,pow_add]
  unfold gam
  simp only [if_true]
  ring
theorem lane_lt (hf : h.Fits L₀) {i j : ℕ} (hi : h.pa i) (hj : j%h.E ≤ h.D) (hL : j < h.L) : i+j < h.L := by
  have h₁ := (lane_a (M:=(⟨fun _ => 0,fun _ => 0,fun _ => False,by simp,by simp,fun _ _ h => h.elim,fun _ _ h => h.elim⟩ : Marks L₀)) hf hi hj).1
  have hE := hf.E
  have hp : 0 < h.E := by omega
  rw [hf.L] at hL ⊢
  rw [←dlt hp] at hL ⊢
  rw [h₁]
  exact hL
theorem lane_rb (hf : h.Fits L₀) {i j : ℕ} (hi : h.pa i) (hj : j%h.E ≤ h.D) (hb : Rb h M j) : Rb h M (i+j) := by
  have h₁ := (lane_a (M:=M) hf hi hj).1
  have hE := hf.E
  have hp : 0 < h.E := by omega
  intro h₂ h₃
  rw [h₁]
  have h₄ : 1 ≤ (i+j)/h.E := (Nat.one_le_div_iff hp).mpr h₂
  have h₅ : (i+j)/h.E < 1+h.nb := (dlt hp).mpr h₃
  rw [h₁] at h₄ h₅
  exact hb ((Nat.one_le_div_iff hp).mp h₄) ((dlt hp).mp h₅)
/-- Two linear lanes. -/
theorem lane_b (hf : h.Fits L₀) {i j : ℕ} (hi : h.pb i) (hj : h.pb j) (hi' : Rb h M i) (hj' : Rb h M j) :
    i+j+h.E*(h.nb-1) < h.L ∧ h.E*(1+h.nb) ≤ i+j+h.E*(h.nb-1) ∧
      ∀ σ, lane h M σ (i+j+h.E*(h.nb-1)) = lane h M σ i*lane h M σ j := by
  have hE := hf.E
  have hp : 0 < h.E := by omega
  have a₁ : 1 ≤ i/h.E := (Nat.one_le_div_iff hp).mpr hi.1.1
  have a₂ : i/h.E < 1+h.nb := (dlt hp).mpr hi.1.2
  have b₁ : 1 ≤ j/h.E := (Nat.one_le_div_iff hp).mpr hj.1.1
  have b₂ : j/h.E < 1+h.nb := (dlt hp).mpr hj.1.2
  have hoi := (hi' hi.1.1 hi.1.2).1
  have hoj := (hj' hj.1.1 hj.1.2).1
  obtain ⟨m,hm⟩ : ∃ m, i/h.E = m+1 := ⟨i/h.E-1,by omega⟩
  obtain ⟨m',hm'⟩ : ∃ m, j/h.E = m+1 := ⟨j/h.E-1,by omega⟩
  obtain ⟨n,hn⟩ : ∃ n, h.nb = n+1 := ⟨h.nb-1,by omega⟩
  have hnc : h.nc = L₀ := hf.room.resolve_left (by omega)
  have hi₂ := hi.2
  have hj₂ := hj.2
  rw [hm,Nat.add_sub_cancel] at hoi
  rw [hm',Nat.add_sub_cancel] at hoj
  have hr := M.room m m' hoi hoj
  have h₁ := dm (E:=h.E) (e:=i%h.E+j%h.E) (b:=1+h.nb+(m+m')) (by omega)
  have h₂ : h.E*(1+h.nb+(m+m'))+(i%h.E+j%h.E) = i+j+h.E*(h.nb-1) := by
    have e₁ := Nat.div_add_mod i h.E
    have e₂ := Nat.div_add_mod j h.E
    rw [hm] at e₁
    rw [hm'] at e₂
    rw [hn,Nat.add_sub_cancel]
    nlinarith
  rw [h₂] at h₁
  refine ⟨?_,?_,fun σ => ?_⟩
  · rw [hf.L,←dlt hp,h₁.1,hnc]
    omega
  · rw [←h₂]
    exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  · unfold lane
    rw [h₁.1,h₁.2,pow_add,hm,hm']
    have g₁ : gam h.nb M (1+h.nb+(m+m')) = M.ν (m+m') := by
      unfold gam
      rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]
    have g₂ : gam h.nb M (m+1) = M.μ m := by
      unfold gam
      rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel]
    have g₃ : gam h.nb M (m'+1) = M.μ m' := by
      unfold gam
      rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel]
    rw [g₁,g₂,g₃,M.mul m m' hoi hoj]
    ring

theorem enc_ext {K a b : ℕ} {f : ℕ → ℤ} (hf : ∀ l, a ≤ l → f l = 0) : enc K (a+b) f = enc K a f := by
  rw [enc_split]
  have : enc K b (fun s => f (a+s)) = 0 := by
    unfold enc
    exact sum_eq_zero fun s _ => by beta_reduce; rw [hf _ (Nat.le_add_right _ _),zero_mul]
  rw [this,mul_zero,add_zero]
theorem sub_sub_int (a b : ℕ) : ((a-b:ℕ):ℤ)-((b-a:ℕ):ℤ) = (a:ℤ)-b := by omega

/-- The biased digits of a value. -/
theorem InX.digits (hf : h.Fits L₀) {X u w z : ℕ} {a b c : ℕ → ℤ} (hl : u+w+z < h.lim)
    (ha : norm1 h.L a ≤ u) (hb : norm1 h.L b ≤ w) (hc : norm1 h.L c ≤ z)
    (hX : (X:ℤ) = (h.O:ℤ) + enc h.K h.L (fun l => a l+b l+c l)) :
    (∀ l < h.L, |a l+b l+c l| < 2^(h.k-2)) ∧ X = encN h.K h.L (fun l => (a l+b l+c l+2^h.k).toNat) := by
  have hd : ∀ l < h.L, |a l+b l+c l| < 2^(h.k-2) := by
    intro l hl'
    have h₁ := norm1_digit (f:=a) hl'
    have h₂ := norm1_digit (f:=b) hl'
    have h₃ := norm1_digit (f:=c) hl'
    have h₄ := abs_add_three (a l) (b l) (c l)
    have h₅ : ((u+w+z:ℕ):ℤ) < ((h.lim:ℕ):ℤ) := by exact_mod_cast hl
    rw [hf.lim] at h₅
    push_cast at h₅
    linarith
  refine ⟨hd,?_⟩
  have h₁ : (2:ℤ)^(h.k-2) ≤ 2^h.k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have h₂ := bias_eq (k:=h.k) (L:=h.L) (f:=fun l => a l+b l+c l) fun l hl => (hd l hl).trans_le h₁
  rw [←hf.K,←hf.O,←hX] at h₂
  exact_mod_cast h₂

section parts
variable {X : ℕ} {a b c : ℕ → ℤ}
theorem part_a (hf : h.Fits L₀) (hd : ∀ l < h.L, |a l+b l+c l| < 2^(h.k-2))
    (hX : X = encN h.K h.L (fun l => (a l+b l+c l+2^h.k).toNat)) (sa : ∀ l, a l ≠ 0 → h.pa l)
    (sb : ∀ l, b l ≠ 0 → h.pb l) (sc : ∀ l, c l ≠ 0 → h.pc l) :
    (((X &&& h.Ma):ℕ):ℤ) = (h.Oa:ℤ) + enc h.K h.L a := by
  have hL : h.L = h.E+h.E*(h.nb+h.nc) := by rw [hf.L]; ring
  have h₁ : (2:ℤ)^(h.k-2) ≤ 2^h.k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hd' : ∀ l < h.L, |a l+b l+c l| < 2^h.k := fun l hl => (hd l hl).trans_le h₁
  have hu : ∀ l < h.L, (a l+b l+c l+2^h.k).toNat < 2^h.K := fun l hl => toNat_lt (hd' l hl) (by rw [hf.K]; omega)
  rw [hX,hf.Ma,hL,encN_low (fun s hs => hu s (by omega)),hf.Oa,enc_ext (a:=h.E) (fun l hl => ?_)]
  · have h₂ := bias_eq (k:=h.k) (L:=h.E) (f:=a) fun l hl => ?_
    · rw [←hf.K] at h₂
      rw [h₂]
      congr 1
      refine encN_congr fun l hl => ?_
      have e₁ : b l = 0 := by by_contra hn; have := (sb l hn).1.1; omega
      have e₂ : c l = 0 := by
        by_contra hn
        have := (sc l hn).1
        have : h.E ≤ h.E*(1+h.nb) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [e₁,e₂,add_zero,add_zero]
    · have := hd' l (by omega)
      have e₁ : b l = 0 := by by_contra hn; have := (sb l hn).1.1; omega
      have e₂ : c l = 0 := by
        by_contra hn
        have := (sc l hn).1
        have : h.E ≤ h.E*(1+h.nb) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rwa [e₁,e₂,add_zero,add_zero] at this
  · by_contra hn
    have := (sa l hn).1
    omega
theorem part_b (hf : h.Fits L₀) (hd : ∀ l < h.L, |a l+b l+c l| < 2^(h.k-2))
    (hX : X = encN h.K h.L (fun l => (a l+b l+c l+2^h.k).toNat)) (sa : ∀ l, a l ≠ 0 → h.pa l)
    (sb : ∀ l, b l ≠ 0 → h.pb l) (sc : ∀ l, c l ≠ 0 → h.pc l) :
    ∃ G : ℤ, ((((X >>> h.KE) &&& h.Mb):ℕ):ℤ) = (h.Ob:ℤ) + G ∧ enc h.K h.L b = 2^(h.K*h.E)*G := by
  have hL : h.L = h.E+(h.E*h.nb+h.E*h.nc) := by rw [hf.L]; ring
  have h₁ : (2:ℤ)^(h.k-2) ≤ 2^h.k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hd' : ∀ l < h.L, |a l+b l+c l| < 2^h.k := fun l hl => (hd l hl).trans_le h₁
  have hu : ∀ l < h.L, (a l+b l+c l+2^h.k).toNat < 2^h.K := fun l hl => toNat_lt (hd' l hl) (by rw [hf.K]; omega)
  have hz : ∀ l < h.E*h.nb, a (h.E+l) = 0 ∧ c (h.E+l) = 0 := by
    intro l hl
    constructor
    · by_contra hn; have := (sa _ hn).1; omega
    · by_contra hn; have := (sc _ hn).1; rw [Nat.mul_add,Nat.mul_one] at this; omega
  refine ⟨enc h.K (h.E*h.nb) (fun l => b (h.E+l)),?_,?_⟩
  · rw [hX,hf.KE,hf.Mb,hL,encN_high (fun s hs => hu s (by omega)),encN_low (fun s hs => hu _ (by omega)),hf.Ob]
    have h₂ := bias_eq (k:=h.k) (L:=h.E*h.nb) (f:=fun l => b (h.E+l)) fun l hl => ?_
    · rw [←hf.K] at h₂
      rw [h₂]
      congr 1
      refine encN_congr fun l hl => ?_
      rw [(hz l hl).1,(hz l hl).2,add_zero,zero_add]
    · have := hd' (h.E+l) (by omega)
      rwa [(hz l hl).1,(hz l hl).2,add_zero,zero_add] at this
  · rw [hL,enc_split]
    have h₂ : enc h.K h.E b = 0 := sum_eq_zero fun l hl => by
      have : b l = 0 := by by_contra hn; have := (sb l hn).1.1; have := mem_range.mp hl; omega
      rw [this,zero_mul]
    rw [h₂,zero_add]
    congr 1
    refine enc_ext fun l hl => ?_
    by_contra hn
    have := (sb _ hn).1.2
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
end parts

/-- Sign of a term. -/
def sg (b : Bool) : ℝ := bif b then -1 else 1
def sgZ (b : Bool) : ℤ := bif b then -1 else 1
theorem sg_cast (b : Bool) : ((sgZ b:ℤ):ℝ) = sg b := by cases b <;> simp [sg,sgZ]
theorem sg_abs (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]
theorem sgZ_abs (b : Bool) : |sgZ b| = 1 := by cases b <;> simp [sgZ]

theorem put_ok {neg : Bool} {P N p n m r : ℕ} {t t' : ℕ → ℤ} {x₀ v : ι → ℝ} (h₀ : ∀ l, t l ≠ 0 → Rb h M l)
    (h₁ : (p:ℤ)-(n:ℤ) = enc h.K h.L t) (k₀ : ∀ l, t' l ≠ 0 → Rb h M l) (k₁ : (P:ℤ)-(N:ℤ) = enc h.K h.L t')
    (hm : norm1 h.L t + norm1 h.L t' ≤ m)
    (hr : ∀ i, |x₀ i*2^(2*h.s) - pair h.L (lane h M (σ i)) t| + |v i*2^(2*h.s) - pair h.L (lane h M (σ i)) t'| ≤ r) :
    Raw h M σ (fun i => x₀ i+sg neg*v i) (put neg P N p n m r) := by
  have key : ∀ p' n' : ℕ, (p':ℤ)-n' = (p:ℤ)-n+sgZ neg*((P:ℤ)-N) → RawX h M σ (fun i => x₀ i+sg neg*v i) p' n' m r := by
    intro p' n' he
    refine ⟨fun l => t l+sgZ neg*t' l,?_,?_,?_,?_⟩
    · intro l hl
      by_cases hz : t l = 0
      · exact k₀ l fun hz' => hl (by beta_reduce; rw [hz,hz',mul_zero,add_zero])
      · exact h₀ l hz
    · rw [he,h₁,k₁,←enc_smul,enc_add]
    · refine norm1_add.trans ?_
      rw [norm1_smul,sgZ_abs,one_mul]
      exact hm
    · intro i
      rw [pair_add,pair_smul,sg_cast]
      have e : (x₀ i+sg neg*v i)*2^(2*h.s)-(pair h.L (lane h M (σ i)) t+sg neg*pair h.L (lane h M (σ i)) t') =
          (x₀ i*2^(2*h.s) - pair h.L (lane h M (σ i)) t)+sg neg*(v i*2^(2*h.s) - pair h.L (lane h M (σ i)) t') := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,sg_abs,one_mul]
      exact hr i
  cases neg
  · refine key (p+P) (n+N) ?_
    push_cast; simp [sgZ]; ring
  · refine key (p+N) (n+P) ?_
    push_cast; simp [sgZ]; ring

theorem pair_zero (L : ℕ) (y : ℕ → ℝ) : pair L y (fun _ => 0) = 0 := by simp [pair]
theorem norm1_zero (L : ℕ) : norm1 L (fun _ => 0) = 0 := by simp [norm1]

theorem InX.mag {X u w z r : ℕ} (hσ : ∀ i, |σ i| ≤ 1) (hx : InX h M σ x X u w z r) (i : ι) :
    |x i| *2^h.s ≤ ((u+w+z+r:ℕ):ℝ) := by
  obtain ⟨a,b,c,-,-,-,-,k₁,k₂,k₃,k₄⟩ := hx.ex
  have e₁ := (pair_le (L:=h.L) (f:=a) (lane_le h M (hσ i))).trans (by exact_mod_cast k₁ : (norm1 h.L a:ℝ) ≤ u)
  have e₂ := (pair_le (L:=h.L) (f:=b) (lane_le h M (hσ i))).trans (by exact_mod_cast k₂ : (norm1 h.L b:ℝ) ≤ w)
  have e₃ := (pair_le (L:=h.L) (f:=c) (lane_le h M (hσ i))).trans (by exact_mod_cast k₃ : (norm1 h.L c:ℝ) ≤ z)
  have e₄ := k₄ i
  rw [←abs_of_pos (by positivity : (0:ℝ) < 2^h.s),←abs_mul]
  rw [abs_le] at *
  push_cast
  constructor <;> linarith [e₁.1,e₁.2,e₂.1,e₂.2,e₃.1,e₃.2,e₄.1,e₄.2]

/-- Real part of a product. -/
theorem mul_err {X Y A B C A' B' C' u w z r u' w' z' r' : ℝ} (hx : |X-(A+B+C)| ≤ r) (hy : |Y-(A'+B'+C')| ≤ r')
    (a : |A| ≤ u) (b : |B| ≤ w) (c : |C| ≤ z) (a' : |A'| ≤ u') (b' : |B'| ≤ w') (c' : |C'| ≤ z') :
    |X*Y-(A*(A'+B'+C')+(B+C)*A'+B*B')| ≤ r*(u'+w'+z'+r')+(u+w+z)*r'+(w*z'+z*(w'+z')) := by
  have hr : 0 ≤ r := (abs_nonneg _).trans hx
  have hr' : 0 ≤ r' := (abs_nonneg _).trans hy
  have e : X*Y-(A*(A'+B'+C')+(B+C)*A'+B*B') =
      (X-(A+B+C))*Y+(A+B+C)*(Y-(A'+B'+C'))+B*C'+C*(B'+C') := by ring
  have hm : |A+B+C| ≤ u+w+z := (abs_add_three _ _ _).trans (by linarith)
  have hm' : |A'+B'+C'| ≤ u'+w'+z' := (abs_add_three _ _ _).trans (by linarith)
  have hY : |Y| ≤ u'+w'+z'+r' := by
    have : Y = (A'+B'+C')+(Y-(A'+B'+C')) := by ring
    rw [this]
    exact (abs_add_le _ _).trans (by linarith)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add_left (abs_add_three _ _ _) _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul]
  have d₁ := mul_le_mul hx hY (abs_nonneg _) hr
  have d₂ := mul_le_mul hm hy (abs_nonneg _) ((abs_nonneg _).trans hm)
  have d₃ := mul_le_mul b c' (abs_nonneg _) ((abs_nonneg _).trans b)
  have d₄ := mul_le_mul c ((abs_add_le B' C').trans (add_le_add b' c')) (abs_nonneg _) ((abs_nonneg _).trans c)
  linarith

theorem pr_cast (c A A' C C' X' O Y Q B B' D S sc : ℕ) (P N : ℕ)
    (hP : P = c*((((A-A')*(X'-O)+(A'-A)*(O-X'))+((C-C')*(Y-Q)+(C'-C)*(Q-Y)))+(((B-B')*(D-B')+(B'-B)*(B'-D)) <<< sc)))
    (hN : N = c*((((A-A')*(O-X')+(A'-A)*(X'-O))+((C-C')*(Q-Y)+(C'-C)*(Y-Q)))+(((B-B')*(B'-D)+(B'-B)*(D-B')) <<< sc)))
    (_ : S = 0) :
    (P:ℤ)-N = c*(((A:ℤ)-A')*((X':ℤ)-O)+((C:ℤ)-C')*((Y:ℤ)-Q)+((B:ℤ)-B')*((D:ℤ)-B')*2^sc) := by
  rw [hP,hN,←sub_sub_int A A',←sub_sub_int X' O,←sub_sub_int C C',←sub_sub_int Y Q,←sub_sub_int B B',←sub_sub_int D B',
    Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  push_cast
  ring

theorem mulT_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) (neg : Bool) (c : ℕ) {A : W} {P R : T} {x₀ : ι → ℝ}
    (hA : Raw h M σ x₀ A) (hP : In h M σ x P) (hR : In h M σ y R) :
    Raw h M σ (fun i => x₀ i+sg neg*(c*(x i*y i))) (mulT h neg c A P R) := by
  cases A with
  | bad => trivial
  | mk p n mm rm =>
  cases P with
  | bad => trivial
  | mk X u w z r =>
  cases R with
  | bad => trivial
  | mk X' u' w' z' r' =>
  obtain ⟨t,s₀,s₁,s₂,s₃⟩ := hA.ex
  obtain ⟨a,b,d,sa,sb,sd,hX,na,nb,nd,hx⟩ := hP.ex
  obtain ⟨a',b',d',sa',sb',sd',hX',na',nb',nd',hy⟩ := hR.ex
  obtain ⟨hd,hD⟩ := InX.digits hf hP.lim na nb nd hX
  obtain ⟨hd',hD'⟩ := InX.digits hf hR.lim na' nb' nd' hX'
  have pA := part_a hf hd hD sa (fun l hl => (sb l hl).1) (fun l hl => (sd l hl).2)
  have pA' := part_a hf hd' hD' sa' (fun l hl => (sb' l hl).1) (fun l hl => (sd' l hl).2)
  obtain ⟨G,pB,eB⟩ := part_b hf hd hD sa (fun l hl => (sb l hl).1) (fun l hl => (sd l hl).2)
  obtain ⟨G',pB',eB'⟩ := part_b hf hd' hD' sa' (fun l hl => (sb' l hl).1) (fun l hl => (sd' l hl).2)
  have hE := hf.E
  have hLE : h.E*(1+h.nb) ≤ h.L := by rw [hf.L]; exact Nat.mul_le_mul_left _ (by omega)
  have hEL : h.E ≤ h.E*(1+h.nb) := Nat.le_mul_of_pos_right _ (by omega)
  -- supports of the sums
  have sF : ∀ (a b d : ℕ → ℤ), (∀ l, a l ≠ 0 → h.pa l) → (∀ l, b l ≠ 0 → h.pb l ∧ Rb h M l) → (∀ l, d l ≠ 0 → l < h.L ∧ h.pc l) →
      ∀ l, a l+b l+d l ≠ 0 → l < h.L ∧ l%h.E ≤ h.D ∧ Rb h M l := by
    intro a b d sa sb sd l hl
    by_cases h₁ : a l = 0
    · by_cases h₂ : b l = 0
      · have := sd l fun h₃ => hl (by rw [h₁,h₂,h₃]; rfl)
        exact ⟨this.1,this.2.2,fun _ h₄ => absurd this.2.1 (by omega)⟩
      · have := sb l h₂
        exact ⟨lt_of_lt_of_le this.1.1.2 hLE,this.1.2,this.2⟩
    · have := sa l h₁
      exact ⟨by omega,this.2,fun h₄ _ => absurd this.1 (by omega)⟩
  have sF' := sF a' b' d' sa' sb' sd'
  have sG := sF (fun _ => 0) b d (fun l hl => absurd rfl hl) sb sd
  obtain ⟨t₁,e₁,n₁,k₁,v₁⟩ := prod_digits h.K h.L 0 a (fun l => a' l+b' l+d' l) fun i j hi hj => by
    rw [add_zero]; exact lane_lt hf (sa i hi) (sF' j hj).2.1 (sF' j hj).1
  obtain ⟨t₂,e₂,n₂,k₂,v₂⟩ := prod_digits h.K h.L 0 a' (fun l => 0+b l+d l) fun i j hi hj => by
    rw [add_zero]; exact lane_lt hf (sa' i hi) (sG j hj).2.1 (sG j hj).1
  obtain ⟨t₃,e₃,n₃,k₃,v₃⟩ := prod_digits h.K h.L (h.E*(h.nb-1)) b b' fun i j hi hj =>
    (lane_b hf (sb i hi).1 (sb' j hj).1 (sb i hi).2 (sb' j hj).2).1
  have w₁ : ∀ i, pair h.L (lane h M (σ i)) t₁ = _ := fun i => v₁ (lane h M (σ i)) fun l l' hl hl' =>
    (lane_a hf (sa l hl) (sF' l' hl').2.1).2.2 (σ i)
  have w₂ : ∀ i, pair h.L (lane h M (σ i)) t₂ = _ := fun i => v₂ (lane h M (σ i)) fun l l' hl hl' =>
    (lane_a hf (sa' l hl) (sG l' hl').2.1).2.2 (σ i)
  have w₃ : ∀ i, pair h.L (lane h M (σ i)) t₃ = _ := fun i => v₃ (lane h M (σ i)) fun l l' hl hl' =>
    (lane_b hf (sb l hl).1 (sb' l' hl').1 (sb l hl).2 (sb' l' hl').2).2.2 (σ i)
  have q₁ : ∀ l, t₁ l ≠ 0 → Rb h M l := fun l hl => by
    obtain ⟨i,j,hi,hj,rfl⟩ := k₁ l hl
    rw [add_zero]
    exact lane_rb hf (sa i hi) (sF' j hj).2.1 (sF' j hj).2.2
  have q₂ : ∀ l, t₂ l ≠ 0 → Rb h M l := fun l hl => by
    obtain ⟨i,j,hi,hj,rfl⟩ := k₂ l hl
    rw [add_zero]
    exact lane_rb hf (sa' i hi) (sG j hj).2.1 (sG j hj).2.2
  have q₃ : ∀ l, t₃ l ≠ 0 → Rb h M l := fun l hl => by
    obtain ⟨i,j,hi,hj,rfl⟩ := k₃ l hl
    exact fun _ h₄ => absurd (lane_b hf (sb i hi).1 (sb' j hj).1 (sb i hi).2 (sb' j hj).2).2.1 (by omega)
  -- the raw digits
  have hOO : h.Oa ≤ h.O := by
    rw [hf.Oa,hf.O,(by rw [hf.L]; ring : h.L = h.E+h.E*(h.nb+h.nc)),encN_split]
    exact Nat.le_add_right _ _
  have hXA : X &&& h.Ma ≤ X := Nat.and_le_left
  have hsc : G*G'*2^h.sc = enc h.K h.L t₃ := by
    rw [e₃,eB,eB',hf.sc]
    by_cases hn : h.nb = 0
    · have z₁ : enc h.K h.L b = 0 := sum_eq_zero fun l _ => by
        have : b l = 0 := by
          by_contra hb'
          have := (sb l hb').1.1
          rw [hn] at this
          simp only [add_zero,mul_one] at this
          omega
        rw [this,zero_mul]
      rw [z₁] at eB
      have : G = 0 := by
        rcases mul_eq_zero.mp eB.symm with h' | h'
        · exact absurd h' (by positivity)
        · exact h'
      rw [this]
      ring
    · obtain ⟨n,hn'⟩ : ∃ n, h.nb = n+1 := ⟨h.nb-1,by omega⟩
      rw [hn',Nat.add_sub_cancel,show h.K*(h.E*(n+1+1)) = h.K*h.E+h.K*h.E+h.K*(h.E*n) by ring,pow_add,pow_add]
      ring
  have hF : ∀ (a b d : ℕ → ℤ), enc h.K h.L (fun l => a l+b l+d l) = enc h.K h.L a+enc h.K h.L (fun l => 0+b l+d l) := by
    intro a b d
    rw [enc_add]
    exact enc_congr fun l _ => by ring
  have hraw := fun Pn Nn hP hN => pr_cast c (X &&& h.Ma) h.Oa (X' &&& h.Ma) h.Oa X' h.O (X-(X &&& h.Ma)) (h.O-h.Oa)
    ((X >>> h.KE) &&& h.Mb) h.Ob ((X' >>> h.KE) &&& h.Mb) 0 h.sc Pn Nn hP hN rfl
  have hY : (((X-(X &&& h.Ma):ℕ):ℤ)-((h.O-h.Oa:ℕ):ℤ)) = enc h.K h.L (fun l => 0+b l+d l) := by
    rw [Nat.cast_sub hXA,Nat.cast_sub hOO,pA,hX,hF]
    ring
  have hall : ∀ Pn Nn : ℕ, (Pn:ℤ)-Nn = (c:ℤ)*((((X &&& h.Ma:ℕ):ℤ)-h.Oa)*((X':ℤ)-h.O)+(((X' &&& h.Ma:ℕ):ℤ)-h.Oa)*
      (((X-(X &&& h.Ma):ℕ):ℤ)-((h.O-h.Oa:ℕ):ℤ))+((((X >>> h.KE) &&& h.Mb:ℕ):ℤ)-h.Ob)*((((X' >>> h.KE) &&& h.Mb:ℕ):ℤ)-h.Ob)*2^h.sc) →
      (Pn:ℤ)-Nn = enc h.K h.L (fun l => (c:ℤ)*(t₁ l+t₂ l+t₃ l)) := by
    intro Pn Nn he
    rw [he,pA,pA',pB,pB',hY,hX',add_sub_cancel_left,add_sub_cancel_left,add_sub_cancel_left,add_sub_cancel_left,
      add_sub_cancel_left,hsc,enc_smul,←enc_add h.K h.L (fun l => t₁ l+t₂ l) t₃,←enc_add h.K h.L t₁ t₂,e₁,e₂,mul_zero,pow_zero,mul_one,mul_one]
  refine put_ok (t:=t) (t':=fun l => (c:ℤ)*(t₁ l+t₂ l+t₃ l)) (v:=fun i => c*(x i*y i)) s₀ s₁ (fun l hl => ?_)
    (hall _ _ (hraw _ _ rfl rfl)) ?_ fun i => ?_
  · have := right_ne_zero_of_mul hl
    by_cases h₁ : t₁ l = 0
    · by_cases h₂ : t₂ l = 0
      · exact q₃ l fun h₃ => this (by rw [h₁,h₂,h₃]; rfl)
      · exact q₂ l h₂
    · exact q₁ l h₁
  · rw [norm1_smul]
    have m₁ : norm1 h.L (fun l => a' l+b' l+d' l) ≤ u'+w'+z' := (norm1_add.trans (add_le_add norm1_add le_rfl)).trans (by linarith)
    have m₂ : norm1 h.L (fun l => 0+b l+d l) ≤ w+z := by
      have : (fun l => 0+b l+d l) = fun l => b l+d l := by funext l; ring
      rw [this]
      exact norm1_add.trans (by linarith)
    have m₃ : norm1 h.L (fun l => t₁ l+t₂ l+t₃ l) ≤ norm1 h.L t₁+norm1 h.L t₂+norm1 h.L t₃ :=
      norm1_add.trans (add_le_add norm1_add le_rfl)
    have o₁ := n₁.trans (mul_le_mul na m₁ (norm1_nonneg _ _) (Int.natCast_nonneg _))
    have o₂ := n₂.trans (mul_le_mul na' m₂ (norm1_nonneg _ _) (Int.natCast_nonneg _))
    have o₃ := n₃.trans (mul_le_mul nb nb' (norm1_nonneg _ _) (Int.natCast_nonneg _))
    have hw : (0:ℤ) ≤ w := Int.natCast_nonneg _
    have hz : (0:ℤ) ≤ z := Int.natCast_nonneg _
    have hw' : (0:ℤ) ≤ w' := Int.natCast_nonneg _
    have hz' : (0:ℤ) ≤ z' := Int.natCast_nonneg _
    have tot : norm1 h.L (fun l => t₁ l+t₂ l+t₃ l) ≤ ((u:ℤ)+w+z)*(u'+w'+z') := by
      have e : ((u:ℤ)+w+z)*(u'+w'+z') = u*(u'+w'+z')+u'*(w+z)+w*w'+(w*z'+z*(w'+z')) := by ring
      rw [e]
      have : 0 ≤ (w:ℤ)*z'+z*(w'+z') := by positivity
      linarith
    rw [abs_of_nonneg (Int.natCast_nonneg c)]
    show _ ≤ ((mm+c*((u+w+z)*(u'+w'+z')):ℕ):ℤ)
    push_cast
    exact add_le_add s₂ (mul_le_mul_of_nonneg_left tot (Int.natCast_nonneg c))
  · have b₁ := (pair_le (L:=h.L) (f:=a) (lane_le h M (hσ i))).trans (by exact_mod_cast na : (norm1 h.L a:ℝ) ≤ u)
    have b₂ := (pair_le (L:=h.L) (f:=b) (lane_le h M (hσ i))).trans (by exact_mod_cast nb : (norm1 h.L b:ℝ) ≤ w)
    have b₃ := (pair_le (L:=h.L) (f:=d) (lane_le h M (hσ i))).trans (by exact_mod_cast nd : (norm1 h.L d:ℝ) ≤ z)
    have c₁ := (pair_le (L:=h.L) (f:=a') (lane_le h M (hσ i))).trans (by exact_mod_cast na' : (norm1 h.L a':ℝ) ≤ u')
    have c₂ := (pair_le (L:=h.L) (f:=b') (lane_le h M (hσ i))).trans (by exact_mod_cast nb' : (norm1 h.L b':ℝ) ≤ w')
    have c₃ := (pair_le (L:=h.L) (f:=d') (lane_le h M (hσ i))).trans (by exact_mod_cast nd' : (norm1 h.L d':ℝ) ≤ z')
    have key := mul_err (hx i) (hy i) b₁ b₂ b₃ c₁ c₂ c₃
    have e₄ : pair h.L (lane h M (σ i)) (fun l => (c:ℤ)*(t₁ l+t₂ l+t₃ l)) =
        c*(pair h.L (lane h M (σ i)) t₁+pair h.L (lane h M (σ i)) t₂+pair h.L (lane h M (σ i)) t₃) := by
      rw [pair_smul,pair_add,pair_add,Int.cast_natCast]
    have e₅ : pair h.L (lane h M (σ i)) (fun l => a' l+b' l+d' l) =
        pair h.L (lane h M (σ i)) a'+pair h.L (lane h M (σ i)) b'+pair h.L (lane h M (σ i)) d' := by rw [pair_add,pair_add]
    have e₆ : pair h.L (lane h M (σ i)) (fun l => 0+b l+d l) = pair h.L (lane h M (σ i)) b+pair h.L (lane h M (σ i)) d := by
      have : (fun l => 0+b l+d l) = fun l => b l+d l := by funext l; ring
      rw [this,pair_add]
    rw [e₄,w₁,w₂,w₃,e₅,e₆]
    have e₇ : c*(x i*y i)*2^(2*h.s) = c*((x i*2^h.s)*(y i*2^h.s)) := by rw [two_mul,pow_add]; ring
    rw [e₇,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg c : (0:ℝ) ≤ c)]
    show _ ≤ ((rm+c*((r*((u'+w'+z')+r')+(u+w+z)*r')+(w*z'+z*(w'+z'))):ℕ):ℝ)
    push_cast
    refine add_le_add (s₃ i) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg c))
    refine le_trans (le_of_eq ?_) key
    congr 1
    ring
end W21
