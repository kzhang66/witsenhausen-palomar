/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V22Cvt

@[expose] public section

/-! Coefficient lists, constants and the constant digit. -/
namespace W22
open W19 Finset
set_option autoImplicit false
variable {L₀ : ℕ} {ι : Type} {h : Sh} {M : Marks L₀} {σ x y : ι → ℝ}

theorem O_nonneg (hf : h.Fits L₀) {t : ℕ → ℤ} (ht : ∀ l < h.L, |t l| < 2^h.k) : (0:ℤ) ≤ h.O+enc h.K h.L t := by
  have h₂ := bias_eq ht
  rw [←hf.K,←hf.O] at h₂
  rw [h₂]; positivity
/-- Value of a coefficient list. -/
noncomputable def litV (l : List ℤ) (s : ℝ) : ℝ := ∑ j ∈ range l.length, (l.getD j 0:ℝ)*s^j
theorem litF_eq (h : Sh) (l : List ℤ) : ∀ q p n u, ∃ P N U : ℕ, litF h l q p n u = chk h (h.O+(p+P)-(n+N)) (u+U) 0 0 0 ∧
    (P:ℤ)-N = 2^q*enc h.K l.length (fun j => l.getD j 0) ∧ (U:ℤ) = ∑ j ∈ range l.length, |l.getD j 0| := by
  induction l with
  | nil => exact fun q p n u => ⟨0,0,0,rfl,by simp [enc],by simp⟩
  | cons a l ih =>
    intro q p n u
    have e : ∀ q, 2^q*enc h.K (a::l).length (fun j => (a::l).getD j 0) = 2^q*a+2^(q+h.K)*enc h.K l.length (fun j => l.getD j 0) := by
      intro q
      rw [List.length_cons,add_comm l.length 1,enc_split,pow_add]
      have h₁ : ∀ s, (a::l).getD (1+s) 0 = l.getD s 0 := fun s => by rw [add_comm]; rfl
      simp only [h₁]
      have h₂ : enc h.K 1 (fun j => (a::l).getD j 0) = a := by simp [enc]
      rw [h₂,mul_one]
      ring
    have e' : ∑ j ∈ range (a::l).length, |(a::l).getD j 0| = |a|+∑ j ∈ range l.length, |l.getD j 0| := by
      rw [List.length_cons,sum_range_succ']
      simp [add_comm]
    cases a with
    | ofNat a =>
      obtain ⟨P,N,U,h₁,h₂,h₃⟩ := ih (q+h.K) (p+a <<< q) n (u+a)
      refine ⟨a <<< q+P,N,a+U,?_,?_,?_⟩
      · refine h₁.trans ?_; congr 1 <;> omega
      · rw [e,←h₂,Nat.shiftLeft_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
      · rw [e',←h₃]; push_cast; simp
    | negSucc a =>
      obtain ⟨P,N,U,h₁,h₂,h₃⟩ := ih (q+h.K) p (n+(a+1) <<< q) (u+(a+1))
      refine ⟨P,(a+1) <<< q+N,(a+1)+U,?_,?_,?_⟩
      · refine h₁.trans ?_; congr 1 <;> omega
      · rw [e,←h₂,Nat.shiftLeft_eq,Int.negSucc_eq]; push_cast; ring
      · rw [e',←h₃,Int.negSucc_eq,abs_neg,abs_of_nonneg (by positivity)]; push_cast; ring

theorem lit_ok (hf : h.Fits L₀) (l : List ℤ) : In h M σ (fun i => litV l (σ i)/2^h.s) (lit h l) := by
  unfold lit
  cases hb : Nat.ble (List.length l) (Nat.succ h.D)
  · trivial
  have hlen : l.length ≤ h.D+1 := ble_true hb
  obtain ⟨P,N,U,h₁,h₂,h₃⟩ := litF_eq h l 0 0 0 0
  show In h M σ _ (litF h l 0 0 0 0)
  rw [h₁]
  have hE := hf.E
  have hEL := hf.E_le
  set f : ℕ → ℤ := fun j => if j < l.length then l.getD j 0 else 0 with hfd
  have hf0 : ∀ j, l.length ≤ j → f j = 0 := fun j hj => if_neg (by omega)
  have hL : h.L = l.length+(h.L-l.length) := by omega
  have e₁ : enc h.K h.L f = enc h.K l.length (fun j => l.getD j 0) := by
    rw [hL,enc_ext hf0]
    exact enc_congr fun j hj => if_pos hj
  have e₂ : norm1 h.L f = ∑ j ∈ range l.length, |l.getD j 0| := by
    rw [hL,norm1_ext hf0]
    exact sum_congr rfl fun j hj => by simp only [hfd,if_pos (mem_range.mp hj)]
  simp only [zero_add]
  refine chk_ok fun hlim => ⟨hlim,f,fun _ => 0,fun _ => 0,fun j hj => ?_,fun l hl => absurd rfl hl,fun l hl => absurd rfl hl,?_,?_,?_,?_,fun i => ?_⟩
  · have : j < l.length := by by_contra hn; exact hj (if_neg hn)
    exact ⟨by omega,by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
  · refine nosub hf hlim ?_ (norm1_zero _).le (norm1_zero _).le ?_
    · rw [e₂,h₃]
    · have : enc h.K h.L (fun l => f l+0+0) = enc h.K h.L f := enc_congr fun l _ => by ring
      rw [this,e₁,h₂,pow_zero,one_mul]
  · rw [e₂,h₃]
  · exact (norm1_zero _).le
  · exact (norm1_zero _).le
  · rw [pair_zero,div_mul_cancel₀ _ (by positivity : (2:ℝ)^h.s ≠ 0),hL,pair_ext hf0]
    have : pair l.length (lane h M (σ i)) f = litV l (σ i) := by
      unfold pair litV
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      simp only [hfd,if_pos hj']
      unfold lane
      rw [Nat.div_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      simp [gam]
    rw [this]
    simp

/-- A constant. -/
theorem con_ok (hf : h.Fits L₀) {c e : ℕ} {κ : ℝ} (hc : c < h.lim) (hκ : |κ*2^h.s-c| ≤ e) :
    In h M σ (fun _ => κ) (T.mk (h.O+c) c 0 0 e) := by
  obtain ⟨o₁,o₂,o₃,o₄⟩ := one_lane hf (c:ℤ)
  refine ⟨by simpa using hc,_,fun _ => 0,fun _ => 0,o₃,fun l hl => absurd rfl hl,fun l hl => absurd rfl hl,?_,?_,(norm1_zero _).le,(norm1_zero _).le,fun i => ?_⟩
  · rw [←enc_add h.K h.L (fun l => _+_),←enc_add,o₁]
    have : enc h.K h.L (fun _ => 0) = 0 := by simp [enc]
    rw [this]; push_cast; ring
  · rw [o₂]; simp
  · rw [o₄,pair_zero]; simpa using hκ
theorem lim_pos (hf : h.Fits L₀) : 2^60 ≤ h.lim := by
  rw [hf.lim]
  have := hf.k
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
theorem u_real (hf : h.Fits L₀) : ((h.u:ℕ):ℝ) = 2^h.s := by rw [hf.u]; push_cast; rfl
theorem u_36 (hf : h.Fits L₀) : h.u = 2^48 := by rw [hf.u,hf.s]
/-- Zero. -/
theorem zero_ok (hf : h.Fits L₀) : In h M σ (fun _ => 0) (T.mk h.O 0 0 0 0) :=
  con_ok (c:=0) (e:=0) hf (by have := lim_pos hf; omega) (by simp)

theorem magT_big {P : T} {N : ℕ} (hN : N ≤ 2^199) (hP : magT P ≤ N) : P ≠ T.bad := by
  rintro rfl
  have : magT T.bad = 2^200 := by show 1606938044258990275541962092341162602522202993782792835301376 = 2^200; norm_num
  rw [this] at hP
  have h₁ : 2^200 = 2*2^199 := by rw [pow_succ]; ring
  have h₂ : 0 < 2^199 := by positivity
  omega
theorem mag_le (hσ : ∀ i, |σ i| ≤ 1) {P : T} (hP : In h M σ x P) {N : ℕ} (hN : N ≤ 2^199) (hm : magT P ≤ N) (i : ι) :
    |x i| *2^h.s ≤ (magT P:ℝ) := mag_ok hσ hP (magT_big hN hm) i

/-! ### The constant digit -/
theorem norm_rest {L : ℕ} (hL : 0 < L) (a : ℕ → ℤ) :
    norm1 L (fun l => if l = 0 then 0 else a l) = norm1 L a-|a 0| := by
  obtain ⟨n,rfl⟩ : ∃ n, L = n+1 := ⟨L-1,by omega⟩
  unfold norm1
  rw [sum_range_succ',sum_range_succ']
  simp
theorem pair_rest {L : ℕ} (hL : 0 < L) (a : ℕ → ℤ) {y : ℕ → ℝ} (hy : y 0 = 1) :
    pair L y (fun l => if l = 0 then 0 else a l) = pair L y a-a 0 := by
  obtain ⟨n,rfl⟩ : ∃ n, L = n+1 := ⟨L-1,by omega⟩
  unfold pair
  rw [sum_range_succ',sum_range_succ']
  simp [hy]
theorem enc_rest {K L : ℕ} (hL : 0 < L) (a : ℕ → ℤ) :
    enc K L (fun l => if l = 0 then 0 else a l) = enc K L a-a 0 := by
  obtain ⟨n,rfl⟩ : ∃ n, L = n+1 := ⟨L-1,by omega⟩
  unfold enc
  rw [sum_range_succ',sum_range_succ']
  simp
/-- The constant digit read off. -/
theorem dig0 (hf : h.Fits L₀) {X u w z : ℕ} {a b c : ℕ → ℤ} (hl : u+w+z < h.lim)
    (na : norm1 h.L a ≤ u) (nb : norm1 h.L b ≤ w) (nc : norm1 h.L c ≤ z) (sb : ∀ l, b l ≠ 0 → h.pb l) (sc : ∀ l, c l ≠ 0 → h.pc l)
    (hX : (X:ℤ) = (h.O:ℤ) + enc h.K h.L (fun l => a l+b l+c l)) :
    ((ap h X:ℕ):ℤ)-((an h X:ℕ):ℤ) = a 0 ∧ ((ap h X+an h X:ℕ):ℤ) = |a 0| := by
  obtain ⟨hd,hD⟩ := InX.digits hf hl na nb nc hX
  have hL : 0 < h.L := lt_of_lt_of_le hf.E_pos hf.E_le
  have b0 : b 0 = 0 := z_of fun hn => by have := (sb 0 hn).1.1; have := hf.E_pos; omega
  have c0 : c 0 = 0 := z_of fun hn => by have := (sc 0 hn).1; have := Nat.mul_pos hf.E_pos (show 0 < 1+h.nb by omega); omega
  have h₁ : (2:ℤ)^(h.k-2) ≤ 2^h.k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have h₂ := encN_digit (K:=h.K) (L:=h.L) (l:=0) (u:=fun l => (a l+b l+c l+2^h.k).toNat)
    (fun l hl => toNat_lt ((hd l hl).trans_le h₁) (by rw [hf.K]; omega)) hL
  beta_reduce at h₂
  rw [←hD,mul_zero,Nat.shiftRight_zero,b0,c0,←hf.top] at h₂
  have h₃ := (hd 0 hL).trans_le h₁
  rw [b0,c0,add_zero,add_zero] at h₃
  have h₄ := abs_lt.mp h₃
  have h₅ : ((X &&& h.top:ℕ):ℤ) = a 0+2^h.k := by
    rw [h₂]; simp only [add_zero]; exact Int.toNat_of_nonneg (by linarith)
  have h₆ : ((h.half:ℕ):ℤ) = 2^h.k := by rw [hf.half]; push_cast; rfl
  have h₇ : ap h X = (X &&& h.top)-h.half := rfl
  have h₈ : an h X = h.half-(X &&& h.top) := rfl
  rw [h₇,h₈,abs_eq_max_neg]
  constructor <;> omega
theorem InX.near0 (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {X u w z r : ℕ} (hP : InX h M σ x X u w z r) :
    ap h X+an h X ≤ u ∧ ∀ i, |x i*2^h.s-((ap h X:ℝ)-an h X)| ≤ ((u-(ap h X+an h X)+(w+z)+r:ℕ):ℝ) := by
  obtain ⟨a,b,c,sa,sb,sc,hX,na,nb,nc,hx⟩ := hP.ex
  obtain ⟨d₁,d₂⟩ := dig0 hf hP.lim na nb nc (fun l hl => (sb l hl).1) (fun l hl => (sc l hl).2) hX
  have hL : 0 < h.L := lt_of_lt_of_le hf.E_pos hf.E_le
  have h₁ : ap h X+an h X ≤ u := by
    have := (norm1_digit (f:=a) hL).trans na
    rw [←d₂] at this
    exact_mod_cast this
  refine ⟨h₁,fun i => ?_⟩
  have e₁ := pair_rest hL a (lane_zero h M (σ i))
  have e₂ : ((norm1 h.L (fun l => if l = 0 then 0 else a l):ℤ):ℝ) ≤ ((u-(ap h X+an h X):ℕ):ℝ) := by
    rw [norm_rest hL a,←d₂]
    have : norm1 h.L a-((ap h X+an h X:ℕ):ℤ) ≤ ((u-(ap h X+an h X):ℕ):ℤ) := by omega
    exact_mod_cast this
  have p₁ := (pair_le (L:=h.L) (f:=fun l => if l = 0 then 0 else a l) (lane_le h M (hσ i))).trans e₂
  have p₂ := (pair_le (L:=h.L) (f:=b) (lane_le h M (hσ i))).trans (by exact_mod_cast nb : (norm1 h.L b:ℝ) ≤ w)
  have p₃ := (pair_le (L:=h.L) (f:=c) (lane_le h M (hσ i))).trans (by exact_mod_cast nc : (norm1 h.L c:ℝ) ≤ z)
  have p₄ := hx i
  have d₃ : (ap h X:ℝ)-an h X = a 0 := by exact_mod_cast d₁
  rw [e₁] at p₁
  rw [d₃,Nat.cast_add,Nat.cast_add,Nat.cast_add]
  rw [abs_le] at *
  constructor <;> linarith [p₁.1,p₁.2,p₂.1,p₂.2,p₃.1,p₃.2,p₄.1,p₄.2]

/-- A coarse constant value for one row. -/
theorem coarse_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {S : Shape} (M' : Marks S.L) {e : ℕ} (he : h.s+e ≤ 56) {P : T}
    (hP : In h M σ x P) (hg : good P = true) (i : ι) : Mem S M' 56 (x i/2^e) (coarse h e P) := by
  cases P with
  | bad => exact absurd hg (by simp [good,Tc])
  | mk X u w z r =>
  obtain ⟨h₁,h₂⟩ := InX.near0 hf hσ hP
  show Mem S M' 56 _ (Q.const (subZ (ap h X <<< (56-(h.s+e))) (an h X <<< (56-(h.s+e)))) ((u-(ap h X+an h X)+(w+z)+r) <<< (56-(h.s+e))))
  apply Mem.const
  rw [subZ_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  have hp : (0:ℝ) < 2^(56-(h.s+e)) := by positivity
  have e₁ : (2:ℝ)^56 = 2^h.s*2^e*2^(56-(h.s+e)) := by rw [←pow_add,←pow_add]; congr 1; omega
  have e₂ : x i/2^e*2^56-(((ap h X*2^(56-(h.s+e)):ℕ):ℤ)-((an h X*2^(56-(h.s+e)):ℕ):ℤ):ℤ) =
      (x i*2^h.s-((ap h X:ℝ)-an h X))*2^(56-(h.s+e)) := by
    rw [e₁]; push_cast; field_simp; (try ring)
  rw [e₂,abs_mul,abs_of_pos hp,Nat.cast_mul]
  push_cast
  have := h₂ i
  push_cast at this
  exact mul_le_mul_of_nonneg_right this hp.le
end W22
