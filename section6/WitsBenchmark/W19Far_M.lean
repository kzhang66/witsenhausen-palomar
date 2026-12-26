/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W19Moment

@[expose] public section

/-! ### W19Far -/
section
/-! Bounds for the cells that a row leaves out, and sums over lists of kept cells. -/
namespace W19
open Finset
set_option autoImplicit false
variable {S : Shape} {M : Marks S.L} {e : ℕ}

theorem ladder_ok (n : ℕ) (l : List ℕ) : n ≤ 2^(ladder n l) := by
  induction l with
  | nil => exact Nat.lt_two_pow_self.le
  | cons k l ih =>
    unfold ladder
    cases h : Nat.ble n (2^k)
    · exact ih
    · exact Nat.le_of_ble_eq_true h
theorem two_log {n : ℕ} (hn : 0 < n) :
    2*Real.log ((2:ℝ)^56*n) * 2^56 ≤ (lnTwo n:ℝ) := by
  have h₁ : (n:ℝ) ≤ (2:ℝ)^(bitsN n) := by
    have := ladder_ok n [18,19,20,21,22,23,24,25,26,27,28,30,32,36,40,64]
    exact_mod_cast this
  have h₂ : (2:ℝ)^56*n ≤ (2:ℝ)^(bitsN n+56) := by
    calc
      _ ≤ (2:ℝ)^56*(2:ℝ)^(bitsN n) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by rw [←pow_add]; congr 1; omega
  have hp : (0:ℝ) < (2:ℝ)^56*n := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  have h₃ := Real.log_le_log hp h₂
  rw [Real.log_pow] at h₃
  have h₄ : Real.log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
  have h₅ : (0:ℝ) ≤ ((bitsN n+56:ℕ):ℝ) := Nat.cast_nonneg _
  have h₆ := mul_le_mul_of_nonneg_left h₄ h₅
  unfold lnTwo
  push_cast at h₃ h₅ h₆ ⊢
  nlinarith

/-- A Gaussian factor below `2^-56/n`. -/
theorem tiny {n : ℕ} (hn : 0 < n) {x : ℝ} (h : (lnTwo n:ℝ) ≤ -(2*x*2^56)) :
    Real.exp x * 2^56 * n ≤ 1 := by
  have h₁ := (two_log hn).trans h
  have hp : (0:ℝ) < (2:ℝ)^56*n := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    positivity
  have h₂ : Real.log ((2:ℝ)^56*n) ≤ -x := by
    have : (0:ℝ) < 2^56 := by positivity
    nlinarith
  have h₃ : (2:ℝ)^56*n ≤ Real.exp (-x) := by
    rw [←Real.exp_log hp]
    exact Real.exp_le_exp.mpr h₂
  calc
    _ = Real.exp x * ((2:ℝ)^56*n) := by ring
    _ ≤ Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le
    _ = 1 := by rw [←Real.exp_add]; simp

theorem gapN_ok {y u b : ℝ} {Y U : Q} {bN : ℕ} (hy : Mem S M 56 y Y) (hu : Mem S M 56 u U)
    (hb : b*2^56 ≤ bN) :
    (gapN Y U bN:ℝ) ≤ max 0 ((|y-u| -b)*2^56) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have h₁ := hy.dev
  have h₂ := hu.dev
  have h₃ : |((Y.a-U.a:ℤ):ℝ)| ≤ |y-u| *2^56 + Y.dev + U.dev := by
    have h₄ : ((Y.a-U.a:ℤ):ℝ) = (y-u)*2^56 + -(y*2^56-Y.a) + (u*2^56-U.a) := by push_cast; ring
    rw [h₄]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg,abs_mul,abs_of_pos hp]
    linarith
  unfold gapN
  by_cases h : Y.dev+U.dev+bN ≤ (Y.a-U.a).natAbs
  · refine le_max_of_le_right ?_
    rw [Nat.cast_sub h,natAbs_real]
    push_cast at h₃ ⊢
    linarith
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    simp

/-- The square used by the tests. -/
theorem gapN_sq {y u b : ℝ} {Y U : Q} {bN : ℕ} (hy : Mem S M 56 y Y) (hu : Mem S M 56 u U)
    (hb : b*2^56 ≤ bN) {β : ℝ} (hβ : |β| ≤ b) :
    ((gapN Y U bN*gapN Y U bN:ℕ):ℝ) ≤ (y-u-β)^2*2^112 := by
  have h₁ := gapN_ok hy hu hb
  have h₂ : max 0 ((|y-u| -b)*2^56) ≤ |y-u-β| *2^56 := by
    refine max_le (by positivity) (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have := abs_sub_abs_le_abs_sub (y-u) β
    linarith
  have h₃ := h₁.trans h₂
  push_cast
  calc
    _ ≤ (|y-u-β| *2^56)*(|y-u-β| *2^56) := mul_le_mul h₃ h₃ (Nat.cast_nonneg _) (by positivity)
    _ = |y-u-β|^2*2^112 := by ring
    _ = _ := by rw [sq_abs]

/-- Sums over a list of kept indices. -/
theorem fold_add {α : Type*} (l : List α) (f : α → ℝ) (q : α → Q)
    (h : ∀ x ∈ l, Mem S M e (f x) (q x)) {a : ℝ} {A : Q} (hA : Mem S M e a A) :
    Mem S M e (a+(l.map f).sum) (l.foldl (fun A x => A.add (q x)) A) := by
  induction l generalizing a A with
  | nil => simpa using hA
  | cons x l ih =>
    have h₁ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (hA.add (h x List.mem_cons_self))
    rw [List.map_cons,List.sum_cons,←add_assoc]
    exact h₁

/-- Split a full sum into kept and omitted indices. -/
theorem keep_sum {C : ℕ} {l : List ℕ} (hl : l.Nodup) (hs : ∀ i ∈ l, i < C) (f : ℕ → ℝ) :
    ∑ i ∈ range C, f i = (l.map f).sum + ∑ i ∈ range C, if i ∈ l then 0 else f i := by
  have h₁ : (l.map f).sum = ∑ i ∈ range C, if i ∈ l then f i else 0 := by
    rw [←List.sum_toFinset f hl,←sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [List.mem_toFinset,mem_filter,mem_range]
    exact ⟨fun h => ⟨hs i h,h⟩,fun h => h.2⟩
  rw [h₁,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem omitted {C : ℕ} {l : List ℕ} {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i < C, i ∉ l → |f i| ≤ c) : |∑ i ∈ range C, if i ∈ l then 0 else f i| ≤ C*c := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => c) fun i hi => ?_).trans (by simp)
  split_ifs with hh
  · simpa using hc
  · exact h i (mem_range.mp hi) hh

/-- A full sum over the cells is enclosed by the fold over the kept ones. -/
theorem kept_mem {C : ℕ} {l : List ℕ} (hl : l.Nodup) (hs : ∀ i ∈ l, i < C) {f : ℕ → ℝ}
    {q : ℕ → Q} (h : ∀ i ∈ l, Mem S M e (f i) (q i)) {c : ℕ}
    (ho : ∀ i < C, i ∉ l → |f i| *2^e ≤ 1) (hc : C ≤ c) :
    Mem S M e (∑ i ∈ range C, f i) (l.foldl (fun A i => A.add (q i)) ⟨0,0,0,0,0,c⟩) := by
  have hp : (0:ℝ) < 2^e := by positivity
  have h₁ : Mem S M e (∑ i ∈ range C, if i ∈ l then 0 else f i) ⟨0,0,0,0,0,c⟩ := by
    refine Mem.bound S M e ?_
    have h₂ := omitted (C:=C) (l:=l) (f:=f) (c:=1/2^e) (by positivity) (fun i hi hn => by
      rw [le_div_iff₀ hp]
      exact ho i hi hn)
    rw [abs_mul,abs_of_pos hp]
    calc
      _ ≤ ((C:ℝ)*(1/2^e))*2^e := mul_le_mul_of_nonneg_right h₂ hp.le
      _ = (C:ℝ) := by field_simp
      _ ≤ _ := by exact_mod_cast hc
  rw [keep_sum hl hs f,add_comm]
  exact fold_add l f q h h₁

end W19
end

/-! ### W19Site -/
section
/-! Families given by lists, and the series of the observation side. -/
namespace W19
open Finset
set_option autoImplicit false

/-- A list of length `n` whose entries satisfy `R`. -/
def Fam {α : Type*} (n : ℕ) (l : List α) (R : ℕ → α → Prop) : Prop :=
  l.length = n ∧ ∀ i (h : i < l.length), R i l[i]

namespace Fam
variable {α α' α'' : Type*} {n : ℕ} {l : List α} {l' : List α'}
theorem nil {R : ℕ → α → Prop} : Fam 0 [] R := ⟨rfl,fun i h => absurd h (Nat.not_lt_zero i)⟩
theorem cons {R : ℕ → α → Prop} {a : α} (h : R 0 a) (h' : Fam n l (fun i => R (i+1))) :
    Fam (n+1) (a::l) R := by
  refine ⟨by rw [List.length_cons,h'.1],fun i hi => ?_⟩
  cases i with
  | zero => exact h
  | succ i => exact h'.2 i (Nat.lt_of_succ_lt_succ hi)
theorem map {R : ℕ → α → Prop} {R' : ℕ → α' → Prop} (h : Fam n l R) (f : α → α')
    (hf : ∀ i a, i < n → R i a → R' i (f a)) : Fam n (l.map f) R' := by
  refine ⟨by rw [List.length_map,h.1],fun i hi => ?_⟩
  rw [List.length_map] at hi
  rw [List.getElem_map]
  exact hf i _ (h.1 ▸ hi) (h.2 i hi)
theorem self (l : List α) : Fam l.length l (fun i a => l[i]? = some a) :=
  ⟨rfl,fun i hi => List.getElem?_eq_getElem hi⟩
theorem range (n : ℕ) : Fam n (List.range n) (fun i a => a = i) :=
  ⟨List.length_range,fun i hi => List.getElem_range hi⟩
theorem zip {R : ℕ → α → Prop} {R' : ℕ → α' → Prop} {R'' : ℕ → α'' → Prop} (h : Fam n l R)
    (h' : Fam n l' R') (f : α → α' → α'')
    (hf : ∀ i a b, i < n → R i a → R' i b → R'' i (f a b)) : Fam n (List.zipWith f l l') R'' := by
  have hl : (List.zipWith f l l').length = n := by
    rw [List.length_zipWith,h.1,h'.1,Nat.min_self]
  refine ⟨hl,fun i hi => ?_⟩
  rw [List.getElem_zipWith]
  have hn : i < n := hl ▸ hi
  exact hf i _ _ hn (h.2 i (h.1.symm ▸ hn)) (h'.2 i (h'.1.symm ▸ hn))
theorem mono {R R' : ℕ → α → Prop} (h : Fam n l R) (hr : ∀ i a, i < n → R i a → R' i a) :
    Fam n l R' := ⟨h.1,fun i hi => hr i _ (h.1 ▸ hi) (h.2 i hi)⟩
end Fam

variable {S : Shape} {M : Marks S.L}

/-- `K (R/4)^m/m!`. -/
noncomputable def wR (K R : ℝ) (m : ℕ) : ℝ := K*((R/4)^m/(m.factorial:ℝ))
noncomputable def w1R (K R : ℝ) (m : ℕ) : ℝ := if 1 ≤ m then wR K R (m-1) else 0
noncomputable def w2R (K R : ℝ) (m : ℕ) : ℝ := if 2 ≤ m then wR K R (m-2) else 0

theorem w1_next (K R : ℝ) (m : ℕ) : w1R K R (m+1) = wR K R m := by simp [w1R]
theorem w2_next (K R : ℝ) (m : ℕ) : w2R K R (m+1) = w1R K R m := by
  cases m with
  | zero => simp [w1R,w2R]
  | succ m => simp [w1R,w2R]
theorem wR_next (K R : ℝ) (m : ℕ) : wR K R m*(R/4)*(1/((m:ℝ)+1)) = wR K R (m+1) := by
  unfold wR
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  have h₁ : (m.factorial:ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h₂ : (m:ℝ)+1 ≠ 0 := by positivity
  field_simp

/-- The stored site coefficient. -/
noncomputable def siteC (K R e : ℝ) (m : ℕ) : ℝ := K*Λ R e m/4^m

theorem siteC_eq (K R e : ℝ) (m : ℕ) : siteC K R e m =
    wR K R m*(e*R+1) + w1R K R m*((R-e)/4) - w2R K R m*(((1:ℤ):ℝ)/2^4) := by
  match m with
  | 0 => simp [siteC,wR,w1R,w2R,Λ,-mul_eq_mul_left_iff]; ring
  | 1 => simp [siteC,wR,w1R,w2R,Λ,-mul_eq_mul_left_iff]; ring
  | m+2 =>
    have h₁ : 1 ≤ m+2 := by omega
    have h₂ : 2 ≤ m+2 := by omega
    have h₃ : m+2-1 = m+1 := by omega
    have h₄ : m+2-2 = m := by omega
    simp only [siteC,wR,w1R,w2R,Λ,h₁,h₂,h₃,h₄,if_true,div_pow]
    have h₅ : ((m+2).factorial:ℝ) ≠ 0 := by exact_mod_cast (m+2).factorial_ne_zero
    have h₆ : ((m+1).factorial:ℝ) ≠ 0 := by exact_mod_cast (m+1).factorial_ne_zero
    have h₇ : (m.factorial:ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have h₈ : (4:ℝ)^(m+2) = 4^m*16 := by rw [pow_add]; norm_num
    have h₉ : (4:ℝ)^(m+1) = 4^m*4 := by rw [pow_succ]
    have h₀ : (4:ℝ)^m ≠ 0 := by positivity
    rw [h₈,h₉]
    push_cast
    field_simp
    ring

theorem unitQ_ok (S : Shape) (M : Marks S.L) : Mem S M 56 1 unitQ :=
  Mem.const S M 56 (by norm_num [ONE])

theorem inv_step (m : ℕ) : |1/((m:ℝ)+1)*2^62 - (((2:ℤ)^62/((m:ℤ)+1):ℤ):ℝ)| ≤ 1 := by
  have h := floor_div ((2:ℤ)^62) (N:=m+1) (Nat.succ_pos m)
  have h₁ : (((2:ℤ)^62:ℤ):ℝ)/((m+1:ℕ):ℝ) = 1/((m:ℝ)+1)*2^62 := by
    push_cast
    ring
  rw [h₁] at h
  simpa using h

theorem series_ok (hS : S.Fits) (hs : S.s = 56) {K R e : ℝ} {r p₀ p₁ : Q} (hr : Mem S M 56 (R/4) r)
    (h₀ : Mem S M 56 (e*R+1) p₀) (h₁ : Mem S M 56 ((R-e)/4) p₁) (n m : ℕ) {w2 w1 w : Q}
    (hw2 : Mem S M 56 (w2R K R m) w2) (hw1 : Mem S M 56 (w1R K R m) w1) (hw : Mem S M 56 (wR K R m) w) :
    Fam n (series S r p₀ p₁ n m w2 w1 w) (fun t q => Mem S M 56 (siteC K R e (m+t)) q) := by
  have hq : 62 ≤ S.F.k := by have := hS.wide; omega
  have hq4 : 4 ≤ S.F.k := by omega
  induction n generalizing m w2 w1 w with
  | zero => exact Fam.nil
  | succ n ih =>
    unfold series
    simp only [Q.force_eq]
    have hL := (((hw.times' hS hs h₀).add (hw1.times' hS hs h₁)).sub (hw2.scale hS hq4 1)).tidy hS
    rw [←siteC_eq] at hL
    have hn : Mem S M 56 (wR K R (m+1)) (S.near ((2:ℤ)^62/((m:ℤ)+1)) 62 (S.mul w r)) := by
      have := (hw.times' hS hs hr).near hS hq (inv_step m)
      rwa [wR_next] at this
    refine Fam.cons (by simpa using hL) ?_
    have h₂ := ih (m+1) (w2:=w1) (w1:=w) (by rwa [w2_next]) (by rwa [w1_next]) hn
    refine h₂.mono fun i a _ h => ?_
    rwa [show m+(i+1) = m+1+i by omega]

/-- The remainder of the site series. -/
theorem siteTail_ok (hS : S.Fits) {K R e b : ℝ} {MT bN : ℕ} (hMT : 1 ≤ MT) {Rq p₀ p₁ G : Q}
    (hK : 0 ≤ K) (hR : Mem S M 56 R Rq) (h₀ : Mem S M 56 (e*R+1) p₀) (h₁ : Mem S M 56 (R-e) p₁)
    (hG : Mem S M 56 K G) (hb₀ : 0 ≤ b) (hb : b*2^56 ≤ bN) {β : ℝ} (hβ : |β| ≤ b) :
    |K*(((e+β)*(R-β)+1)*Real.exp (R*β)) - ∑ m ∈ range (MT+1), siteC K R e m*(4*β)^m| * 2^56 ≤
      siteTail MT bN Rq p₀ p₁ G := by
  have hp : (0:ℝ) < 2^56 := by positivity
  obtain ⟨n,rfl⟩ : ∃ n, MT = n+1 := ⟨MT-1,by omega⟩
  have mag : ∀ {x : ℝ} {P : Q}, Mem S M 56 x P → |x| *2^56 ≤ P.mag := fun {x P} h => by
    have := h.mag
    rwa [abs_mul,abs_of_pos hp] at this
  have hsum : ∑ m ∈ range (n+1+1), siteC K R e m*(4*β)^m = K*∑ m ∈ range (n+2), Λ R e m*β^m := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    unfold siteC
    rw [mul_pow]
    have : (4:ℝ)^m ≠ 0 := by positivity
    field_simp
  rw [hsum,←mul_sub,abs_mul,abs_of_nonneg hK]
  have he := site_error (R:=R) (e:=e) (β:=β) (b:=b) n hβ taylor_exp
  set E := Real.exp (|R| *b) with hE
  have hE₀ : 0 ≤ E := (Real.exp_pos _).le
  set rb := Rq.mag*bN/ONE+1 with hrb
  set EN := expU rb/16+1 with hEN
  have hy : |R| *b*2^56 ≤ rb := up_mul (abs_nonneg _) hb₀ (mag hR) hb
  have hy₀ : 0 ≤ |R| *b := by positivity
  have hEE : E*2^56 ≤ EN := by
    have h₂ := expU_ok hy
    have h₃ := (Nat.lt_div_mul_add (a:=expU rb) (b:=16) (by norm_num)).le
    have h₄ : (expU rb:ℝ) ≤ ((expU rb/16:ℕ):ℝ)*16+16 := by exact_mod_cast h₃
    rw [hEN]
    push_cast at h₄ ⊢
    have h₅ : E*2^60 = E*2^56*16 := by ring
    rw [←hE,h₅] at h₂
    linarith
  have t₂ := tailN_ok (n+2) hy₀ hE₀ hy hEE
  have t₁ := tailN_ok (n+1) hy₀ hE₀ hy hEE
  have t₀ := tailN_ok n hy₀ hE₀ hy hEE
  have hbb : b*b*2^56 ≤ ((bN*bN/ONE+1:ℕ):ℝ) := up_mul hb₀ hb₀ hb hb
  have hpb : |R-e| *b*2^56 ≤ ((p₁.mag*bN/ONE+1:ℕ):ℝ) := up_mul (abs_nonneg _) hb₀ (mag h₁) hb
  have a₂ := up_mul (by positivity) (abs_nonneg (e*R+1)) t₂ (mag h₀)
  have a₁ := up_mul (by positivity) (by positivity) t₁ hpb
  have a₀ := up_mul (by positivity) (by positivity) t₀ hbb
  have total : (|1+e*R| *((|R| *b)^(n+2)/((n+2).factorial:ℝ)) +
        |R-e| *b*((|R| *b)^(n+1)/((n+1).factorial:ℝ)) +
        b^2*((|R| *b)^n/(n.factorial:ℝ))) * E * 2^56 ≤
      ((tailN (n+1+1) rb EN*p₀.mag/ONE + tailN (n+1) rb EN*(p₁.mag*bN/ONE+1)/ONE +
        tailN (n+1-1) rb EN*(bN*bN/ONE+1)/ONE + 3:ℕ):ℝ) := by
    have h₅ : n+1-1 = n := by omega
    rw [h₅]
    push_cast at a₂ a₁ a₀ ⊢
    rw [show |1+e*R| = |e*R+1| by rw [add_comm]]
    have h₆ : (|e*R+1| *((|R| *b)^(n+2)/((n+2).factorial:ℝ)) +
        |R-e| *b*((|R| *b)^(n+1)/((n+1).factorial:ℝ)) +
        b^2*((|R| *b)^n/(n.factorial:ℝ))) * E * 2^56 =
        (|R| *b)^(n+2)/((n+2).factorial:ℝ)*E*|e*R+1| *2^56 +
        (|R| *b)^(n+1)/((n+1).factorial:ℝ)*E*(|R-e| *b)*2^56 +
        (|R| *b)^n/(n.factorial:ℝ)*E*(b*b)*2^56 := by ring
    rw [h₆]
    linarith
  have hKG : K*2^56 ≤ G.mag := by
    have := mag hG
    rwa [abs_of_nonneg hK] at this
  have h₇ := up_mul (by positivity) hK total hKG
  refine le_trans ?_ h₇
  have h₈ := mul_le_mul_of_nonneg_left he hK
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right h₈ hp.le
    _ = _ := by ring

end W19
end
