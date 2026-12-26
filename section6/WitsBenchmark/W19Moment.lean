/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.W19Eval
public import WitsBenchmark.W19Real

@[expose] public section

/-! The moments of a cell computed by `moments` contain the real moments. -/
namespace W19
open Finset
set_option autoImplicit false
variable {S : Shape} {M : Marks S.L} {e : ℕ}

/-- Consecutive members of a list of values. -/
def HasL (S : Shape) (M : Marks S.L) (e : ℕ) : (ℕ → ℝ) → List Q → Prop
  | _,[] => True
  | x,P::l => Mem S M e (x 0) P ∧ HasL S M e (fun n => x (n+1)) l

theorem HasL.drop {x : ℕ → ℝ} {l : List Q} (h : HasL S M e x l) (m : ℕ) :
    HasL S M e (fun n => x (n+m)) (l.drop m) := by
  induction m generalizing x l with
  | zero => simpa using h
  | succ m ih =>
    cases l with
    | nil => simp [HasL]
    | cons P l =>
      have hh := ih h.2
      simpa [add_assoc,add_comm,add_left_comm] using hh

theorem HasL.take {x : ℕ → ℝ} {l : List Q} (h : HasL S M e x l) (m : ℕ) :
    HasL S M e x (l.take m) := by
  induction m generalizing x l with
  | zero => simp [HasL]
  | succ m ih =>
    cases l with
    | nil => simp [HasL]
    | cons P l => exact ⟨h.1,ih h.2⟩

theorem floor_div (a : ℤ) {N : ℕ} (hN : 0 < N) :
    |(a:ℝ)/(N:ℝ) - ((a/(N:ℤ):ℤ):ℝ)| ≤ 1 := by
  have hp : (0:ℤ) < N := by exact_mod_cast hN
  have h₁ := Int.mul_ediv_add_emod a (N:ℤ)
  have h₂ := Int.emod_nonneg a hp.ne'
  have h₃ := Int.emod_lt_of_pos a hp
  have hq : (0:ℝ) < N := by exact_mod_cast hN
  have he : (a:ℝ)/(N:ℝ) - ((a/(N:ℤ):ℤ):ℝ) = ((a%(N:ℤ):ℤ):ℝ)/(N:ℝ) := by
    rw [div_sub' hq.ne',div_left_inj' hq.ne']
    have : (a:ℝ) = (N:ℝ)*((a/(N:ℤ):ℤ):ℝ)+((a%(N:ℤ):ℤ):ℝ) := by exact_mod_cast h₁.symm
    linarith
  rw [he,abs_of_nonneg (div_nonneg (by exact_mod_cast h₂) hq.le),div_le_one hq]
  exact_mod_cast h₃.le

theorem ONE_real : ((ONE:ℕ):ℝ) = 2^56 := by norm_num [ONE]
theorem ONE_int : ((ONE:ℕ):ℤ) = 2^56 := by norm_num [ONE]

theorem coefP_ok (r0 : ℤ) (l : ℕ) :
    |((r0:ℝ)/2^10)^l/(l.factorial:ℝ)*2^56 - (coefP r0 l:ℝ)| ≤ 1 := by
  have hN : 0 < l.factorial*2^(10*l) := by positivity
  have h := floor_div (r0^l*(ONE:ℤ)) hN
  have he : ((r0:ℝ)/2^10)^l/(l.factorial:ℝ)*2^56 =
      ((r0^l*(ONE:ℤ):ℤ):ℝ)/((l.factorial*2^(10*l):ℕ):ℝ) := by
    rw [ONE_int]
    push_cast
    rw [div_pow,←pow_mul]
    field_simp
    rw [show (72057594037927936:ℝ) = 2^56 by norm_num]
  rw [he]
  exact h

/-- A value times a coefficient that is known at scale `2^56`. -/
theorem Mem.coef {x c : ℝ} {P : Q} (h : Mem S M 56 x P) {k : ℤ} (hc : |c*2^56-k| ≤ 1) :
    Mem S M 112 (c*x) ((P.times k).pad P.mag) := by
  have h₁ : Mem S M 112 (k*x/2^56) (P.times k) := by
    obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := (h.times k).ex
    refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
    have he : (k:ℝ)*x/2^56*2^112 = k*x*2^56 := by ring
    rwa [he]
  refine h₁.weaken ?_
  have he : c*x*2^112 - (k:ℝ)*x/2^56*2^112 = (c*2^56-k)*(x*2^56) := by ring
  rw [he,abs_mul]
  calc
    _ ≤ 1*(P.mag:ℝ) := mul_le_mul hc h.mag (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem zeroQ_ok (S : Shape) (M : Marks S.L) (e : ℕ) : Mem S M e 0 zeroQ :=
  Mem.const S M e (by simp)

theorem dotP_ok (r0 : ℤ) {x : ℕ → ℝ} {m : List Q} (h : HasL S M 56 x m) (l : ℕ) :
    Mem S M 112 (∑ i ∈ range m.length, ((r0:ℝ)/2^10)^(l+i)/((l+i).factorial:ℝ) * x i)
      (dotP r0 l m) := by
  induction m generalizing x l with
  | nil => simpa [dotP] using zeroQ_ok S M 112
  | cons P m ih =>
    have h₁ := h.1.coef (coefP_ok r0 l)
    have h₂ := ih h.2 (l+1)
    have h₃ := h₁.add h₂
    rw [List.length_cons,sum_range_succ',add_comm]
    have he : ∑ i ∈ range m.length, ((r0:ℝ)/2^10)^(l+(i+1))/((l+(i+1)).factorial:ℝ) * x (i+1) =
        ∑ i ∈ range m.length, ((r0:ℝ)/2^10)^(l+1+i)/((l+1+i).factorial:ℝ) * x (i+1) := by
      refine sum_congr rfl fun i _ => ?_
      rw [show l+(i+1) = l+1+i by omega]
    rw [he]
    exact h₃

theorem tailN_ok {y E : ℝ} {yN EN : ℕ} (n : ℕ) (hy : 0 ≤ y) (hE : 0 ≤ E) (h₁ : y*2^56 ≤ yN)
    (h₂ : E*2^56 ≤ EN) : y^n/(n.factorial:ℝ)*E*2^56 ≤ tailN n yN EN := by
  have hN : 0 < n.factorial*2^(56*n) := by positivity
  have h₃ : y^n/(n.factorial:ℝ)*E*2^56 ≤ ((yN^n*EN:ℕ):ℝ)/((n.factorial*2^(56*n):ℕ):ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hN)]
    push_cast
    have h₄ : (y*2^56)^n*(E*2^56) ≤ (yN:ℝ)^n*EN :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ n) h₂ (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) h₄
    rw [mul_pow,←pow_mul]
    field_simp
  refine h₃.trans ?_
  unfold tailN
  have h₄ := (Nat.lt_div_mul_add (a:=yN^n*EN) (b:=n.factorial*2^(56*n)) hN).le
  rw [div_le_iff₀ (by exact_mod_cast hN)]
  have h₅ : ((yN^n*EN:ℕ):ℝ) ≤ ((yN^n*EN/(n.factorial*2^(56*n)):ℕ):ℝ)*((n.factorial*2^(56*n):ℕ):ℝ)+
      ((n.factorial*2^(56*n):ℕ):ℝ) := by exact_mod_cast h₄
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact h₅

/-- Rounded-up product at scale `2^56`. -/
theorem up_mul {x y : ℝ} {a b : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h₁ : x*2^56 ≤ a) (h₂ : y*2^56 ≤ b) :
    x*y*2^56 ≤ ((a*b/ONE+1:ℕ):ℝ) := by
  have hN : 0 < ONE := by unfold ONE; positivity
  have h₃ := (Nat.lt_div_mul_add (a:=a*b) (b:=ONE) hN).le
  have h₄ : ((a*b:ℕ):ℝ) ≤ ((a*b/ONE:ℕ):ℝ)*2^56+2^56 := by
    have : ((a*b:ℕ):ℝ) ≤ ((a*b/ONE:ℕ):ℝ)*((ONE:ℕ):ℝ)+((ONE:ℕ):ℝ) := by exact_mod_cast h₃
    rw [ONE_real] at this
    exact this
  have h₅ : (x*2^56)*(y*2^56) ≤ (a:ℝ)*b := mul_le_mul h₁ h₂ (by positivity) (Nat.cast_nonneg _)
  push_cast at h₄ ⊢
  have hp : (0:ℝ) < 2^56 := by positivity
  refine le_of_mul_le_mul_right ?_ hp
  calc
    x*y*2^56*2^56 = (x*2^56)*(y*2^56) := by ring
    _ ≤ _ := h₅
    _ ≤ _ := h₄
    _ = _ := by ring

/-- The real data of one cell and what the stored numbers say about them. -/
structure CellOK (S : Shape) (M : Marks S.L) (MS : ℕ) (C : Cell) (U τ : ℝ)
    (ω β : Fin 48 → ℝ) : Prop where
  U : Mem S M 56 U C.U
  tau : Mem S M 56 τ C.tau
  mu : HasL S M 56 (fun m => ∑ k, ω k * (4*β k)^m) C.mu
  len : C.mu.length = MS+5
  pos : ∀ k, 0 ≤ ω k
  b : ∀ k, |β k| *2^56 ≤ C.b
  w0 : (∑ k, ω k)*2^56 ≤ C.w0

theorem expU_ok {y : ℝ} {a : ℕ} (h : y*2^56 ≤ a) : Real.exp y * 2^60 ≤ expU a := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have hy : y ≤ (a:ℝ)/2^56 := by rwa [le_div_iff₀ hp]
  unfold expU
  cases ha : Nat.ble a (2^62)
  · have h₁ : y ≤ ((a/ONE+1:ℕ):ℝ) := by
      refine hy.trans ?_
      have h₂ := (Nat.lt_div_mul_add (a:=a) (b:=ONE) (by unfold ONE; positivity)).le
      have h₃ : (a:ℝ) ≤ ((a/ONE:ℕ):ℝ)*2^56+2^56 := by
        have : (a:ℝ) ≤ ((a/ONE:ℕ):ℝ)*((ONE:ℕ):ℝ)+((ONE:ℕ):ℝ) := by exact_mod_cast h₂
        rw [ONE_real] at this
        exact this
      rw [div_le_iff₀ hp]
      push_cast
      linarith
    refine (mul_le_mul_of_nonneg_right (exp_nat h₁) (by positivity)).trans (le_of_eq ?_)
    simp only [cond_false]
    push_cast
    rw [pow_add]
  · have h₀ : |((a:ℤ):ℝ)| ≤ 2^62 := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.le_of_ble_eq_true ha
    have h₁ := (expI_ok h₀).2
    simp only [cond_true]
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)) h₁
    simpa using hy

/-- Move the constant term. -/
theorem Mem.move {x : ℝ} {P : Q} (h : Mem S M e x P) (k : ℤ) :
    Mem S M e (x-k/2^e) ⟨P.a-k,P.b,P.c,P.w,P.z,P.r⟩ := by
  obtain ⟨f,g,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.ex
  refine ⟨f,g,h₀,h₁,h₂,h₃,h₄,?_⟩
  have he : (x-(k:ℝ)/2^e)*2^e - (((P.a-k:ℤ):ℝ) + pair S.L M.μ f + pair S.L M.ν g) =
      x*2^e - (P.a + pair S.L M.μ f + pair S.L M.ν g) := by
    rw [sub_mul,div_mul_cancel₀ _ (by positivity : (2:ℝ)^e ≠ 0)]
    push_cast
    ring
  change |(x-(k:ℝ)/2^e)*2^e - (((P.a-k:ℤ):ℝ) + pair S.L M.μ f + pair S.L M.ν g)| ≤ _
  rw [he]
  exact h₅

theorem Mem.half (hS : S.Fits) {x : ℝ} {P : Q} (h : Mem S M e x P) : Mem S M e (x/2) (half S P) := by
  have := h.scale hS (by have := hS.wide; omega : 1 ≤ S.F.k) 1
  have he : x*(((1:ℤ):ℝ)/2^1) = x/2 := by push_cast; ring
  rwa [he] at this
theorem Mem.quarter (hS : S.Fits) {x : ℝ} {P : Q} (h : Mem S M e x P) :
    Mem S M e (x/4) (quarter S P) := by
  have := h.scale hS (by have := hS.wide; omega : 2 ≤ S.F.k) 1
  have he : x*(((1:ℤ):ℝ)/2^2) = x/4 := by push_cast; ring
  rwa [he] at this
theorem Mem.times' (hS : S.Fits) (hs : S.s = 56) {x y : ℝ} {P R : Q} (h : Mem S M 56 x P)
    (h' : Mem S M 56 y R) : Mem S M 56 (x*y) (S.mul P R) := by
  have := Mem.mul hS (hs ▸ h) (hs ▸ h')
  rwa [hs] at this

/-- Real moments of a cell. -/
noncomputable def cellP (ω β : Fin 48 → ℝ) (R : ℝ) (s : ℕ) : ℝ :=
  ∑ k, ω k * Real.exp (R*β k) * β k^s

theorem moments_ok (hS : S.Fits) (hs : S.s = 56) {MS : ℕ} {C : Cell} {U τ : ℝ} {ω β : Fin 48 → ℝ}
    (hC : CellOK S M MS C U τ ω β) {R : ℝ} {Rq : Q} (hR : Mem S M 56 R Rq) :
    Mem S M 56 (cellP ω β R 0) (moments S MS C Rq).1 ∧
    Mem S M 56 (cellP ω β R 1) (moments S MS C Rq).2.1 ∧
    Mem S M 56 (cellP ω β R 2) (moments S MS C Rq).2.2 := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have h56 : 56 ≤ S.F.k := by have := hS.wide; omega
  set r0 : ℤ := (Rq.a+2^47) >>> 48 with hr0
  set r : ℝ := (r0:ℝ)/2^10 with hr
  set d : ℝ := (R-(r0:ℝ)/2^8)/4 with hd
  set b : ℝ := (C.b:ℝ)/2^56 with hb
  have hb₀ : 0 ≤ b := by positivity
  have hβ : ∀ k, |4*β k| ≤ 4*b := fun k => by
    have := hC.b k
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rwa [hb,le_div_iff₀ hp]
  have hRd : R = 4*(r+d) := by rw [hr,hd]; ring
  -- the shifted argument
  have he : Mem S M 56 d (quarter S ⟨Rq.a-r0*2^48,Rq.b,Rq.c,Rq.w,Rq.z,Rq.r⟩) := by
    have h₁ := (hR.move (r0*2^48)).quarter hS
    have h₂ : (R-((r0*2^48:ℤ):ℝ)/2^56)/4 = d := by
      rw [hd]
      push_cast
      ring
    rwa [h₂] at h₁
  set eq := quarter S ⟨Rq.a-r0*2^48,Rq.b,Rq.c,Rq.w,Rq.z,Rq.r⟩ with heq
  -- the five sums
  let μ : ℕ → ℝ := fun m => ∑ k, ω k * (4*β k)^m
  let Z : ℕ → ℝ := fun m => ∑ l ∈ range (MS+1), r^l/(l.factorial:ℝ) * μ (l+m)
  have hZ : ∀ m ≤ 4, Mem S M 56 (Z m) (S.down 56 (dotP r0 0 ((C.mu.drop m).take (MS+1)))) := by
    intro m hm
    have h₁ := dotP_ok r0 ((hC.mu.drop m).take (MS+1)) 0
    have h₂ : ((C.mu.drop m).take (MS+1)).length = MS+1 := by
      rw [List.length_take,List.length_drop,hC.len]
      omega
    rw [h₂] at h₁
    simp only [zero_add] at h₁
    exact Mem.down hS h56 h₁
  -- the common remainder
  set rb := r0.natAbs*C.b/2^8+1 with hrb
  set q := 4*eq.mag*C.b/ONE+1 with hq
  set E := expU rb*expU q/2^64+1 with hE
  set t := (2*tailN (MS+1) rb E+tailN 3 q E)*C.w0/ONE+1 with ht
  have hy₁ : |r| *(4*b)*2^56 ≤ rb := by
    have h₁ : |r| *(4*b)*2^56 = ((r0.natAbs*C.b:ℕ):ℝ)/2^8 := by
      rw [hr,hb,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^10)]
      push_cast [natAbs_real]
      field_simp
      ring
    rw [h₁,hrb,div_le_iff₀ (by positivity)]
    have h₂ := (Nat.lt_div_mul_add (a:=r0.natAbs*C.b) (b:=2^8) (by positivity)).le
    have h₃ : ((r0.natAbs*C.b:ℕ):ℝ) ≤ ((r0.natAbs*C.b/2^8:ℕ):ℝ)*((2^8:ℕ):ℝ)+((2^8:ℕ):ℝ) := by
      exact_mod_cast h₂
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine h₃.trans (le_of_eq ?_)
    norm_num
  have hy₂ : |d| *(4*b)*2^56 ≤ q := by
    have h₁ : |d| *2^56 ≤ eq.mag := by
      have := he.mag
      rwa [abs_mul,abs_of_pos hp] at this
    have h₂ : (4*b)*2^56 ≤ ((4*C.b:ℕ):ℝ) := by
      rw [hb]
      push_cast
      rw [mul_assoc,div_mul_cancel₀ _ hp.ne']
    have h₃ := up_mul (abs_nonneg d) (by positivity : (0:ℝ) ≤ 4*b) h₁ h₂
    refine h₃.trans (le_of_eq ?_)
    rw [hq]
    congr 3
    ring
  have hEE : Real.exp (|r| *(4*b))*Real.exp (|d| *(4*b))*2^56 ≤ E := by
    have h₁ := expU_ok hy₁
    have h₂ := expU_ok hy₂
    have h₃ := mul_le_mul h₁ h₂ (by positivity) (Nat.cast_nonneg _)
    have h₄ : Real.exp (|r| *(4*b))*Real.exp (|d| *(4*b))*2^56 =
        (Real.exp (|r| *(4*b))*2^60)*(Real.exp (|d| *(4*b))*2^60)/2^64 := by ring
    rw [h₄,hE,div_le_iff₀ (by positivity)]
    have h₅ := (Nat.lt_div_mul_add (a:=expU rb*expU q) (b:=2^64) (by positivity)).le
    have h₆ : ((expU rb*expU q:ℕ):ℝ) ≤ ((expU rb*expU q/2^64:ℕ):ℝ)*((2^64:ℕ):ℝ)+((2^64:ℕ):ℝ) := by
      exact_mod_cast h₅
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    push_cast at h₆ ⊢
    linarith
  set EE := Real.exp (|r| *(4*b))*Real.exp (|d| *(4*b)) with hEE'
  have hEE₀ : 0 ≤ EE := by positivity
  set T := ((|r| *(4*b))^(MS+1)/((MS+1).factorial:ℝ) + (|d| *(4*b))^3/6)*EE with hT
  have hT₀ : 0 ≤ T := by positivity
  have hTT : T*2^56 ≤ ((2*tailN (MS+1) rb E+tailN 3 q E:ℕ):ℝ) := by
    have h₁ := tailN_ok (MS+1) (by positivity : 0 ≤ |r| *(4*b)) hEE₀ hy₁ hEE
    have h₂ := tailN_ok 3 (by positivity : 0 ≤ |d| *(4*b)) hEE₀ hy₂ hEE
    rw [show ((Nat.factorial 3:ℕ):ℝ) = 6 by norm_num [Nat.factorial]] at h₂
    have h₃ : T*2^56 = (|r| *(4*b))^(MS+1)/((MS+1).factorial:ℝ)*EE*2^56 +
        (|d| *(4*b))^3/6*EE*2^56 := by rw [hT]; ring
    have h₄ : (0:ℝ) ≤ (tailN (MS+1) rb E:ℕ) := Nat.cast_nonneg _
    rw [h₃]
    push_cast
    linarith
  have hW₀ : 0 ≤ ∑ k, ω k := sum_nonneg fun k _ => hC.pos k
  have ht₀ : T*(∑ k, ω k)*2^56 ≤ t := up_mul hT₀ hW₀ hTT hC.w0
  have hbb : b*2^56 ≤ C.b := by rw [hb,div_mul_cancel₀ _ hp.ne']
  have ht₁ : T*(∑ k, ω k)*b*2^56 ≤ ((t*C.b/ONE+1:ℕ):ℝ) :=
    up_mul (by positivity) hb₀ ht₀ hbb
  have ht₂ : T*(∑ k, ω k)*b*b*2^56 ≤ (((t*C.b/ONE+1)*C.b/ONE+1:ℕ):ℝ) :=
    up_mul (by positivity) hb₀ ht₁ hbb
  have hμ : μ 0 = ∑ k, ω k := by simp [μ]
  have key := fun s => moment_split ω (fun k => 4*β k) hC.pos hβ r d s (MS+1) taylor_exp
  have hP : ∀ s, ∑ k, ω k * Real.exp ((r+d)*(4*β k)) * (4*β k)^s = 4^s * cellP ω β R s := by
    intro s
    unfold cellP
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hRd,mul_pow]
    ring_nf
  have combine : ∀ s, s ≤ 2 → Mem S M 56 (Z s + d*(Z (s+1) + d/2*Z (s+2)))
      ((S.down 56 (dotP r0 0 ((C.mu.drop s).take (MS+1)))).add
        (S.mul eq ((S.down 56 (dotP r0 0 ((C.mu.drop (s+1)).take (MS+1)))).add
          (half S (S.mul eq (S.down 56 (dotP r0 0 ((C.mu.drop (s+2)).take (MS+1))))))))) := by
    intro s h
    have h₁ := (he.times' hS hs (hZ (s+2) (by omega))).half hS
    have h₂ := (hZ s (by omega)).add (he.times' hS hs ((hZ (s+1) (by omega)).add h₁))
    have h₃ : d*Z (s+2)/2 = d/2*Z (s+2) := by ring
    rwa [h₃] at h₂
  refine ⟨?_,?_,?_⟩
  · refine (combine 0 (by norm_num)).weaken ?_
    have h₁ : |4^0*cellP ω β R 0 - (Z 0 + d*(Z (0+1) + d/2*Z (0+2)))| ≤ ((4*b)^0*μ 0)*T := by
      have h := key 0
      simp only at h
      rw [hP 0] at h
      exact h
    rw [hμ] at h₁
    simp only [pow_zero,one_mul] at h₁
    rw [←sub_mul,abs_mul,abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_right h₁ hp.le).trans ?_
    refine le_trans (le_of_eq ?_) ht₀
    ring
  · have h₀ := ((combine 1 (by norm_num)).quarter hS)
    refine h₀.weaken ?_
    have h₁ : |4^1*cellP ω β R 1 - (Z 1 + d*(Z (1+1) + d/2*Z (1+2)))| ≤ ((4*b)^1*μ 0)*T := by
      have h := key 1
      simp only at h
      rw [hP 1] at h
      exact h
    rw [hμ] at h₁
    have h₂ : cellP ω β R 1 * 2^56 - (Z 1 + d*(Z (1+1) + d/2*Z (1+2)))/4*2^56 =
        (4^1*cellP ω β R 1 - (Z 1 + d*(Z (1+1) + d/2*Z (1+2))))*(2^56/4) := by ring
    rw [h₂,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^56/4)]
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) ht₁
    ring
  · have h₀ := (combine 2 (by norm_num)).scale hS (by have := hS.wide; omega : 4 ≤ S.F.k) 1
    refine h₀.weaken ?_
    have h₁ : |4^2*cellP ω β R 2 - (Z 2 + d*(Z (2+1) + d/2*Z (2+2)))| ≤ ((4*b)^2*μ 0)*T := by
      have h := key 2
      simp only at h
      rw [hP 2] at h
      exact h
    rw [hμ] at h₁
    have h₂ : cellP ω β R 2 * 2^56 - (Z 2 + d*(Z (2+1) + d/2*Z (2+2)))*(((1:ℤ):ℝ)/2^4)*2^56 =
        (4^2*cellP ω β R 2 - (Z 2 + d*(Z (2+1) + d/2*Z (2+2))))*(2^56/16) := by push_cast; ring
    rw [h₂,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^56/16)]
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) ht₂
    ring

end W19
