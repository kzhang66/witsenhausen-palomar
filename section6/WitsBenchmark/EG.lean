/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EF

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
/-! Endpoint matrix, part 16: the far bounds as integers. Nodes are numbered 0..14250, cell centres are nodes. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
def adN (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)
def miN (a b : Nat) : Nat := Nat.sub a (Nat.sub a b)
def mxN (a b : Nat) : Nat := Nat.add a (Nat.sub b a)
theorem miN_eq (a b : ℕ) : miN a b = min a b := by unfold miN; simp only [Nat.sub_eq]; omega
theorem mxN_eq (a b : ℕ) : mxN a b = max a b := by unfold mxN; simp only [Nat.sub_eq,Nat.add_eq]; omega
/-- share of cell c against cell q at distances `x`, `y` (in nodes), unit 2^-100 -/
def eP (mc mq x y : Nat) : Nat :=
  bnd (Nat.pow (Nat.sub (Nat.mul 16 x) 275) 2) fun a => bnd (Nat.pow (Nat.add (Nat.mul 16 y) 275) 2) fun b =>
  Nat.add (Nat.div (Nat.mul (Nat.mul 102 mc) (Nat.pow 2 (Nat.add (Nat.div (Nat.add (Nat.mul 25 (Nat.sub b a)) 138628999) 138629000) 108)))
    (Nat.mul (Nat.mul 100 mq) (Nat.pow 2 (Nat.div (Nat.add (Nat.mul 25 (Nat.sub a b)) 1109020000) 138630000)))) 1
/-- (1+90t)exp(-t^2/2) at t = T/2000, unit 2^-100 -/
def KB (T : Nat) : Nat := Nat.add (Nat.div (Nat.mul (Nat.add 2000 (Nat.mul 90 T)) (Nat.pow 2 108)) (Nat.mul 2000 (Nat.pow 2 (Nat.div (Nat.add (Nat.mul 25 (Nat.mul T T)) 1109020000) 138630000)))) 1
/-- all conditions on the block [α,β], its reference cells q, q' and a far cell c -/
def chkE (α β pc pq pq' mc mq mq' e K : Nat) : Nat :=
  bnd (adN α pc) fun x => bnd (adN β pc) fun x' =>
  Nat.add (Nat.add (Nat.add (Nat.mul (Nat.sub pc α) (Nat.sub β pc)) (Nat.add (Nat.mul (Nat.sub pq α) (Nat.sub β pq)) (Nat.mul (Nat.sub pq' α) (Nat.sub β pq'))))
    (Nat.add (Nat.sub 2275 (Nat.mul 16 x)) (Nat.sub 2275 (Nat.mul 16 x'))))
  (Nat.add (Nat.sub (miN (mxN (eP mc mq x (adN α pq)) (eP mc mq x' (adN β pq))) (mxN (eP mc mq' x (adN α pq')) (eP mc mq' x' (adN β pq')))) e)
    (Nat.sub (KB (Nat.sub (Nat.mul 16 (miN x x')) 275)) K))
noncomputable section
theorem adN_real (a b : ℕ) : ((adN a b:ℕ):ℝ) = |(a:ℝ)-b| := by
  unfold adN; simp only [Nat.add_eq,Nat.sub_eq]
  rcases le_total a b with h|h
  · have : (a:ℝ) ≤ b := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos (by linarith)]; ring
  · have : (b:ℝ) ≤ a := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (by linarith)]
/-- quotient rounded up -/
theorem div_up (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ ((Nat.add (Nat.div a b) 1:ℕ):ℝ) := by
  have := (div_le' a b hb).2
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']; push_cast [Nat.add_eq]; linarith
theorem eP_ok {mc mq x y : ℕ} (hq : 0 < mq) (hx : 275 ≤ 16*x) :
    1.02*(((mc:ℝ)/2^160)/((mq:ℝ)/2^160))*Real.exp (-((((16*(x:ℝ)-275)/2000)^2-((16*(y:ℝ)+275)/2000)^2)/2))*2^100 ≤ eP mc mq x y := by
  unfold eP; simp only [bnd_eq]
  set a := Nat.pow (Nat.sub (Nat.mul 16 x) 275) 2 with ha
  set b := Nat.pow (Nat.add (Nat.mul 16 y) 275) 2 with hb
  have ea : (a:ℝ) = (16*(x:ℝ)-275)^2 := by rw [ha]; simp only [Nat.pow_eq,Nat.mul_eq,Nat.sub_eq]; push_cast [Nat.cast_sub hx]; ring
  have eb : (b:ℝ) = (16*(y:ℝ)+275)^2 := by rw [hb]; simp only [Nat.pow_eq,Nat.mul_eq,Nat.add_eq]; push_cast; ring
  have ez : (((16*(x:ℝ)-275)/2000)^2-((16*(y:ℝ)+275)/2000)^2)/2 = ((a:ℝ)-b)/8000000 := by rw [ea,eb]; ring
  rw [ez]
  set k := Nat.div (Nat.add (Nat.mul 25 (Nat.sub a b)) 1109020000) 138630000 with hk
  set k' := Nat.div (Nat.add (Nat.mul 25 (Nat.sub b a)) 138628999) 138629000 with hk'
  have hk₁ := (div_le' (Nat.add (Nat.mul 25 (Nat.sub a b)) 1109020000) 138630000 (by norm_num)).1
  have hk₂ := (div_le' (Nat.add (Nat.mul 25 (Nat.sub b a)) 138628999) 138629000 (by norm_num)).2
  rw [← hk] at hk₁; rw [← hk'] at hk₂
  push_cast [Nat.add_eq,Nat.mul_eq] at hk₁ hk₂
  have hs : ((Nat.sub a b:ℕ):ℝ)-((Nat.sub b a:ℕ):ℝ) = (a:ℝ)-b := by
    simp only [Nat.sub_eq]
    rcases le_total a b with h|h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h]; push_cast; ring
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h]; push_cast; ring
  have hE : Real.exp (-(((a:ℝ)-b)/8000000)) ≤ 2^k'*(2^8/2^k) := by
    rw [show -(((a:ℝ)-b)/8000000) = ((Nat.sub b a:ℕ):ℝ)/8000000+-(((Nat.sub a b:ℕ):ℝ)/8000000) by rw [← hs]; ring,Real.exp_add]
    refine mul_le_mul (exp_two' ?_) (exp_two ?_) (Real.exp_pos _).le (by positivity)
    · -- the ceiling
      by_cases h0 : Nat.sub b a = 0
      · rw [h0]; push_cast; simp only [zero_div]; positivity
      · have h1 : Nat.mul k' 138629000 ≥ Nat.mul 25 (Nat.sub b a) := by
          have := Nat.div_add_mod (Nat.add (Nat.mul 25 (Nat.sub b a)) 138628999) 138629000
          have hl := Nat.mod_lt (Nat.add (Nat.mul 25 (Nat.sub b a)) 138628999) (show 0 < 138629000 by norm_num)
          rw [show Nat.add (Nat.mul 25 (Nat.sub b a)) 138628999/138629000 = k' from rfl] at this
          simp only [Nat.add_eq,Nat.mul_eq] at this hl ⊢; omega
        have h2 : (25:ℝ)*((Nat.sub b a:ℕ):ℝ) ≤ k'*138629000 := by exact_mod_cast h1
        rw [div_le_iff₀ (by norm_num)]; linarith
    · rw [← sub_le_iff_le_add,le_div_iff₀ (by norm_num)]; linarith
  have hq' : (0:ℝ) < mq := by exact_mod_cast hq
  refine le_trans ?_ (div_up _ _ (Nat.mul_pos (Nat.mul_pos (by norm_num) hq) (Nat.pow_pos (by norm_num))))
  push_cast [Nat.mul_eq,Nat.pow_eq,Nat.add_eq]
  calc _ ≤ 1.02*(((mc:ℝ)/2^160)/((mq:ℝ)/2^160))*(2^k'*(2^8/2^k))*2^100 := by gcongr
    _ = _ := by rw [pow_add]; field_simp; (try ring)
theorem KB_ok (T : ℕ) : (1+90*((T:ℝ)/2000))*gg ((T:ℝ)/2000)*2^100 ≤ KB T := by
  unfold KB
  set k := Nat.div (Nat.add (Nat.mul 25 (Nat.mul T T)) 1109020000) 138630000 with hk
  have hk₁ := (div_le' (Nat.add (Nat.mul 25 (Nat.mul T T)) 1109020000) 138630000 (by norm_num)).1
  rw [← hk] at hk₁
  push_cast [Nat.add_eq,Nat.mul_eq] at hk₁
  have hE : gg ((T:ℝ)/2000) ≤ 2^8/2^k := by
    unfold gg; apply exp_two
    rw [← sub_le_iff_le_add,show ((T:ℝ)/2000)^2/2 = (T:ℝ)*T/8000000 by ring,le_div_iff₀ (by norm_num)]; linarith
  refine le_trans ?_ (div_up _ _ (Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))))
  push_cast [Nat.mul_eq,Nat.pow_eq,Nat.add_eq]
  calc _ ≤ (1+90*((T:ℝ)/2000))*(2^8/2^k)*2^100 := by gcongr
    _ = _ := by field_simp; (try ring)
/-- the position of a node -/
def yN (ν : ℕ) : ℝ := ((ν:ℝ)-7125)/125
theorem yN_dist (ν p : ℕ) : |yN ν-yN p| = |(ν:ℝ)-p|/125 := by
  unfold yN; rw [show ((ν:ℝ)-7125)/125-((p:ℝ)-7125)/125 = ((ν:ℝ)-p)/125 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 125)]
theorem one_side {α β p ν : ℕ} (h : Nat.mul (Nat.sub p α) (Nat.sub β p) = 0) (h₁ : α ≤ ν) (h₂ : ν ≤ β) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |(ν:ℝ)-p| = s*((ν:ℝ)-p) ∧ |(α:ℝ)-p| = s*((α:ℝ)-p) ∧ |(β:ℝ)-p| = s*((β:ℝ)-p) := by
  rcases Nat.mul_eq_zero.mp h with h|h
  · have h : p ≤ α := Nat.sub_eq_zero_iff_le.mp h
    refine ⟨1,Or.inl rfl,?_,?_,?_⟩ <;> rw [one_mul] <;> apply abs_of_nonneg <;> rw [sub_nonneg] <;> exact_mod_cast (by omega)
  · have h : β ≤ p := Nat.sub_eq_zero_iff_le.mp h
    refine ⟨-1,Or.inr rfl,?_,?_,?_⟩ <;> rw [neg_one_mul] <;> apply abs_of_nonpos <;> rw [sub_nonpos] <;> exact_mod_cast (by omega)
/-- the exponent is affine on a block -/
theorem affine_max {α β pc pq ν : ℕ} (hc : Nat.mul (Nat.sub pc α) (Nat.sub β pc) = 0) (hq : Nat.mul (Nat.sub pq α) (Nat.sub β pq) = 0) (h₁ : α ≤ ν) (h₂ : ν ≤ β) :
    let g : ℕ → ℝ := fun ν => (((16*|(ν:ℝ)-pc|-275)/2000)^2-((16*|(ν:ℝ)-pq|+275)/2000)^2)/2
    Real.exp (-g ν) ≤ max (Real.exp (-g α)) (Real.exp (-g β)) := by
  intro g
  obtain ⟨s,hs,e₁,e₂,e₃⟩ := one_side hc h₁ h₂
  obtain ⟨t,ht,f₁,f₂,f₃⟩ := one_side hq h₁ h₂
  have hs2 : s^2 = 1 := by rcases hs with h|h <;> rw [h] <;> norm_num
  have ht2 : t^2 = 1 := by rcases ht with h|h <;> rw [h] <;> norm_num
  have form (x : ℕ) (hx : |(x:ℝ)-pc| = s*((x:ℝ)-pc)) (hx' : |(x:ℝ)-pq| = t*((x:ℝ)-pq)) :
      g x = (256*((pc:ℝ)^2-(pq:ℝ)^2+2*x*(pq-pc))-2*16*275*(s*(x-pc)+t*(x-pq)))/8000000 := by
    change (((16*|(x:ℝ)-pc|-275)/2000)^2-((16*|(x:ℝ)-pq|+275)/2000)^2)/2 = _
    rw [hx,hx']
    have : ((16*(s*((x:ℝ)-pc))-275)/2000)^2-((16*(t*((x:ℝ)-pq))+275)/2000)^2 =
      (256*(s^2*((x:ℝ)-pc)^2-t^2*((x:ℝ)-pq)^2)-2*16*275*(s*(x-pc)+t*(x-pq)))/4000000 := by ring
    rw [this,hs2,ht2]; ring
  have g₁ := form ν e₁ f₁
  have g₂ := form α e₂ f₂
  have g₃ := form β e₃ f₃
  have a₁ : (α:ℝ) ≤ ν := by exact_mod_cast h₁
  have a₂ : (ν:ℝ) ≤ β := by exact_mod_cast h₂
  rcases le_total 0 (256*2*((pq:ℝ)-pc)-2*16*275*(s+t)) with h|h
  · refine le_max_of_le_left (Real.exp_le_exp.mpr (neg_le_neg ?_))
    rw [g₁,g₂]; nlinarith [mul_le_mul_of_nonneg_left a₁ h]
  · refine le_max_of_le_right (Real.exp_le_exp.mpr (neg_le_neg ?_))
    rw [g₁,g₃]; nlinarith [mul_le_mul_of_nonpos_left a₂ h]
variable {m u μ d : Fin 13 → Fin 48 → ℝ} {C M σ UL UR : Fin 13 → ℝ}
/-- everything about a far cell at a node of a block -/
theorem chkE_ok (h : Src m u μ d C M σ) (hμ : ∀ c, |∑ j, μ c j-1| ≤ 1/10^6) {c q q' : Fin 13} {α β pc pq pq' mc mq mq' e K ν : ℕ}
    (hc : C c = yN pc) (hq : C q = yN pq) (hq' : C q' = yN pq') (hmc : M c = (mc:ℝ)/2^160) (hmq : M q = (mq:ℝ)/2^160) (hmq' : M q' = (mq':ℝ)/2^160)
    (hk : chkE α β pc pq pq' mc mq mq' e K = 0) (h₁ : α ≤ ν) (h₂ : ν ≤ β) :
    (Sh m u (yN ν) c ≤ (e:ℝ)/2^100 ∧ ∀ x, |x-C c| ≤ 0.1375 → M c*gg (yN ν-x)/Dt m u (yN ν) ≤ (e:ℝ)/2^100) ∧
    (∀ t, |t-C c| ≤ 0.1375 → |ker (yN ν) (Mu m u (yN ν)) t| ≤ (K:ℝ)/2^100 ∧ |edg (yN ν) (Mu m u (yN ν)) t| ≤ (K:ℝ)/2^100 ∧
      |slo (yN ν) (Mu m u (yN ν)) t| ≤ 90*((K:ℝ)/2^100)) ∧ 2.275 ≤ 2*|yN ν-C c| := by
  unfold chkE at hk; simp only [bnd_eq] at hk
  simp only [Nat.add_eq,Nat.add_eq_zero,Nat.sub_eq] at hk
  obtain ⟨⟨⟨k₁,k₂,k₃⟩,k₄,k₅⟩,k₆,k₇⟩ := hk
  simp only [Nat.mul_eq] at k₄ k₅
  have hx := adN_real α pc
  have hx' := adN_real β pc
  obtain ⟨s,hs,e₁,e₂,e₃⟩ := one_side k₁ h₁ h₂
  have a₁ : (α:ℝ) ≤ ν := by exact_mod_cast h₁
  have a₂ : (ν:ℝ) ≤ β := by exact_mod_cast h₂
  have hmin : ((miN (adN α pc) (adN β pc):ℕ):ℝ) ≤ |(ν:ℝ)-pc| := by
    rw [miN_eq]; push_cast; rw [hx,hx',e₁,e₂,e₃]
    rcases hs with h|h <;> rw [h]
    · exact min_le_of_left_le (by linarith)
    · exact min_le_of_right_le (by linarith)
  have hm2 : 2275 ≤ 16*miN (adN α pc) (adN β pc) := by rw [miN_eq]; omega
  set T := Nat.sub (Nat.mul 16 (miN (adN α pc) (adN β pc))) 275 with hT
  have eT : (T:ℝ) = 16*((miN (adN α pc) (adN β pc):ℕ):ℝ)-275 := by
    rw [hT]; simp only [Nat.sub_eq,Nat.mul_eq]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hT2 : (2000:ℝ) ≤ T := by
    have : (2275:ℝ) ≤ 16*((miN (adN α pc) (adN β pc):ℕ):ℝ) := by exact_mod_cast hm2
    linarith
  have hd : |yN ν-C c| = |(ν:ℝ)-pc|/125 := by rw [hc,yN_dist]
  refine ⟨?_,?_,by rw [hd]; linarith⟩
  · -- shares
    have key (q : Fin 13) (pq mq : ℕ) (hq : C q = yN pq) (hmq : M q = (mq:ℝ)/2^160) (kq : Nat.mul (Nat.sub pq α) (Nat.sub β pq) = 0) :
        Sh m u (yN ν) c ≤ ((mxN (eP mc mq (adN α pc) (adN α pq)) (eP mc mq (adN β pc) (adN β pq)):ℕ):ℝ)/2^100 ∧
        ∀ x, |x-C c| ≤ 0.1375 → M c*gg (yN ν-x)/Dt m u (yN ν) ≤ ((mxN (eP mc mq (adN α pc) (adN α pq)) (eP mc mq (adN β pc) (adN β pq)):ℕ):ℝ)/2^100 := by
      have hmq0 : 0 < mq := by
        have := h.M0 q; rw [hmq] at this
        have : (0:ℝ) < mq := by by_contra hc; rw [not_lt] at hc; exact absurd this (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hc (by positivity)))
        exact_mod_cast this
      have f₁ := eP_ok (mc:=mc) (mq:=mq) (x:=adN α pc) (y:=adN α pq) hmq0 (by omega)
      have f₂ := eP_ok (mc:=mc) (mq:=mq) (x:=adN β pc) (y:=adN β pq) hmq0 (by omega)
      have hs := share_far (y:=yN ν) (c:=c) (q:=q) (a:=(16*|(ν:ℝ)-pc|-275)/2000) (b:=(16*|(ν:ℝ)-pq|+275)/2000) h hμ (by linarith)
        (by rw [hd]; linarith) (by rw [hq,yN_dist]; linarith) (affine_max k₁ kq h₁ h₂)
      have hle : 1.02*(M c/M q)*max (Real.exp (-((((16*|(α:ℝ)-pc|-275)/2000)^2-((16*|(α:ℝ)-pq|+275)/2000)^2)/2)))
          (Real.exp (-((((16*|(β:ℝ)-pc|-275)/2000)^2-((16*|(β:ℝ)-pq|+275)/2000)^2)/2))) ≤
          ((mxN (eP mc mq (adN α pc) (adN α pq)) (eP mc mq (adN β pc) (adN β pq)):ℕ):ℝ)/2^100 := by
        rw [le_div_iff₀ (by positivity),mxN_eq,hmc,hmq]
        rw [adN_real,adN_real] at f₁ f₂
        have : (0:ℝ) ≤ 1.02*(((mc:ℝ)/2^160)/((mq:ℝ)/2^160)) := by positivity
        rcases le_total (Real.exp (-((((16*|(α:ℝ)-pc|-275)/2000)^2-((16*|(α:ℝ)-pq|+275)/2000)^2)/2)))
          (Real.exp (-((((16*|(β:ℝ)-pc|-275)/2000)^2-((16*|(β:ℝ)-pq|+275)/2000)^2)/2))) with h|h
        · rw [max_eq_right h]; refine f₂.trans ?_; exact_mod_cast le_max_right _ _
        · rw [max_eq_left h]; refine f₁.trans ?_; exact_mod_cast le_max_left _ _
      exact ⟨hs.1.trans hle,fun x hx => (hs.2 x hx).trans hle⟩
    have g₁ := key q pq mq hq hmq k₂
    have g₂ := key q' pq' mq' hq' hmq' k₃
    have hmm : miN (mxN (eP mc mq (adN α pc) (adN α pq)) (eP mc mq (adN β pc) (adN β pq))) (mxN (eP mc mq' (adN α pc) (adN α pq')) (eP mc mq' (adN β pc) (adN β pq'))) ≤ e := by omega
    rw [miN_eq] at hmm
    rcases min_le_iff.mp hmm with hh|hh
    · have : ((mxN (eP mc mq (adN α pc) (adN α pq)) (eP mc mq (adN β pc) (adN β pq)):ℕ):ℝ)/2^100 ≤ (e:ℝ)/2^100 := by gcongr
      exact ⟨g₁.1.trans this,fun x hx => (g₁.2 x hx).trans this⟩
    · have : ((mxN (eP mc mq' (adN α pc) (adN α pq')) (eP mc mq' (adN β pc) (adN β pq')):ℕ):ℝ)/2^100 ≤ (e:ℝ)/2^100 := by gcongr
      exact ⟨g₂.1.trans this,fun x hx => (g₂.2 x hx).trans this⟩
  · intro t ht
    have hK : KB T ≤ K := Nat.sub_eq_zero_iff_le.mp k₇
    have h₃ := KB_ok T
    have h₄ : (1+90*((T:ℝ)/2000))*gg ((T:ℝ)/2000) ≤ (K:ℝ)/2^100 := by
      rw [le_div_iff₀ (by positivity)]; exact h₃.trans (by exact_mod_cast hK)
    have hr : (T:ℝ)/2000 ≤ |yN ν-t| := by
      have := abs_sub_abs_le_abs_sub (yN ν-C c) (t-C c)
      rw [show yN ν-C c-(t-C c) = yN ν-t by ring] at this
      rw [hd] at this; linarith
    have := ker_far (y:=yN ν) (to_mu (y:=yN ν) h ht) (by linarith : 1 ≤ (T:ℝ)/2000) hr
    exact ⟨this.1.trans h₄,this.2.1.trans h₄,this.2.2.trans (by linarith)⟩
end
end Wits.Gaussian.V14.Red.EP
