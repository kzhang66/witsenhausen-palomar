/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.LEWTest

@[expose] public section

/-! Lane E, layer 7 (`WeightLayer`), part 2: soundness of the test of LEWTest and the layer itself. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan.Weight
open Real Finset
open Wits.Gaussian.V14 Wits.Gaussian.V14.Interpolation
open Wits.Gaussian.V14.Interpolation.Bernstein.Recurrence (tangent cheb_step tangent_step unit_tangent)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables
open Wits.Gaussian.V14.Interpolation.Bernstein (Arithmetic.unit Arithmetic.normal Arithmetic.normal_pos Arithmetic.normal_cap)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff nodes_checked rootW weightW meshScale)

def ev : List ℤ → ℝ → ℝ
  | [],_ => 0
  | a::l,t => a+t*ev l t
theorem ev_add (a b : List ℤ) (t : ℝ) : ev (addL a b) t = ev a t+ev b t := by
  induction a generalizing b with
  | nil => simp [addL,ev]
  | cons a l ih =>
    cases b with
    | nil => simp [addL,ev]
    | cons b m => simp only [addL,ev,ih]; push_cast; ring
theorem ev_smul (c : ℤ) (l : List ℤ) (t : ℝ) : ev (smul c l) t = c*ev l t := by
  induction l with
  | nil => simp [smul,ev]
  | cons a l ih =>
    have : ev (smul c (a::l)) t = (c*a:ℤ)+t*ev (smul c l) t := rfl
    rw [this,ih,ev]; push_cast; ring
theorem ev_step (p q : ℤ) (u v : List ℤ) (t : ℝ) : ev (step p q u v) t = 2*(p+t)*ev u t-q^2*ev v t := by
  rw [step,ev_add,ev_add,ev_smul,ev_smul,ev,ev_smul]; push_cast; ring

/-- the entries of the list are the Chebyshev polynomials from index `k` on -/
def Tab (Q x t : ℝ) : ℕ → List (List ℤ × List ℤ) → Prop
  | _,[] => True
  | k,a::l => ev a.1 t = Q*cheb k x ∧ ev a.2 t = Q*tangent x 1 k ∧ Tab Q x t (k+1) l
theorem tabs_ok {p q : ℤ} {x t : ℝ} (hq : (q:ℝ) ≠ 0) (hx : x = (p+t)/q) (n k : ℕ) (hn : n+k = 21) (u u' w w' : List ℤ)
    (h₁ : ev u t = q^k*cheb k x) (h₂ : ev u' t = q^(k+1)*cheb (k+1) x) (h₃ : ev w t = q^k*tangent x 1 k) (h₄ : ev w' t = q^(k+1)*tangent x 1 (k+1)) :
    Tab ((q:ℝ)^20) x t k (tabs p q n u u' w w') := by
  have hp : (p:ℝ)+t = q*x := by rw [hx]; field_simp
  induction n generalizing k u u' w w' with
  | zero => trivial
  | succ n ih =>
    have e : (q:ℝ)^20 = q^n*q^k := by rw [←pow_add]; congr 1; omega
    refine ⟨?_,?_,ih (k+1) (by omega) _ _ _ _ h₂ ?_ h₄ ?_⟩
    · show ev (smul (q^n) u) t = _
      rw [ev_smul,h₁,e]; push_cast; ring
    · show ev (smul (q^n) w) t = _
      rw [ev_smul,h₃,e]; push_cast; ring
    · rw [ev_step,h₁,h₂,hp,cheb_step]; ring
    · rw [ev_add,ev_step,ev_smul,h₂,h₃,h₄,hp,tangent_step]; push_cast; ring
theorem tabs_length (p q : ℤ) (n : ℕ) (u u' w w' : List ℤ) : (tabs p q n u u' w w').length = n := by
  induction n generalizing u u' w w' with
  | zero => rfl
  | succ n ih => rw [tabs,List.length_cons,ih]
theorem table_ok {p q : ℤ} {x t : ℝ} (hq : (q:ℝ) ≠ 0) (hx : x = (p+t)/q) : Tab ((q:ℝ)^20) x t 0 (table p q) := by
  have hp : (p:ℝ)+t = q*x := by rw [hx]; field_simp
  refine tabs_ok hq hx 21 0 rfl _ _ _ _ ?_ ?_ ?_ ?_
  · simp [ev,cheb]
  · simp [ev,cheb]; linarith
  · simp [ev,tangent]
  · simp [ev,tangent]

theorem comb_ok {Q x t : ℝ} (l : List ℤ) (T : List (List ℤ × List ℤ)) (k : ℕ) (hT : Tab Q x t k T) (hl : l.length ≤ T.length) :
    ev (comb l (T.map Prod.fst)) t = 800000000000000000000*Q*exactDot (valuesAt x) k l ∧
      ev (comb l (T.map Prod.snd)) t = 800000000000000000000*Q*exactDot (tangent x 1) k l := by
  induction l generalizing T k with
  | nil => simp [comb,ev,exactDot]
  | cons a l ih =>
    cases T with
    | nil => simp at hl
    | cons b T =>
      obtain ⟨h₁,h₂,h₃⟩ := hT
      obtain ⟨i₁,i₂⟩ := ih T (k+1) h₃ (by simpa using hl)
      have e : (a:ℝ) = 800000000000000000000*Outer.ordinate a := by
        rw [Outer.ordinate,show ((Outer.scale:ℕ):ℝ) = 800000000000000000000 by norm_num [Outer.scale]]; field_simp
      constructor
      · rw [List.map_cons,comb,ev_add,ev_smul,i₁,h₁,exactDot,e,valuesAt]; ring
      · rw [List.map_cons,comb,ev_add,ev_smul,i₂,h₂,exactDot,e]; ring

theorem dot_linear (x d : ℝ) (k : ℕ) (l : List ℤ) : exactDot (tangent x d) k l = d*exactDot (tangent x 1) k l := by
  induction l generalizing k with
  | nil => simp [exactDot]
  | cons a l ih => rw [exactDot,exactDot,ih,tangent_linear]; ring

/-! ### Integers with a radius -/
def App (X : ℝ) (a : ℤ × ℤ) : Prop := |X*S-a.1| ≤ a.2
theorem App.lo {X : ℝ} {a : ℤ × ℤ} (h : App X a) : (Weight.lo a:ℝ) ≤ X*S := by
  have := (abs_le.mp h).1; rw [Weight.lo,Int.cast_sub]; linarith
theorem App.hi {X : ℝ} {a : ℤ × ℤ} (h : App X a) : X*S ≤ (Weight.hi a:ℝ) := by
  have := (abs_le.mp h).2; rw [Weight.hi,Int.cast_add]; linarith
theorem App.mag {X : ℝ} {a : ℤ × ℤ} (h : App X a) : |X| *S ≤ (Weight.mag a:ℝ) := by
  have h₁ := abs_add_le (X*S-a.1) a.1
  rw [sub_add_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < (S:ℤ))] at h₁
  rw [Weight.mag,Int.cast_add,Int.cast_abs]
  unfold App at h
  linarith

theorem rad_ok {R : ℤ} {t : ℝ} (hR : 0 ≤ R) (ht : |t| ≤ R) (l : List ℤ) : |ev l t| ≤ rad R l ∧ (0:ℝ) ≤ rad R l := by
  have hR' : (0:ℝ) ≤ R := by exact_mod_cast hR
  induction l with
  | nil => simp [ev,rad]
  | cons a l ih =>
    rw [ev,rad]; push_cast
    refine ⟨(abs_add_le _ _).trans (add_le_add le_rfl ?_),add_nonneg (abs_nonneg _) (mul_nonneg hR' ih.2)⟩
    rw [abs_mul]; exact mul_le_mul ht ih.1 (abs_nonneg _) hR'
theorem floor_lt (a : ℤ) {b : ℤ} (hb : 0 < b) : (a:ℝ)/b < (a/b:ℤ)+1 := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [div_lt_iff₀ hb']
  exact_mod_cast Int.lt_ediv_add_one_mul_self a hb
theorem floor_le (a : ℤ) {b : ℤ} (hb : 0 < b) : ((a/b:ℤ):ℝ) ≤ (a:ℝ)/b := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hb']
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem app_ok {R N M : ℤ} {t : ℝ} (hR : 0 ≤ R) (ht : |t| ≤ R) (hN : 0 ≤ N) (hM : 0 < M) (l : List ℤ) : App (ev l t*N/M) (app R N M l) := by
  cases l with
  | nil => simp [App,ev,app]
  | cons a l =>
    have hR' : (0:ℝ) ≤ R := by exact_mod_cast hR
    have hN' : (0:ℝ) ≤ N := by exact_mod_cast hN
    have hM' : (0:ℝ) < M := by exact_mod_cast hM
    obtain ⟨h₁,h₂⟩ := rad_ok hR ht l
    have h₃ : |t*ev l t| ≤ R*rad R l := by rw [abs_mul]; exact mul_le_mul ht h₁ (abs_nonneg _) hR'
    have a₁ := floor_lt (a*N*S) hM
    have a₂ := floor_le (a*N*S) hM
    have b₁ := floor_lt (R*rad R l*N*S) hM
    have e : ev (a::l) t*N/M*S = ((a*N*S:ℤ):ℝ)/M+t*ev l t*(N*S/M) := by rw [ev]; push_cast; ring
    have h₄ : |t*ev l t*(N*S/M)| ≤ ((R*rad R l*N*S:ℤ):ℝ)/M := by
      have hp : (0:ℝ) ≤ N*(S:ℤ)/M := by positivity
      rw [abs_mul,abs_of_nonneg hp]
      refine (mul_le_mul_of_nonneg_right h₃ hp).trans_eq ?_
      push_cast; ring
    unfold App
    show |_-((a*N*S/M:ℤ):ℝ)| ≤ ((R*rad R l*N*S/M+2:ℤ):ℝ)
    rw [e]
    have h₅ := abs_le.mp h₄
    push_cast at *
    rw [abs_le]
    constructor <;> linarith [h₅.1,h₅.2]

/-! ### The velocity in a cell -/
theorem cheb_unit {z : ℝ} (hz : |z| ≤ 1) (k : ℕ) : |cheb k z| ≤ 1 := by
  have h := abs_le.mp hz
  rw [←cos_arccos h.1 h.2,cheb_at]
  exact abs_cos_le_one _
theorem rest_ok {x z d a : ℝ} (hz : |z| ≤ 1) (ha : 0 ≤ a) {f g : List ℤ → ℤ × ℤ} (P : List (List ℤ)) (k : ℕ)
    (h : ∀ l ∈ P, App (exactDot (tangent x d) 0 l) (f l) ∧ App (exactDot (valuesAt x) 0 l) (g l)) :
    |total (velocityValue x z d a) k P| *S ≤ sumD (P.map f)+a*sumE k (P.map g) := by
  induction P generalizing k with
  | nil => simp [total,sumD,sumE]
  | cons l P ih =>
    have h₁ := ih (k+1) fun l hl => h l (List.mem_cons_of_mem _ hl)
    obtain ⟨h₂,h₃⟩ := h l List.mem_cons_self
    have h₂ := h₂.mag
    have h₃ := h₃.mag
    have hS : (0:ℝ) < (S:ℤ) := by norm_num
    have h₄ : |velocityValue x z d a k l| *S ≤ mag (f l)+a*(k*k*mag (g l)) := by
      have h₅ : |velocityValue x z d a k l| ≤ |exactDot (tangent x d) 0 l|+a*(k*k*|exactDot (valuesAt x) 0 l|) := by
        unfold velocityValue
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (cheb_unit hz k)
        · have := unit_tangent hz 1 k
          rw [abs_one,mul_one] at this
          rw [abs_mul,abs_mul,abs_of_nonneg ha]
          have h₆ := mul_le_mul_of_nonneg_right this (mul_nonneg ha (abs_nonneg (exactDot (valuesAt x) 0 l)))
          linarith
      have h₇ := mul_le_mul_of_nonneg_right h₅ hS.le
      have h₈ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg ha (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg k : (0:ℝ) ≤ k)))
      linarith
    rw [total,List.map_cons,List.map_cons,sumD,sumE]
    push_cast at h₁ ⊢
    have h₉ := mul_le_mul_of_nonneg_right (abs_add_le (velocityValue x z d a k l) (total (velocityValue x z d a) (k+1) P)) hS.le
    push_cast at h₄ h₉
    linarith

theorem blend_between {a b z : ℝ} (hz : |z| ≤ 1) : min a b ≤ blend a b z ∧ blend a b z ≤ max a b := by
  have h := abs_le.mp hz
  have h₁ := min_le_left a b
  have h₂ := min_le_right a b
  have h₃ := le_max_left a b
  have h₄ := le_max_right a b
  unfold blend
  constructor <;> nlinarith [h.1,h.2]

theorem sumE_nonneg {k : ℤ} {f : List ℤ → ℤ × ℤ} {V : List ℤ → ℝ} (P : List (List ℤ)) (h : ∀ l ∈ P, App (V l) (f l)) : (0:ℝ) ≤ sumE k (P.map f) := by
  induction P generalizing k with
  | nil => simp [sumE]
  | cons l P ih =>
    have h₁ := (h l List.mem_cons_self).mag
    have h₂ := ih (k := k+1) fun l hl => h l (List.mem_cons_of_mem _ hl)
    have h₃ : (0:ℝ) ≤ mag (f l) := le_trans (by positivity) h₁
    rw [List.map_cons,sumE]; push_cast
    exact add_nonneg (mul_nonneg (mul_self_nonneg _) h₃) h₂

theorem ellB_ok {x d z x₀ x₁ d₀ d₁ : ℝ} {w v₀ v₁ : ℤ × ℤ} {f g : List ℤ → ℤ × ℤ} {P : List (List ℤ)} (hz : |z| ≤ 1) (hw : App (x₁-x₀) w)
    (hw₀ : 0 < lo w) (h₀ : App d₀ v₀) (h₁ : App d₁ v₁)
    (h : ∀ l ∈ P, App (exactDot (tangent x d) 0 l) (f l) ∧ App (exactDot (valuesAt x) 0 l) (g l)) (hc : |ell x d z x₀ x₁ d₀ d₁ P| ≤ 1.65) :
    |ell x d z x₀ x₁ d₀ d₁ P| *S ≤ ellB w v₀ v₁ (P.map f) (P.map g) := by
  have hS : (0:ℝ) < (S:ℤ) := by norm_num
  have crude : |ell x d z x₀ x₁ d₀ d₁ P| *S ≤ ((1650000000000000:ℤ):ℝ) := by
    refine (mul_le_mul_of_nonneg_right hc hS.le).trans ?_; norm_num
  match P with
  | [] => exact crude
  | [_] => exact crude
  | l₀::l₁::P =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.map_cons,ellB]
    split_ifs with hh
    swap; · exact crude
    obtain ⟨c₁,c₂,c₃,c₄⟩ := hh
    set A := 2*max (hi v₀) (hi v₁)*S/lo w+1 with hA
    set B := 2*min (lo v₀) (lo v₁)*S/hi w with hB
    let a := 2*blend d₀ d₁ z/(x₁-x₀)
    have w₁ := hw.lo
    have w₂ := hw.hi
    have hw₀' : (0:ℝ) < lo w := by exact_mod_cast hw₀
    have hx : 0 < x₁-x₀ := by
      by_contra hn
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) hS.le
      linarith
    have hhi : (0:ℝ) < hi w := by linarith
    have hhi' : 0 < hi w := by exact_mod_cast hhi
    obtain ⟨b₁,b₂⟩ := blend_between (a := d₀) (b := d₁) hz
    have m₁ : ((min (lo v₀) (lo v₁):ℤ):ℝ) ≤ blend d₀ d₁ z*S := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right b₁ hS.le)
      rw [min_mul_of_nonneg _ _ hS.le,Int.cast_min]
      exact min_le_min h₀.lo h₁.lo
    have m₂ : blend d₀ d₁ z*S ≤ ((max (hi v₀) (hi v₁):ℤ):ℝ) := by
      refine (mul_le_mul_of_nonneg_right b₂ hS.le).trans ?_
      rw [max_mul_of_nonneg _ _ hS.le,Int.cast_max]
      exact max_le_max h₀.hi h₁.hi
    have hm : 0 ≤ min (lo v₀) (lo v₁) := by
      by_contra hn
      have : B < 0 := Int.ediv_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [not_le.mp hn]) (by norm_num)) hhi'
      omega
    have hm' : (0:ℝ) ≤ ((min (lo v₀) (lo v₁):ℤ):ℝ) := by exact_mod_cast hm
    have hbl : 0 ≤ blend d₀ d₁ z*S := hm'.trans m₁
    have hbl' : 0 ≤ blend d₀ d₁ z := nonneg_of_mul_nonneg_left hbl hS
    have ha : 0 ≤ a := div_nonneg (by linarith) hx.le
    have e : a*S = 2*(blend d₀ d₁ z*S)*S/((x₁-x₀)*S) := by
      show 2*blend d₀ d₁ z/(x₁-x₀)*S = _
      rw [div_mul_eq_mul_div,div_eq_div_iff hx.ne' (mul_pos hx hS).ne']; ring
    have a₁ : a*S ≤ A := by
      have := floor_lt (2*max (hi v₀) (hi v₁)*S) hw₀
      rw [hA,Int.cast_add,Int.cast_one,e]
      refine le_trans ?_ this.le
      refine div_le_div₀ ?_ ?_ hw₀' w₁
      · exact_mod_cast mul_nonneg (mul_nonneg (by norm_num) c₃) (by norm_num)
      rw [Int.cast_mul,Int.cast_mul,Int.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m₂ (by norm_num)) hS.le
    have a₂ : (B:ℝ) ≤ a*S := by
      refine (floor_le (2*min (lo v₀) (lo v₁)*S) hhi').trans ?_
      rw [e]
      refine div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) hbl) hS.le) ?_ (mul_pos hx hS) w₂
      rw [Int.cast_mul,Int.cast_mul,Int.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m₁ (by norm_num)) hS.le
    obtain ⟨p₀,-⟩ := h l₀ List.mem_cons_self
    obtain ⟨p₁,q₁⟩ := h l₁ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hr := rest_ok (x := x) (d := d) hz ha P 2 fun l hl => h l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))
    have hE : (0:ℝ) ≤ sumE 2 (P.map g) := sumE_nonneg P fun l hl => (h l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))).2
    set r := total (velocityValue x z d a) 2 P with hrr
    set D₀ := exactDot (tangent x d) 0 l₀
    set D₁ := exactDot (tangent x d) 0 l₁
    set V₁ := exactDot (valuesAt x) 0 l₁
    have he : ell x d z x₀ x₁ d₀ d₁ (l₀::l₁::P) = D₀-a*V₁+z*D₁+r := by
      show velocityValue x z d a 0 l₀+(velocityValue x z d a 1 l₁+r) = _
      simp only [velocityValue,cheb,tangent]
      ring
    have hV : 0 ≤ V₁*S := le_trans (by exact_mod_cast c₁) q₁.lo
    have hB₀ : (0:ℝ) ≤ B := by exact_mod_cast c₂
    -- the product with the first coefficient
    have s₁ : a*V₁*S ≤ lo (f l₀) := by
      have : ((A*hi (g l₁):ℤ):ℝ) ≤ ((lo (f l₀)*S:ℤ):ℝ) := by exact_mod_cast c₄
      have t₁ : a*S*(V₁*S) ≤ A*hi (g l₁) := mul_le_mul a₁ q₁.hi hV (le_trans (by positivity) a₁)
      push_cast at this t₁ ⊢
      nlinarith
    have s₂ : ((B*lo (g l₁)/S:ℤ):ℝ) ≤ a*V₁*S := by
      refine (floor_le _ (by norm_num)).trans ?_
      rw [div_le_iff₀ hS]
      have t₁ : (B:ℝ)*lo (g l₁) ≤ a*S*(V₁*S) := mul_le_mul a₂ q₁.lo (by exact_mod_cast c₁) (by positivity)
      push_cast at t₁ ⊢
      linarith
    have s₃ : a*sumE 2 (P.map g) ≤ ((A*sumE 2 (P.map g)/S:ℤ):ℝ)+1 := by
      refine le_trans ?_ (floor_lt _ (by norm_num)).le
      rw [le_div_iff₀ hS]
      have := mul_le_mul_of_nonneg_right a₁ hE
      push_cast at this ⊢
      linarith
    have s₄ : |z*D₁| *S ≤ mag (f l₁) := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hS.le) p₁.mag
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hz
    have s₅ := p₀.lo
    have s₆ := p₀.hi
    have s₇ : |D₀-a*V₁| *S ≤ hi (f l₀)-((B*lo (g l₁)/S:ℤ):ℝ) := by
      have : 0 ≤ (D₀-a*V₁)*S := by rw [sub_mul]; linarith
      rw [abs_of_nonneg (nonneg_of_mul_nonneg_left this hS),sub_mul]
      exact sub_le_sub s₆ s₂
    have s₈ := mul_le_mul_of_nonneg_right ((abs_add_le (D₀-a*V₁+z*D₁) r).trans (add_le_add (abs_add_le (D₀-a*V₁) (z*D₁)) le_rfl)) hS.le
    rw [he]
    push_cast at *
    linarith

/-! ### The exponential -/
theorem series_ok {u : ℤ} {v : ℝ} (hu : 0 ≤ u) (hv : (u:ℝ)/S = v) (n k : ℕ) (t a : ℤ) (ht : 0 ≤ t) (h₁ : (t:ℝ) ≤ S*(v^k/k.factorial))
    (h₂ : (a:ℝ) ≤ S*∑ i ∈ range (k+1), v^i/i.factorial) :
    ((series u n (k+1:ℕ) t a:ℤ):ℝ) ≤ S*exp v ∧ a ≤ series u n (k+1:ℕ) t a := by
  have hS : (0:ℝ) < (S:ℤ) := by norm_num
  have hv₀ : 0 ≤ v := by rw [←hv]; exact div_nonneg (by exact_mod_cast hu) hS.le
  induction n generalizing k t a with
  | zero => exact ⟨h₂.trans (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hv₀ _) hS.le),le_rfl⟩
  | succ n ih =>
    have hk : (0:ℤ) < (k+1:ℕ)*S := by positivity
    have hs : 0 ≤ t*u/((k+1:ℕ)*S) := Int.ediv_nonneg (mul_nonneg ht hu) hk.le
    have h₃ : ((t*u/((k+1:ℕ)*S):ℤ):ℝ) ≤ S*(v^(k+1)/(k+1).factorial) := by
      refine (floor_le _ hk).trans ?_
      rw [Nat.factorial_succ,pow_succ,←hv]
      have hu' : (0:ℝ) ≤ u := by exact_mod_cast hu
      have := mul_le_mul_of_nonneg_right h₁ hu'
      rw [div_le_iff₀ (by exact_mod_cast hk)]
      rw [←hv] at this
      push_cast at this ⊢
      refine this.trans_eq ?_
      field_simp
      (try ring)
    have := ih (k+1) _ (a+t*u/((k+1:ℕ)*S)) hs h₃ (by rw [sum_range_succ,mul_add]; push_cast at h₂ h₃ ⊢; linarith)
    rw [series]
    have e : ((k+1:ℕ):ℤ)+1 = ((k+1+1:ℕ):ℤ) := by push_cast; ring
    rw [e]
    exact ⟨this.1,by linarith [this.2]⟩
theorem square_ok {a : ℤ} {v : ℝ} (ha : S ≤ a) (h : (a:ℝ) ≤ S*exp v) : S ≤ a*a/S ∧ ((a*a/S:ℤ):ℝ) ≤ S*exp (2*v) := by
  have hS : (0:ℝ) < (S:ℤ) := by norm_num
  refine ⟨(Int.le_ediv_iff_mul_le (by norm_num)).mpr (mul_le_mul ha ha (by norm_num) (le_trans (by norm_num) ha)),(floor_le _ (by norm_num)).trans ?_⟩
  have ha' : (0:ℝ) ≤ a := by exact_mod_cast le_trans (by norm_num) ha
  rw [div_le_iff₀ hS,two_mul,exp_add]
  have := mul_le_mul h h ha' (by positivity)
  push_cast at this ⊢
  linarith
theorem expl_ok {u : ℤ} (hu : 0 ≤ u) : S ≤ expl u ∧ (expl u:ℝ) ≤ S*exp (u/S) := by
  have h₀ : 0 ≤ u/16 := Int.ediv_nonneg hu (by norm_num)
  obtain ⟨h₁,h₂⟩ := series_ok h₀ rfl 12 0 S S (by norm_num) (by simp) (by simp)
  obtain ⟨a₁,b₁⟩ := square_ok h₂ h₁
  obtain ⟨a₂,b₂⟩ := square_ok a₁ b₁
  obtain ⟨a₃,b₃⟩ := square_ok a₂ b₂
  obtain ⟨a₄,b₄⟩ := square_ok a₃ b₃
  refine ⟨a₄,b₄.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))⟩
  have := floor_le u (show (0:ℤ) < 16 by norm_num)
  push_cast at this ⊢
  have h : ((u/16:ℤ):ℝ)/1000000000000000 ≤ u/16/1000000000000000 := by gcongr
  linarith
/-- the exponential of the normal density, from a lower bound of the argument -/
theorem gauss_ok {y : ℤ} {b : ℝ} (hy : 0 ≤ y) (h : (y:ℝ) ≤ |b| *S) : exp (-(b/5)*(b/5)/2) ≤ S/expl (y*y/(50*S)) ∧ (0:ℝ) < expl (y*y/(50*S)) := by
  have hS : (0:ℝ) < (S:ℤ) := by norm_num
  obtain ⟨h₁,h₂⟩ := expl_ok (u := y*y/(50*S)) (Int.ediv_nonneg (mul_nonneg hy hy) (by norm_num))
  have h₃ : (0:ℝ) < expl (y*y/(50*S)) := by exact_mod_cast lt_of_lt_of_le (by norm_num) h₁
  refine ⟨?_,h₃⟩
  have h₄ : ((y*y/(50*S):ℤ):ℝ)/S ≤ b^2/50 := by
    rw [div_le_iff₀ hS]
    refine (floor_le _ (by norm_num)).trans ?_
    have hy' : (0:ℝ) ≤ y := by exact_mod_cast hy
    have := mul_le_mul h h hy' (by positivity)
    have e : |b| *S*(|b| *S) = b^2*S*S := by rw [←sq_abs b]; ring
    rw [e] at this
    push_cast at this ⊢
    rw [div_le_iff₀ (by norm_num)]
    linarith
  rw [show -(b/5)*(b/5)/2 = -(b^2/50) by ring,exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) h₃,one_mul]
  exact h₂.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₄) hS.le)

theorem unit_le : Arithmetic.unit*S ≤ KAP := by
  have hp : 0 < √(2*π) := by positivity
  rw [Arithmetic.unit,div_mul_eq_mul_div,div_le_iff₀ hp,one_mul]
  have h₁ : (2.5066282746309988:ℝ) ≤ √(2*π) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := Real.pi_gt_d20
    norm_num at this ⊢
    linarith
  have : ((S:ℤ):ℝ) ≤ KAP*2.5066282746309988 := by norm_num [KAP]
  exact this.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num [KAP]))

/-! ### The mass -/
theorem massB_sum (c₀ c₁ : ℤ × ℤ) (g : ℤ) (n : ℕ) (f : Fin n → ℤ × ℤ) : massB c₀ c₁ g (List.ofFn f) =
    ∑ j, ((f j).2*S/expl (max 0 (|place (f j).1 c₀.1 c₁.1|-g)*max 0 (|place (f j).1 c₀.1 c₁.1|-g)/(50*S))+1) := by
  induction n with
  | zero => simp [massB]
  | succ n ih => rw [List.ofFn_succ,massB,ih,Fin.sum_univ_succ]
set_option maxRecDepth 100000 in
theorem rl_eq : rl = List.ofFn fun j : Fin 48 => (rootW j*S/10^82,weightW j*S/10^82+1) := by decide +kernel
theorem place_ok {X₀ X₁ z : ℝ} {c₀ c₁ : ℤ × ℤ} {ζ : ℤ} (h₀ : App X₀ c₀) (h₁ : App X₁ c₁) (hz : |z| ≤ 1) (hζ : |z*S-ζ| ≤ 1) :
    ((max 0 (|place ζ c₀.1 c₁.1|-(max c₀.2 c₁.2+|c₁.1-c₀.1|/(2*S)+3)):ℤ):ℝ) ≤ |blend X₀ X₁ z| *S := by
  have hS : (0:ℝ) < (S:ℤ) := by norm_num
  rw [Int.cast_max,Int.cast_zero]
  refine max_le (by positivity) ?_
  have hz' := abs_le.mp hz
  have f₁ := floor_lt ((S-ζ)*c₀.1+(S+ζ)*c₁.1) (show (0:ℤ) < 2*S by norm_num)
  have f₂ := floor_le ((S-ζ)*c₀.1+(S+ζ)*c₁.1) (show (0:ℤ) < 2*S by norm_num)
  have f₃ := floor_lt |c₁.1-c₀.1| (show (0:ℤ) < 2*S by norm_num)
  have e : blend X₀ X₁ z*S-(((S-ζ)*c₀.1+(S+ζ)*c₁.1:ℤ):ℝ)/((2*S:ℤ):ℝ) =
      ((1-z)/2*(X₀*S-c₀.1)+(1+z)/2*(X₁*S-c₁.1))+(z*S-ζ)*((c₁.1-c₀.1)/((2*S:ℤ):ℝ)) := by
    unfold blend; push_cast; field_simp; (try ring)
  have b₁ : |(1-z)/2*(X₀*S-c₀.1)+(1+z)/2*(X₁*S-c₁.1)| ≤ ((max c₀.2 c₁.2:ℤ):ℝ) := by
    have m₁ : (c₀.2:ℝ) ≤ ((max c₀.2 c₁.2:ℤ):ℝ) := by exact_mod_cast le_max_left _ _
    have m₂ : (c₁.2:ℝ) ≤ ((max c₀.2 c₁.2:ℤ):ℝ) := by exact_mod_cast le_max_right _ _
    have p₁ : 0 ≤ (1-z)/2 := by linarith [hz'.2]
    have p₂ : 0 ≤ (1+z)/2 := by linarith [hz'.1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg p₁,abs_of_nonneg p₂]
    have := mul_le_mul_of_nonneg_left (h₀.trans m₁) p₁
    have := mul_le_mul_of_nonneg_left (h₁.trans m₂) p₂
    linarith
  have b₂ : |(z*S-ζ)*((c₁.1-c₀.1)/((2*S:ℤ):ℝ))| ≤ ((|c₁.1-c₀.1|:ℤ):ℝ)/((2*S:ℤ):ℝ) := by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < ((2*S:ℤ):ℝ)),Int.cast_abs,Int.cast_sub]
    exact mul_le_of_le_one_left (by positivity) hζ
  have b₃ := abs_add_le ((1-z)/2*(X₀*S-c₀.1)+(1+z)/2*(X₁*S-c₁.1)) ((z*S-ζ)*((c₁.1-c₀.1)/((2*S:ℤ):ℝ)))
  rw [←e] at b₃
  have b₄ : |blend X₀ X₁ z*S-(place ζ c₀.1 c₁.1:ℝ)| ≤ ((max c₀.2 c₁.2:ℤ):ℝ)+((|c₁.1-c₀.1|/(2*S):ℤ):ℝ)+2 := by
    have b₅ := abs_le.mp (b₃.trans (add_le_add b₁ b₂))
    unfold place
    rw [abs_le]
    constructor <;> linarith [b₅.1,b₅.2]
  have b₆ := abs_sub_abs_le_abs_sub (place ζ c₀.1 c₁.1:ℝ) (blend X₀ X₁ z*S)
  rw [abs_sub_comm] at b₆
  rw [abs_mul,abs_of_pos hS] at b₆
  push_cast at b₄ b₆ ⊢
  linarith

theorem mass_ok {X₀ X₁ : ℝ} {c₀ c₁ : ℤ × ℤ} (h₀ : App X₀ c₀) (h₁ : App X₁ c₁) :
    (∑ j, ruleCoeff j*exp (-(blend X₀ X₁ (ruleNode j)/5)*(blend X₀ X₁ (ruleNode j)/5)/2))*S ≤
      massB c₀ c₁ (max c₀.2 c₁.2+|c₁.1-c₀.1|/(2*S)+3) rl := by
  have hS : (0:ℝ) < (S:ℤ) := by norm_num
  have hM : ((meshScale:ℤ):ℝ) = ((10^82:ℤ):ℝ) := rfl
  rw [rl_eq,massB_sum,sum_mul,Int.cast_sum]
  refine sum_le_sum fun j _ => ?_
  obtain ⟨n₁,n₂⟩ := nodes_checked j
  have hζ : |ruleNode j*S-((rootW j*S/10^82:ℤ):ℝ)| ≤ 1 := by
    have := floor_lt (rootW j*S) (show (0:ℤ) < 10^82 by norm_num)
    have := floor_le (rootW j*S) (show (0:ℤ) < 10^82 by norm_num)
    have e : ruleNode j*S = ((rootW j*S:ℤ):ℝ)/((10^82:ℤ):ℝ) := by rw [ruleNode,hM]; push_cast; ring
    rw [e,abs_le]
    constructor <;> linarith
  have hc : ruleCoeff j*S ≤ ((weightW j*S/10^82+1:ℤ):ℝ) := by
    have := floor_lt (weightW j*S) (show (0:ℤ) < 10^82 by norm_num)
    have e : ruleCoeff j*S = ((weightW j*S:ℤ):ℝ)/((10^82:ℤ):ℝ) := by rw [ruleCoeff,hM]; push_cast; ring
    rw [e]; push_cast at this ⊢; linarith
  obtain ⟨g₁,g₂⟩ := gauss_ok (le_max_left _ _) (place_ok h₀ h₁ n₂.le hζ)
  (try dsimp only)
  set E := expl _ with hE
  have hE' : 0 < E := by exact_mod_cast g₂
  have := floor_lt ((weightW j*S/10^82+1)*S) hE'
  rw [Int.cast_add,Int.cast_one]
  refine le_trans ?_ this.le
  have k₁ := mul_le_mul hc g₁ (exp_pos _).le (le_trans (by positivity) hc)
  rw [Int.cast_mul (weightW j*S/10^82+1)]
  refine le_trans (le_of_eq ?_) (k₁.trans_eq (by ring))
  ring

/-! ### Soundness of the two tests -/
section sound
variable {p q R dn dd : ℤ} {x : ℝ}
theorem pos_app (hq : 0 < q) (hR : 0 ≤ R) (hdn : 0 ≤ dn) (hdd : 0 < dd) (hx : |x*q-p| ≤ R) {l : List ℤ} (hl : l.length ≤ 21) :
    ev (comb l ((table p q).map Prod.fst)) (x*q-p) = 800000000000000000000*q^20*exactDot (valuesAt x) 0 l ∧
    App (exactDot (valuesAt x) 0 l) (app R 1 (800000000000000000000*q^20) (comb l ((table p q).map Prod.fst))) ∧
    App (exactDot (tangent x (dn/dd)) 0 l) (app R dn (800000000000000000000*q^20*dd) (comb l ((table p q).map Prod.snd))) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hdd' : (0:ℝ) < dd := by exact_mod_cast hdd
  have hT := table_ok (p := p) (q := q) (x := x) (t := x*q-p) hq'.ne' (by field_simp; (try ring))
  obtain ⟨h₁,h₂⟩ := comb_ok l _ 0 hT (by rw [table,tabs_length]; exact hl)
  refine ⟨h₁,?_,?_⟩
  · have := app_ok hR hx (show (0:ℤ) ≤ 1 by norm_num) (show 0 < 800000000000000000000*q^20 by positivity) (comb l ((table p q).map Prod.fst))
    rw [h₁] at this
    convert this using 1
    push_cast; field_simp
  · have := app_ok hR hx hdn (show 0 < 800000000000000000000*q^20*dd by positivity) (comb l ((table p q).map Prod.snd))
    rw [h₂] at this
    convert this using 1
    rw [dot_linear]
    push_cast; field_simp
    (try ring)

theorem cutPos_dot (x : ℝ) (l : List ℤ) : cutPos x l = exactDot (valuesAt x) 0 l := (real_dot x 0 l).symm

theorem cell_sound (hq : 0 < q) (hR : 0 ≤ R) (hdn : 0 ≤ dn) (hdd : 0 < dd) (hx : |x*q-p| ≤ R) {c e : List ℤ} {P : List (List ℤ)} {tw : ℤ}
    (hc : c.length ≤ 21) (he : e.length ≤ 21) (hP : ∀ l ∈ P, l.length ≤ 21) (hv : ∀ z : ℝ, |z| ≤ 1 → |physicalEll x (dn/dd) z c e P| < 1.65)
    (h : cellT (table p q) q R dn dd c e P tw = true) :
    ∑ j, ruleCoeff j*density (cutPos x c) (cutPos x e) (ruleNode j)*(2*|physicalEll x (dn/dd) (ruleNode j) c e P|) ≤ tw/S := by
  have hS : (0:ℝ) < (S:ℤ) := by norm_num
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨c₀,c₁,c₂⟩ := pos_app hq hR hdn hdd hx hc
  obtain ⟨e₀,e₁,e₂⟩ := pos_app hq hR hdn hdd hx he
  have hw : App (cutPos x e-cutPos x c) (app R 1 (800000000000000000000*q^20) (addL (comb e ((table p q).map Prod.fst)) (smul (-1) (comb c ((table p q).map Prod.fst))))) := by
    have := app_ok hR hx (show (0:ℤ) ≤ 1 by norm_num) (show 0 < 800000000000000000000*q^20 by positivity)
      (addL (comb e ((table p q).map Prod.fst)) (smul (-1) (comb c ((table p q).map Prod.fst))))
    rw [ev_add,ev_smul,c₀,e₀] at this
    convert this using 1
    rw [cutPos_dot,cutPos_dot]
    push_cast; field_simp; (try ring)
  unfold cellT at h
  (try dsimp only at h)
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true h
  have hL := fun j : Fin 48 => ellB_ok (nodes_checked j).2.le hw h₁ c₂ e₂ (P := P)
    (fun l hl => ⟨(pos_app hq hR hdn hdd hx (hP l hl)).2.2,(pos_app hq hR hdn hdd hx (hP l hl)).2.1⟩) (hv _ (nodes_checked j).2.le).le
  rw [←cutPos_dot] at c₁ e₁
  have hm := mass_ok c₁ e₁
  set L := ellB _ _ _ _ _
  set B := massB _ _ _ _
  set w := app R 1 (800000000000000000000*q^20) (addL (comb e ((table p q).map Prod.fst)) (smul (-1) (comb c ((table p q).map Prod.fst))))
  set Sg := ∑ j, ruleCoeff j*exp (-(blend (cutPos x c) (cutPos x e) (ruleNode j)/5)*(blend (cutPos x c) (cutPos x e) (ruleNode j)/5)/2) with hSg
  have w₁ := hw.lo
  have w₂ := hw.hi
  have hw₀ : 0 < cutPos x e-cutPos x c := by
    have : (0:ℝ) < lo w := by exact_mod_cast h₁
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) hS.le
    linarith
  have hu : 0 < Arithmetic.unit := Bernstein.Arithmetic.unit_pos
  have hr (j : Fin 48) : 0 ≤ ruleCoeff j := le_trans (by norm_num) (nodes_checked j).1.le
  have hSg₀ : 0 ≤ Sg := sum_nonneg fun j _ => mul_nonneg (hr j) (exp_pos _).le
  have hL₀ : (0:ℝ) ≤ L := by exact_mod_cast h₂
  let M : ℝ := (cutPos x e-cutPos x c)/10*Arithmetic.unit*Sg
  have hM₀ : 0 ≤ M := by positivity
  have k₁ : ∑ j, ruleCoeff j*density (cutPos x c) (cutPos x e) (ruleNode j)*(2*|physicalEll x (dn/dd) (ruleNode j) c e P|) ≤ M*(2*(L/S)) := by
    show _ ≤ (cutPos x e-cutPos x c)/10*Arithmetic.unit*Sg*(2*(L/S))
    rw [hSg,mul_sum,sum_mul]
    refine sum_le_sum fun j _ => ?_
    have := (le_div_iff₀ hS).mpr (hL j)
    have e₁ : ruleCoeff j*density (cutPos x c) (cutPos x e) (ruleNode j) = (cutPos x e-cutPos x c)/10*Arithmetic.unit*(ruleCoeff j*
      exp (-(blend (cutPos x c) (cutPos x e) (ruleNode j)/5)*(blend (cutPos x c) (cutPos x e) (ruleNode j)/5)/2)) := by
      unfold density Arithmetic.normal; ring
    rw [e₁]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by norm_num)) ?_
    exact mul_nonneg (by positivity) (mul_nonneg (hr j) (exp_pos _).le)
  have k₂ : M*S ≤ ((hi w*KAP*B/(10*S*S)+1:ℤ):ℝ) := by
    have f := floor_lt (hi w*KAP*B) (show (0:ℤ) < 10*S*S by norm_num)
    rw [Int.cast_add,Int.cast_one]
    refine le_trans ?_ f.le
    have g₁ := mul_le_mul w₂ unit_le (by positivity) (le_trans (by positivity) w₂)
    have g₂ := mul_le_mul g₁ hm (by positivity) (le_trans (by positivity) g₁)
    rw [le_div_iff₀ (by norm_num)]
    refine le_trans (le_of_eq ?_) (g₂.trans_eq (by push_cast; ring))
    show (cutPos x e-cutPos x c)/10*Arithmetic.unit*Sg*_*_ = _
    push_cast; ring
  refine k₁.trans ?_
  have h₃' : 2*(L:ℝ)*((hi w*KAP*B/(10*S*S)+1:ℤ):ℝ) ≤ tw*S := by exact_mod_cast h₃
  have k₃ := mul_le_mul_of_nonneg_left k₂ (show (0:ℝ) ≤ 2*L by positivity)
  rw [le_div_iff₀ hS]
  have e : M*(2*(L/S))*S = 2*L*(M*S)/S := by field_simp; (try ring)
  rw [e,div_le_iff₀ hS]
  exact k₃.trans h₃'

theorem cut_sound (hq : 0 < q) (hR : 0 ≤ R) (hdn : 0 ≤ dn) (hdd : 0 < dd) (hx : |x*q-p| ≤ R) {c : List ℤ} {tu : ℤ} (hc : c.length ≤ 21)
    (h : cutT (table p q) q R dn dd c tu = true) : Arithmetic.normal (cutPos x c/5)/5*|cutVel x (dn/dd) c| ≤ tu/S := by
  have hS : (0:ℝ) < (S:ℤ) := by norm_num
  obtain ⟨-,c₁,c₂⟩ := pos_app hq hR hdn hdd hx hc
  unfold cutT at h
  (try dsimp only at h)
  have h := of_decide_eq_true h
  rw [←cutPos_dot] at c₁
  set a := app R 1 (800000000000000000000*q^20) (comb c ((table p q).map Prod.fst))
  have hy : ((max 0 (|a.1|-a.2):ℤ):ℝ) ≤ |cutPos x c| *S := by
    rw [Int.cast_max,Int.cast_zero]
    refine max_le (by positivity) ?_
    have := abs_sub_abs_le_abs_sub (a.1:ℝ) (cutPos x c*S)
    rw [abs_sub_comm,abs_mul,abs_of_pos hS] at this
    have := this.trans c₁
    push_cast at this ⊢
    linarith
  obtain ⟨g₁,g₂⟩ := gauss_ok (le_max_left _ _) hy
  set E := expl _
  have hu : 0 < Arithmetic.unit := Bernstein.Arithmetic.unit_pos
  have h' : (KAP:ℝ)*mag (app R dn (800000000000000000000*q^20*dd) (comb c ((table p q).map Prod.snd))) ≤ 5*E*tu := by exact_mod_cast h
  have k₁ := mul_le_mul unit_le c₂.mag (by positivity) (le_trans (by positivity) unit_le)
  have k₂ := k₁.trans h'
  have k₃ := mul_le_mul_of_nonneg_left g₁ (show 0 ≤ Arithmetic.unit/5*|exactDot (tangent x (dn/dd)) 0 c| by positivity)
  have e₁ : Arithmetic.normal (cutPos x c/5)/5*|cutVel x (dn/dd) c| = Arithmetic.unit/5*|exactDot (tangent x (dn/dd)) 0 c| *
      exp (-(cutPos x c/5)*(cutPos x c/5)/2) := by unfold Arithmetic.normal cutVel; ring
  rw [e₁]
  refine k₃.trans ?_
  rw [mul_div_assoc',div_le_div_iff₀ g₂ hS]
  linarith
end sound

/-! ### The two families -/
open Wits.Gaussian.V14.Outer.Debit (phase)
set_option maxRecDepth 100000
theorem arc_lengths : (∀ i, (Outer.Arc.cuts i).length ≤ 21) ∧ ∀ i, ∀ l ∈ Outer.Arc.cells i, l.length ≤ 21 := by decide +kernel
theorem wide_lengths : (∀ i, (Outer.Wide13.cuts i).length ≤ 21) ∧ ∀ i, ∀ l ∈ Outer.Wide13.cells i, l.length ≤ 21 := by decide +kernel
theorem arc_rate : (2:ℝ)/pin = ((200000000000000000:ℤ):ℝ)/((329462462351828166:ℤ):ℝ) := by norm_num [pin]
theorem wide_rate : (6.25:ℝ) = ((25:ℤ):ℝ)/((4:ℤ):ℝ) := by norm_num
theorem Wa_eq (i : Fin 12) : (tWa i:ℝ)/S = Wa i := by fin_cases i <;> norm_num [tWa,Wa]
theorem Ua_eq (i : Fin 11) : (tUa i:ℝ)/S = Ua i := by fin_cases i <;> norm_num [tUa,Ua]
theorem Ww_eq (i : Fin 13) : (tWw i:ℝ)/S = Ww i := by fin_cases i <;> norm_num [tWw,Ww]
theorem Uw_eq (i : Fin 12) : (tUw i:ℝ)/S = Uw i := by fin_cases i <;> norm_num [tUw,Uw]

theorem arc_box {p : ℤ} (h : arcT p) {x : ℝ} (hx : |x| ≤ 1.05) (hp : |x*8000-p| ≤ 171) : WeightAt (arcFamily x) Wa Ua := by
  have hp' : |x*((8000:ℤ):ℝ)-p| ≤ ((171:ℤ):ℝ) := by exact_mod_cast hp
  constructor
  · intro i
    have := cell_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp' (arc_lengths.1 _) (arc_lengths.1 _) (arc_lengths.2 i)
      (fun z hz => by rw [←arc_rate]; exact arc_ell hx hz i) (h.1 i)
    rw [Wa_eq,←arc_rate] at this
    exact this
  · intro i
    have := cut_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp' (arc_lengths.1 _) (h.2 i)
    rw [Ua_eq,←arc_rate] at this
    exact this
theorem wide_box {p : ℤ} (h : wideT p) {x : ℝ} (hx : |x| ≤ 1.05) (hp : |x*10-p| ≤ 1) : WeightAt (wideFamily x) Ww Uw := by
  have hp' : |x*((10:ℤ):ℝ)-p| ≤ ((1:ℤ):ℝ) := by exact_mod_cast hp
  constructor
  · intro i
    have := cell_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp' (wide_lengths.1 _) (wide_lengths.1 _) (wide_lengths.2 i)
      (fun z hz => by rw [←wide_rate]; exact wide_ell hx hz i) (h.1 i)
    rw [Ww_eq,←wide_rate] at this
    exact this
  · intro i
    have := cut_sound (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp' (wide_lengths.1 _) (h.2 i)
    rw [Uw_eq,←wide_rate] at this
    exact this

theorem crude (x : ℝ) (hx : |x| ≤ 1.05) :
    ∃ W U, WeightAt (arcFamily x) W U ∧ (∀ i, 0 ≤ W i) ∧ (∀ i, 0 ≤ U i) ∧ ∑ i, W i ≤ 3.4 ∧ ∑ i, U i ≤ 1.5 := by
  have hm (i : Fin 12) (j : Fin 48) : 0 ≤ (arcFamily x).nodeMass i j := le_trans (by norm_num) (Family.arc_minimum hx i j).le
  have hw (i : Fin 11) : 0 ≤ (arcFamily x).cutWeight i ∧ (arcFamily x).cutWeight i ≤ 0.08 := by
    unfold Family.cutWeight
    have a := Arithmetic.normal_pos (cutPos (arcFamily x).phase ((arcFamily x).cuts i.castSucc.succ)/5)
    have b := Arithmetic.normal_cap (cutPos (arcFamily x).phase ((arcFamily x).cuts i.castSucc.succ)/5)
    constructor <;> linarith
  refine ⟨fun i => 3.3*∑ j, (arcFamily x).nodeMass i j,fun i => (arcFamily x).cutWeight i*|(arcFamily x).cutSpeed i|,⟨fun i => ?_,fun i => le_rfl⟩,
    fun i => mul_nonneg (by norm_num) (sum_nonneg fun j _ => hm i j),fun i => mul_nonneg (hw i).1 (abs_nonneg _),?_,?_⟩
  · show _ ≤ 3.3*∑ j, (arcFamily x).nodeMass i j
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have := arc_ell hx (nodes_checked j).2.le i
    refine (mul_le_mul_of_nonneg_left (show _ ≤ (3.3:ℝ) from ?_) (hm i j)).trans_eq (mul_comm _ _)
    show 2*|physicalEll x (2/pin) (ruleNode j) (Outer.Arc.cuts i.castSucc) (Outer.Arc.cuts i.succ) (Outer.Arc.cells i)| ≤ 3.3
    linarith
  · rw [←mul_sum]
    linarith [Family.arc_total hx]
  · have h (i : Fin 11) : (arcFamily x).cutWeight i*|(arcFamily x).cutSpeed i| ≤ 0.08*1.34 :=
      mul_le_mul (hw i).2 ((real_arc hx).velocity i.castSucc.succ).le (abs_nonneg _) (by norm_num)
    refine (sum_le_sum fun i _ => h i).trans ?_
    norm_num

end PanPlan.Weight
namespace PanPlan
open Weight in
/-- **Layer 7** -/
theorem weightLayer : WeightLayer := by
  refine ⟨crude,fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨h₁,h₂⟩ := hx
    have hx : |x| ≤ 1.05 := by rw [abs_le]; constructor <;> linarith
    rcases le_total x 0.92175 with h₃ | h₃
    · exact arc_box arc₀ hx (by rw [abs_le]; push_cast; constructor <;> linarith)
    rcases le_total x 0.9645 with h₄ | h₄
    · exact arc_box arc₁ hx (by rw [abs_le]; push_cast; constructor <;> linarith)
    rcases le_total x 1.00725 with h₅ | h₅
    · exact arc_box arc₂ hx (by rw [abs_le]; push_cast; constructor <;> linarith)
    · exact arc_box arc₃ hx (by rw [abs_le]; push_cast; constructor <;> linarith)
  · have h₁ := abs_le.mp hx
    have hx' : |x| ≤ 1.05 := hx.trans (by norm_num)
    rcases le_total x 0 with h₂ | h₂
    · exact wide_box wide₀ hx' (by rw [abs_le]; push_cast; constructor <;> linarith [h₁.1])
    · exact wide_box wide₁ hx' (by rw [abs_le]; push_cast; constructor <;> linarith [h₁.2])
end PanPlan
end
