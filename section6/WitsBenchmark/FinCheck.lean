/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.FinEnds

@[expose] public section

/-! Final assembly of one panel, part 3: the integer tests of single entries.
All recorded numbers are integers at scale `2^36`; `Dk` is the unit `MovingPanels.D`. -/
namespace W19
open Finset
set_option autoImplicit false

/-- The unit of the recorded matrices (`MovingPanels.D`). -/
def Dk : ℤ := 2^132*5^12

theorem Dk_pos : (0:ℝ) < (Dk:ℝ) := by norm_num [Dk]

/-! ### A bulk entry -/
/-- `|(0.04 L/D - V/H)/(λ/D) - mid/2^36| + 6e-7 ≤ rad/2^36`, from the centre `a` and the
deviation `dv` of `V` at scale `2^56`. -/
def bulkOK (D : ℤ) (H lam : ℕ) (L a : ℤ) (dv : ℕ) (mid rad : ℤ) : Bool :=
  decide (|10^7*(H:ℤ)*2^56*L - 25*10^7*D*a - mid*(25*10^7*(H:ℤ)*(lam:ℤ)*2^20)| +
    25*10^7*D*(dv:ℤ) + 150*(H:ℤ)*(lam:ℤ)*2^56 ≤ rad*(25*10^7*(H:ℤ)*(lam:ℤ)*2^20))

theorem bulk_entry {D : ℤ} (hD : 0 < D) {V : ℝ} {a : ℤ} {dv : ℕ} (hV : |V*2^56 - a| ≤ (dv:ℝ))
    {H lam : ℕ} (hH : 0 < H) (hl : 0 < lam) {L mid rad : ℤ}
    (h : bulkOK D H lam L a dv mid rad = true) :
    |(0.04*((L:ℝ)/D) - V/H)/((lam:ℝ)/D) - (mid:ℝ)/2^36| + 6e-7 ≤ (rad:ℝ)/2^36 := by
  have h' := of_decide_eq_true h
  have hr : |(10^7*(H:ℝ)*2^56*L - 25*10^7*D*a - mid*(25*10^7*(H:ℝ)*lam*2^20))| +
      25*10^7*(D:ℝ)*dv + 150*(H:ℝ)*lam*2^56 ≤ rad*(25*10^7*(H:ℝ)*lam*2^20) := by
    exact_mod_cast h'
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have hl' : (0:ℝ) < lam := by exact_mod_cast hl
  have hK : (0:ℝ) < 25*10^7*(H:ℝ)*lam*2^56 := by positivity
  set X : ℝ := 10^7*(H:ℝ)*2^56*L - 25*10^7*D*a - mid*(25*10^7*(H:ℝ)*lam*2^20) with hX
  have key : ((0.04*((L:ℝ)/D) - V/H)/((lam:ℝ)/D) - (mid:ℝ)/2^36)*(25*10^7*(H:ℝ)*lam*2^56) =
      X - 25*10^7*D*(V*2^56-a) := by
    rw [hX,show (0.04:ℝ) = 1/25 by norm_num]
    field_simp
    ring
  have h₁ : |(0.04*((L:ℝ)/D) - V/H)/((lam:ℝ)/D) - (mid:ℝ)/2^36| *(25*10^7*(H:ℝ)*lam*2^56) ≤
      |X| + 25*10^7*D*dv := by
    rw [←abs_of_pos hK,←abs_mul,key]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 25*10^7*D)]
    exact mul_le_mul_of_nonneg_left hV (by positivity)
  have h₂ : (6e-7:ℝ) = 150*(H:ℝ)*lam*2^56/(25*10^7*(H:ℝ)*lam*2^56) := by
    rw [eq_div_iff hK.ne',show (6e-7:ℝ) = 3/5000000 by norm_num]
    ring
  have h₃ : (rad:ℝ)/2^36 = rad*(25*10^7*(H:ℝ)*lam*2^20)/(25*10^7*(H:ℝ)*lam*2^56) := by
    rw [eq_div_iff hK.ne']
    ring
  rw [h₂,h₃,←le_sub_iff_add_le,←sub_div,le_div_iff₀ hK]
  linarith

/-! ### A site mass -/
/-- `0 ≤ mass` and `|u - mass/2^36| ≤ dev/2^36`, from the centre `a` and deviation `dv` of
`u exp(-ci)` at scale `2^56` and the enclosure `I` of `exp(ci)` at scale `2^60`. -/
def massOK (a : ℤ) (dv : ℕ) (I : Iv) (mass dev : ℤ) : Bool :=
  decide (0 ≤ mass ∧ (dv:ℤ) ≤ a ∧ (mass-dev)*2^80 ≤ (a-dv)*(I.lo:ℤ) ∧
    (a+dv)*(I.hi:ℤ) ≤ (mass+dev)*2^80)

theorem mass_entry {u : ℝ} {ci a : ℤ} {dv : ℕ} (hu : |u*Real.exp (-(ci:ℝ))*2^56 - a| ≤ (dv:ℝ))
    (hc : |((ci*2^56:ℤ):ℝ)| ≤ 2^62) {mass dev : ℤ} (h : massOK a dv (expI (ci*2^56)) mass dev = true) :
    0 ≤ (mass:ℝ)/2^36 ∧ |u - (mass:ℝ)/2^36| ≤ (dev:ℝ)/2^36 := by
  have h' := of_decide_eq_true h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h'
  have hE := expI_ok hc
  have he : ((ci*2^56:ℤ):ℝ)/2^56 = ci := by
    push_cast
    ring
  rw [he] at hE
  obtain ⟨hlo,hhi⟩ := hE
  set E : ℝ := Real.exp ci*2^60
  set X : ℝ := u*Real.exp (-(ci:ℝ))*2^56
  have hX : u*2^116 = X*E := by
    have : Real.exp (-(ci:ℝ))*Real.exp ci = 1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
    calc u*2^116 = u*(Real.exp (-(ci:ℝ))*Real.exp ci)*2^116 := by rw [this,mul_one]
      _ = X*E := by ring
  obtain ⟨hX₁,hX₂⟩ := abs_le.mp hu
  have r₂ : (dv:ℝ) ≤ a := by exact_mod_cast h₂
  have r₃ : ((mass:ℝ)-dev)*2^80 ≤ ((a:ℝ)-dv)*(expI (ci*2^56)).lo := by exact_mod_cast h₃
  have r₄ : ((a:ℝ)+dv)*(expI (ci*2^56)).hi ≤ ((mass:ℝ)+dev)*2^80 := by exact_mod_cast h₄
  have hlo0 : (0:ℝ) ≤ (expI (ci*2^56)).lo := Nat.cast_nonneg _
  have hXlo : (a:ℝ)-dv ≤ X := by linarith
  have hXhi : X ≤ (a:ℝ)+dv := by linarith
  have hE0 : 0 ≤ E := by positivity
  have l₁ : ((a:ℝ)-dv)*(expI (ci*2^56)).lo ≤ X*E :=
    mul_le_mul hXlo hlo hlo0 (by linarith)
  have l₂ : X*E ≤ ((a:ℝ)+dv)*(expI (ci*2^56)).hi :=
    mul_le_mul hXhi hhi hE0 (by linarith)
  have hp : (0:ℝ) < 2^116 := by positivity
  have k₁ : ((mass:ℝ)-dev)*2^80 ≤ u*2^116 := by rw [hX]; linarith
  have k₂ : u*2^116 ≤ ((mass:ℝ)+dev)*2^80 := by rw [hX]; linarith
  have hm : (0:ℝ) ≤ mass := by exact_mod_cast h₁
  refine ⟨by positivity,?_⟩
  have e : u - (mass:ℝ)/2^36 = (u*2^116 - mass*2^80)/2^116 := by field_simp; try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply];ring
  have e' : (dev:ℝ)/2^36 = dev*2^80/2^116 := by field_simp
  rw [e,e',abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp,abs_le]
  constructor <;> linarith

/-! ### A cut entry -/
/-- Row `i`, column `j` of the cut terms: `diag` for `i = j`, `h` the hit (`0` or `1`), `lam` the
column scale times `D`, `a`, `dv` the centre and deviation of the price difference at scale `2^56`,
`m₀`, `m₁` bounds of the two slopes at scale `2^56`, `wlo`, `whi` bounds of the row weight at
scale `2^36`, `RL` the entry at scale `2^36`. -/
def cutOK (D : ℤ) (diag : Bool) (h lam : ℕ) (a : ℤ) (dv m₀ m₁ wlo whi : ℕ) (RL : ℤ) : Bool :=
  let E50 : ℤ := 50*(dv:ℤ)+3*(h:ℤ)*((m₀:ℤ)+m₁)
  bif diag then
    decide (E50 ≤ 50*a ∧ RL*(lam:ℤ)*2^56*(50*10^9) ≤
      (wlo:ℤ)*(50*a-E50)*D*10^9 - (whi:ℤ)*(60000*(lam:ℤ)*2^56+3600*(h:ℤ)*D*2^56))
  else decide ((whi:ℤ)*((50*|a|+E50)*D*10^9+60000*(lam:ℤ)*2^56+3600*(h:ℤ)*D*2^56) ≤
      RL*(lam:ℤ)*2^56*(50*10^9))

theorem jump_bound {Jp c₀ c₁ d₀ d₁ : ℝ} {a : ℤ} {dv m₀ m₁ h : ℕ} (hJ : |Jp*2^56 - a| ≤ (dv:ℝ))
    (h₀ : |c₀| * 2^56 ≤ (m₀:ℝ)) (h₁ : |c₁| * 2^56 ≤ (m₁:ℝ)) (hd₀ : |d₀| ≤ 0.06) (hd₁ : |d₁| ≤ 0.06) :
    |(Jp+h*(c₀*d₀-c₁*d₁))*2^56 - a| * 50 ≤ ((50*(dv:ℤ)+3*(h:ℤ)*((m₀:ℤ)+m₁):ℤ):ℝ) := by
  have hp : (0:ℝ) < 2^56 := by positivity
  have hh : (0:ℝ) ≤ h := Nat.cast_nonneg _
  have e : (Jp+h*(c₀*d₀-c₁*d₁))*2^56 - a = (Jp*2^56-a) + h*((c₀*2^56)*d₀-(c₁*2^56)*d₁) := by ring
  have hd₀' : |d₀| ≤ 3/50 := hd₀.trans (by norm_num)
  have hd₁' : |d₁| ≤ 3/50 := hd₁.trans (by norm_num)
  have k₀ : |(c₀*2^56)*d₀| ≤ (m₀:ℝ)*(3/50) := by
    rw [abs_mul,abs_mul,abs_of_pos hp]
    exact mul_le_mul h₀ hd₀' (abs_nonneg _) (Nat.cast_nonneg _)
  have k₁ : |(c₁*2^56)*d₁| ≤ (m₁:ℝ)*(3/50) := by
    rw [abs_mul,abs_mul,abs_of_pos hp]
    exact mul_le_mul h₁ hd₁' (abs_nonneg _) (Nat.cast_nonneg _)
  have k₂ : |(h:ℝ)*((c₀*2^56)*d₀-(c₁*2^56)*d₁)| ≤ (h:ℝ)*((m₀:ℝ)*(3/50)+(m₁:ℝ)*(3/50)) := by
    rw [abs_mul,abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add k₀ k₁)) hh
  have k₃ := abs_add_le (Jp*2^56-a) ((h:ℝ)*((c₀*2^56)*d₀-(c₁*2^56)*d₁))
  rw [e]
  calc |(Jp*2^56-a) + h*((c₀*2^56)*d₀-(c₁*2^56)*d₁)| * 50
      ≤ (|Jp*2^56-a| + |(h:ℝ)*((c₀*2^56)*d₀-(c₁*2^56)*d₁)|) * 50 :=
        mul_le_mul_of_nonneg_right k₃ (by norm_num)
    _ ≤ ((dv:ℝ) + (h:ℝ)*((m₀:ℝ)*(3/50)+(m₁:ℝ)*(3/50))) * 50 :=
        mul_le_mul_of_nonneg_right (add_le_add hJ k₂) (by norm_num)
    _ = ((50*(dv:ℤ)+3*(h:ℤ)*((m₀:ℤ)+m₁):ℤ):ℝ) := by push_cast; ring

theorem cut_entry {D : ℤ} (hD : 0 < D) {Jp c₀ c₁ d₀ d₁ w : ℝ} {a : ℤ}
    {dv m₀ m₁ h lam wlo whi : ℕ} {RL : ℤ}
    (hJ : |Jp*2^56 - a| ≤ (dv:ℝ)) (h₀ : |c₀| * 2^56 ≤ (m₀:ℝ)) (h₁ : |c₁| * 2^56 ≤ (m₁:ℝ))
    (hd₀ : |d₀| ≤ 0.06) (hd₁ : |d₁| ≤ 0.06) (hw₁ : (wlo:ℝ)/2^36 ≤ w) (hw₂ : w ≤ (whi:ℝ)/2^36)
    (hl : 0 < lam) (diag : Bool) (hc : cutOK D diag h lam a dv m₀ m₁ wlo whi RL = true) :
    if diag then (RL:ℝ)/2^36 ≤ w*((Jp+h*(c₀*d₀-c₁*d₁))/((lam:ℝ)/D)) -
        |w| *(2*6e-7+|(h:ℝ)/((lam:ℝ)/D)| *(6e-7*|d₀|+6e-7*|d₁|))
      else |w*((Jp+h*(c₀*d₀-c₁*d₁))/((lam:ℝ)/D))| +
        |w| *(2*6e-7+|(h:ℝ)/((lam:ℝ)/D)| *(6e-7*|d₀|+6e-7*|d₁|)) ≤ (RL:ℝ)/2^36 := by
  have hG := jump_bound hJ h₀ h₁ hd₀ hd₁ (h:=h)
  generalize Jp+h*(c₀*d₀-c₁*d₁) = G at hG ⊢
  have h67 : (6e-7:ℝ) = 3/5000000 := by norm_num
  rw [h67]
  have hd₀' : |d₀| ≤ 3/50 := hd₀.trans (by norm_num)
  have hd₁' : |d₁| ≤ 3/50 := hd₁.trans (by norm_num)
  have hp : (0:ℝ) < 2^56 := by norm_num
  have hq : (0:ℝ) < 2^36 := by norm_num
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hl' : (0:ℝ) < lam := by exact_mod_cast hl
  have hh : (0:ℝ) ≤ h := Nat.cast_nonneg _
  have hwlo : (0:ℝ) ≤ (wlo:ℝ)/2^36 := div_nonneg (Nat.cast_nonneg _) hq.le
  have hw0 : 0 ≤ w := le_trans hwlo hw₁
  have hwhi : 0 ≤ (whi:ℝ)/2^36 := le_trans hw0 hw₂
  generalize hE : ((50*(dv:ℤ)+3*(h:ℤ)*((m₀:ℤ)+m₁):ℤ):ℝ) = E50 at hG
  have hL : (0:ℝ) < (lam:ℝ)*2^56 := by positivity
  obtain ⟨K,hK0,hDK⟩ : ∃ K : ℝ, 0 < K ∧ (D:ℝ) = K*((lam:ℝ)*2^56) :=
    ⟨(D:ℝ)/((lam:ℝ)*2^56),div_pos hD' hL,(div_mul_cancel₀ _ hL.ne').symm⟩
  have hmid : w*(G/((lam:ℝ)/D)) = w*((G*2^56)*K) := by
    rw [hDK]
    field_simp
    skip
  have hhit : |(h:ℝ)/((lam:ℝ)/D)| = h*2^56*K := by
    rw [abs_of_nonneg (div_nonneg hh (div_nonneg hl'.le hD'.le)),hDK]
    field_simp
  have hrad : |w| *(2*(3/5000000)+|(h:ℝ)/((lam:ℝ)/D)| *(3/5000000*|d₀|+3/5000000*|d₁|)) ≤
      (whi:ℝ)/2^36*(6/5000000+h*2^56*K*(9/125000000)) := by
    rw [hhit,abs_of_nonneg hw0]
    have e₂ : 3/5000000*|d₀|+3/5000000*|d₁| ≤ (9/125000000:ℝ) := by linarith
    have e₃ : 0 ≤ (h:ℝ)*2^56*K := by positivity
    have e₄ : 2*(3/5000000)+h*2^56*K*(3/5000000*|d₀|+3/5000000*|d₁|) ≤
        6/5000000+h*2^56*K*(9/125000000) := by
      have := mul_le_mul_of_nonneg_left e₂ e₃
      linarith
    have e₅ : 0 ≤ 2*(3/5000000)+h*2^56*K*(3/5000000*|d₀|+3/5000000*|d₁|) := by
      have := abs_nonneg d₀
      have := abs_nonneg d₁
      positivity
    exact mul_le_mul hw₂ e₄ e₅ hwhi
  rw [hmid]
  cases diag with
  | false =>
    simp only [cutOK,cond_false,decide_eq_true_eq] at hc
    have hc' : (whi:ℝ)*((50*|(a:ℝ)|+E50)*D*10^9+60000*(lam:ℝ)*2^56+3600*h*D*2^56) ≤
        RL*lam*2^56*(50*10^9) := by
      rw [←hE]; exact_mod_cast hc
    have hc'' : (whi:ℝ)*((50*|(a:ℝ)|+E50)*K*10^9+60000+3600*h*K*2^56) ≤ RL*(50*10^9) := by
      have e : (whi:ℝ)*((50*|(a:ℝ)|+E50)*D*10^9+60000*(lam:ℝ)*2^56+3600*h*D*2^56) =
          ((whi:ℝ)*((50*|(a:ℝ)|+E50)*K*10^9+60000+3600*h*K*2^56))*((lam:ℝ)*2^56) := by
        rw [hDK]; ring
      have e' : (RL:ℝ)*lam*2^56*(50*10^9) = (RL*(50*10^9))*((lam:ℝ)*2^56) := by ring
      rw [e,e'] at hc'
      exact le_of_mul_le_mul_right hc' hL
    simp only [Bool.false_eq_true,if_false]
    have hG' : |G*2^56| ≤ (50*|(a:ℝ)|+E50)/50 := by
      have h2 : |G*2^56 - a| ≤ E50/50 := by rw [le_div_iff₀ (by norm_num)]; exact hG
      have h3 := abs_sub_abs_le_abs_sub (G*2^56) (a:ℝ)
      have h4 : (50*|(a:ℝ)|+E50)/50 = |(a:ℝ)| + E50/50 := by ring
      rw [h4,add_comm]
      exact sub_le_iff_le_add.mp (h3.trans h2)
    have hm : |w*((G*2^56)*K)| ≤ (whi:ℝ)/2^36*((50*|(a:ℝ)|+E50)/50*K) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hw0,abs_of_pos hK0]
      exact mul_le_mul hw₂ (mul_le_mul_of_nonneg_right hG' hK0.le)
        (mul_nonneg (abs_nonneg _) hK0.le) hwhi
    have hfin : (whi:ℝ)/2^36*((50*|(a:ℝ)|+E50)/50*K) +
        (whi:ℝ)/2^36*(6/5000000+h*2^56*K*(9/125000000)) ≤ (RL:ℝ)/2^36 := by
      have e : (whi:ℝ)/2^36*((50*|(a:ℝ)|+E50)/50*K) +
          (whi:ℝ)/2^36*(6/5000000+h*2^56*K*(9/125000000)) =
          ((whi:ℝ)*((50*|(a:ℝ)|+E50)*K*10^9+60000+3600*h*K*2^56))/(50*10^9)/2^36 := by ring
      rw [e,div_le_div_iff_of_pos_right hq,div_le_iff₀ (by norm_num)]
      exact hc''
    linarith
  | true =>
    simp only [cutOK,cond_true,decide_eq_true_eq] at hc
    obtain ⟨hc₁,hc₂⟩ := hc
    have hc₁' : E50 ≤ 50*(a:ℝ) := by rw [←hE]; exact_mod_cast hc₁
    have hc₂' : (RL:ℝ)*lam*2^56*(50*10^9) ≤
        (wlo:ℝ)*(50*a-E50)*D*10^9 - (whi:ℝ)*(60000*(lam:ℝ)*2^56+3600*h*D*2^56) := by
      rw [←hE]; exact_mod_cast hc₂
    have hc'' : RL*(50*10^9) ≤ (wlo:ℝ)*(50*a-E50)*K*10^9 - (whi:ℝ)*(60000+3600*h*K*2^56) := by
      have e : (wlo:ℝ)*(50*a-E50)*D*10^9 - (whi:ℝ)*(60000*(lam:ℝ)*2^56+3600*h*D*2^56) =
          ((wlo:ℝ)*(50*a-E50)*K*10^9 - (whi:ℝ)*(60000+3600*h*K*2^56))*((lam:ℝ)*2^56) := by
        rw [hDK]; ring
      have e' : (RL:ℝ)*lam*2^56*(50*10^9) = (RL*(50*10^9))*((lam:ℝ)*2^56) := by ring
      rw [e,e'] at hc₂'
      exact le_of_mul_le_mul_right hc₂' hL
    simp only [if_true]
    have hGlo : (50*(a:ℝ)-E50)/50 ≤ G*2^56 := by
      have h2 : |G*2^56 - a| ≤ E50/50 := by rw [le_div_iff₀ (by norm_num)]; exact hG
      have := (abs_le.mp h2).1
      have h4 : (50*(a:ℝ)-E50)/50 = (a:ℝ) - E50/50 := by ring
      rw [h4]
      linarith
    have hm : (wlo:ℝ)/2^36*((50*(a:ℝ)-E50)/50*K) ≤ w*((G*2^56)*K) :=
      mul_le_mul hw₁ (mul_le_mul_of_nonneg_right hGlo hK0.le)
        (mul_nonneg (by linarith) hK0.le) hw0
    have hfin : (RL:ℝ)/2^36 ≤ (wlo:ℝ)/2^36*((50*(a:ℝ)-E50)/50*K) -
        (whi:ℝ)/2^36*(6/5000000+h*2^56*K*(9/125000000)) := by
      have e : (wlo:ℝ)/2^36*((50*(a:ℝ)-E50)/50*K) -
          (whi:ℝ)/2^36*(6/5000000+h*2^56*K*(9/125000000)) =
          ((wlo:ℝ)*(50*a-E50)*K*10^9 - (whi:ℝ)*(60000+3600*h*K*2^56))/(50*10^9)/2^36 := by ring
      rw [e,div_le_div_iff_of_pos_right hq,le_div_iff₀ (by norm_num)]
      exact hc''
    linarith

end W19
