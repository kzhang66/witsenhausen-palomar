/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.FinCheck

@[expose] public section

/-! Final assembly of one panel, part 5: one bulk site.
`site_ok`: the sample of column `c` at a site of cell `i` with signal `β` (any enclosure `B` of `β`).
`massU_ok`: the site mass `unitR * W` from an enclosure of `W exp(-ci)`. -/
namespace W19
open Finset
set_option autoImplicit false

/-- Bulk test of one sample: cell `i`, column `c`, `B` encloses `β`, `L` the lift entry
(`A i c = L/D`), `lam` the column scale (`l c = lam/D`), `mid`, `rad` the recorded entry. -/
def siteOK (P : Panel) (l : List Seg) (T : List Total) (i c : ℕ) (B : Q) (L : ℤ) (lam : ℕ)
    (mid rad : ℤ) : Bool :=
  let V := siteVal P.S B (siteAcc P.MT i c l T)
  decide (B.mag ≤ (cellAt P i).bz) && bulkOK Dk P.H lam L V.a V.dev mid rad

theorem Dk_pos' : (0:ℤ) < Dk := Int.cast_pos.mp Dk_pos

variable {P : Panel} {M : Marks P.S.L} {D : Data} {Y J : ℤ → ℝ}

theorem site_ok (hP : PanelOK P M D) {l : List Seg} {T : List Total} (hS : SegsOK P M D Y J l T)
    (hch : chainOK (-(57*P.H)) l (57*P.H+1) = true) (hH : 0 < P.H) {i c : ℕ} (hi : i < D.C)
    (hc : c < P.U) {β : ℝ} {B : Q} (hB : Mem P.S M 56 β B) {L : ℤ} {lam : ℕ} (hl : 0 < lam)
    {mid rad : ℤ} (h : siteOK P l T i c B L lam mid rad = true) :
    |(0.04*((L:ℝ)/Dk)-Real.exp (-(β^2/2))*(∑ j ∈ Finset.Icc (-(57*P.H):ℤ) (57*P.H),
        siteV D (Y j) i β*D.speed (Y j) (J j) (cutAt P c) c i)/P.H)/((lam:ℝ)/Dk)-(mid:ℝ)/2^36|+6e-7
      ≤ (rad:ℝ)/2^36 := by
  unfold siteOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hm,hb⟩ := h
  have hm' : B.mag ≤ (cellAt P i).bz := of_decide_eq_true hm
  have hp : (0:ℝ) < 2^56 := by positivity
  have hβ : |β| * 2^56 ≤ (cellAt P i).bz := by
    have h₁ := hB.mag
    rw [abs_mul,abs_of_pos hp] at h₁
    exact h₁.trans (by exact_mod_cast hm')
  have hV := (siteVal_ok hP hS P.H hch hi hc hB hβ).dev
  have e : Real.exp (-(β^2/2))*(∑ j ∈ Finset.Icc (-(57*P.H):ℤ) (57*P.H),
      siteV D (Y j) i β*D.speed (Y j) (J j) (cutAt P c) c i) =
      ∑ j ∈ Finset.Icc (-(57*P.H):ℤ) (57*P.H), siteTerm P D Y J i c β j := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold siteTerm sP
    ring
  rw [e]
  exact bulk_entry Dk_pos' hV hH hl hb

/-! ### The mass of a site -/
/-- `0 ≤ mass` and `|unitR W - mass/2^36| ≤ dev/2^36` from the centre `a` and deviation `dv` of
`W exp(-ci)` (scale `2^56`), the enclosure `I` of `exp(ci)` (scale `2^60`) and `unit_close`. -/
def massUOK (a : ℤ) (dv : ℕ) (I : Iv) (mass dev : ℤ) : Bool :=
  decide (0 ≤ mass ∧ (dv:ℤ) ≤ a ∧ (mass-dev)*2^142 ≤ (unitN-1)*(a-dv)*(I.lo:ℤ) ∧
    (unitN+1)*(a+dv)*(I.hi:ℤ) ≤ (mass+dev)*2^142)

theorem massU_ok {W : ℝ} {ci a : ℤ} {dv : ℕ} (hu : |W*Real.exp (-(ci:ℝ))*2^56 - a| ≤ (dv:ℝ))
    (hc : |((ci*2^56:ℤ):ℝ)| ≤ 2^62) {mass dev : ℤ}
    (h : massUOK a dv (expI (ci*2^56)) mass dev = true) :
    0 ≤ (mass:ℝ)/2^36 ∧ |unitR*W - (mass:ℝ)/2^36| ≤ (dev:ℝ)/2^36 := by
  have h' := of_decide_eq_true h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h'
  have hE := expI_ok hc
  have he : ((ci*2^56:ℤ):ℝ)/2^56 = ci := by
    push_cast
    ring
  rw [he] at hE
  obtain ⟨hlo,hhi⟩ := hE
  have hN := unit_close
  obtain ⟨hN₁,hN₂⟩ := abs_le.mp hN
  set E : ℝ := Real.exp ci*2^60 with hEdef
  set X : ℝ := W*Real.exp (-(ci:ℝ))*2^56 with hXdef
  set Ur : ℝ := unitR*2^62 with hUr
  have hX : unitR*W*2^178 = Ur*(X*E) := by
    have : Real.exp (-(ci:ℝ))*Real.exp ci = 1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
    calc unitR*W*2^178 = unitR*W*(Real.exp (-(ci:ℝ))*Real.exp ci)*2^178 := by rw [this,mul_one]
      _ = Ur*(X*E) := by rw [hUr,hXdef,hEdef]; ring
  obtain ⟨hX₁,hX₂⟩ := abs_le.mp hu
  have r₂ : (dv:ℝ) ≤ a := by exact_mod_cast h₂
  have r₃ : ((mass:ℝ)-dev)*2^142 ≤ ((unitN:ℝ)-1)*((a:ℝ)-dv)*(expI (ci*2^56)).lo := by
    exact_mod_cast h₃
  have r₄ : ((unitN:ℝ)+1)*((a:ℝ)+dv)*(expI (ci*2^56)).hi ≤ ((mass:ℝ)+dev)*2^142 := by
    exact_mod_cast h₄
  have hlo0 : (0:ℝ) ≤ (expI (ci*2^56)).lo := Nat.cast_nonneg _
  have hXlo : (a:ℝ)-dv ≤ X := by linarith
  have hXhi : X ≤ (a:ℝ)+dv := by linarith
  have hE0 : 0 ≤ E := by positivity
  have hU1 : (0:ℝ) ≤ (unitN:ℝ)-1 := by norm_num [unitN]
  have hUr0 : 0 ≤ Ur := by linarith
  have l₁ : ((a:ℝ)-dv)*(expI (ci*2^56)).lo ≤ X*E :=
    mul_le_mul hXlo hlo hlo0 (by linarith)
  have l₂ : X*E ≤ ((a:ℝ)+dv)*(expI (ci*2^56)).hi :=
    mul_le_mul hXhi hhi hE0 (by linarith)
  have l₃ : ((unitN:ℝ)-1)*(((a:ℝ)-dv)*(expI (ci*2^56)).lo) ≤ Ur*(X*E) :=
    mul_le_mul (by linarith) l₁ (mul_nonneg (by linarith) hlo0) hUr0
  have l₄ : Ur*(X*E) ≤ ((unitN:ℝ)+1)*(((a:ℝ)+dv)*(expI (ci*2^56)).hi) :=
    mul_le_mul (by linarith) l₂ (mul_nonneg (by linarith) hE0) (by linarith)
  have hm : (0:ℝ) ≤ mass := by exact_mod_cast h₁
  refine ⟨by positivity,?_⟩
  have hp : (0:ℝ) < 2^178 := by positivity
  have e : unitR*W - (mass:ℝ)/2^36 = (unitR*W*2^178 - mass*2^142)/2^178 := by
    field_simp
    skip
  have e' : (dev:ℝ)/2^36 = dev*2^142/2^178 := by
    field_simp
  rw [e,e',abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp,abs_le,hX]
  constructor
  · linarith
  · linarith

end W19
