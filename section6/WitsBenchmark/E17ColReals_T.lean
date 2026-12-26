/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E17ColFold

@[expose] public section

/-! E.17, force columns: the digits of a node sum and the real sums over the ordinates. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
open Real (exp)
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- The data of the ordinate `Z` in the block `|1000 g-G| ≤ R`. -/
def siteZ (R : ℕ) (G Z : ℤ) : Site :=
  siteR R G Z (ordS G Z) (capF Z.natAbs) (capF (((ordS G Z).natAbs+R)/20+1))
def span (lo : ℤ) (m : ℕ) : Finset ℤ := (Finset.range m).image fun j : ℕ => lo+(j:ℤ)
theorem sum_span (lo : ℤ) (m : ℕ) (f : ℤ → ℝ) :
    ∑ n ∈ span lo m, f n = ∑ j ∈ Finset.range m, f (lo+(j:ℕ)) := by
  unfold span
  exact Finset.sum_image fun a _ b _ h => by simpa using h
theorem mem_span {lo n : ℤ} {m : ℕ} : n ∈ span lo m ↔ lo ≤ n ∧ n < lo+m := by
  unfold span
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    have := Finset.mem_range.mp hj
    omega
  rintro ⟨h₁,h₂⟩
  exact ⟨(n-lo).toNat,Finset.mem_range.mpr (by omega),by omega⟩

/-- Weighted sum of entry `i`. -/
def asum (R : ℕ) (G lo : ℤ) (m : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  ∑ n ∈ span lo m, (one ((G:ℝ)/1000) t n*ent (siteZ R G n) true i+nul ((G:ℝ)/1000) t n*ent (siteZ R G n) false i)

theorem E_abs_nat (Z : ℤ) : E ((Z:ℝ)/50) = E (((20*Z.natAbs:ℕ):ℝ)/1000) := by
  unfold E
  congr 2
  push_cast
  rw [abs_cast]
  rw [div_pow,div_pow,mul_pow,sq_abs]
  ring
theorem E_abs_nat' (S : ℤ) : E ((S:ℝ)/1000) = E (((S.natAbs:ℕ):ℝ)/1000) := by
  unfold E
  rw [abs_cast,div_pow,div_pow,sq_abs]
theorem ordS_real (G Z : ℤ) : (G:ℝ)/1000-(Z:ℝ)/50 = ((ordS G Z:ℤ):ℝ)/1000 := by
  unfold ordS;push_cast;ring
theorem E_le_one (x : ℝ) : E x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [sq_nonneg x])

theorem weights_ok {e : ℕ} {t : ℝ} (ht : exp t ≤ 9000000)
    (he : |(e:ℝ)-340282366920938463463374607431768211456*exp t| ≤ 268435456) {G Z : ℤ}
    (hZ : Z.natAbs ≤ 800) (hS : (ordS G Z).natAbs ≤ 16000) :
    |(w₁N (aN e (gau (20*Z.natAbs))) (gau (ordS G Z).natAbs):ℝ)-340282366920938463463374607431768211456*
      one ((G:ℝ)/1000) t Z| ≤ 1600000000 ∧
    |(w₀N (aN e (gau (20*Z.natAbs))) (gau (ordS G Z).natAbs):ℝ)-340282366920938463463374607431768211456*
      nul ((G:ℝ)/1000) t Z| ≤ 1600000000 := by
  unfold one nul
  rw [ordS_real,E_abs_nat,E_abs_nat']
  exact weight_ok (gau_ok (by omega)) (gau_ok hS) ⟨(E_pos _).le,E_le_one _⟩ (E_pos _) (E_pos _)
    (Real.exp_pos t) ht he

theorem slot_size {n : ℕ} {x : ℝ} (h₁ : 1 ≤ n) (h₂ : n ≤ TOP) (h : (n:ℝ) = (BIAS:ℝ)+x) : |x| ≤ BIAS := by
  have a₁ : (1:ℝ) ≤ n := by exact_mod_cast h₁
  have a₂ : (n:ℝ) ≤ 2*(BIAS:ℝ) := by
    have : n ≤ 2*BIAS := h₂.trans (by rw [TOP_val];omega)
    exact_mod_cast this
  exact abs_le.mpr ⟨by linarith only [h,a₁],by linarith only [h,a₂]⟩

theorem mul_close {x u v b d : ℝ} (hx : |x| ≤ b) (h : |u-v| ≤ d) (hb : 0 ≤ b) : |x*u-x*v| ≤ b*d := by
  rw [←mul_sub,abs_mul]
  exact mul_le_mul hx h (abs_nonneg _) hb

theorem digit_real {e R : ℕ} {G lo : ℤ} {m : ℕ} {t : ℝ} (hm : m ≤ 1151) (ht : exp t ≤ 9000000)
    (he : |(e:ℝ)-340282366920938463463374607431768211456*exp t| ≤ 268435456)
    (hr : ∀ i < m, ∀ x, InRange (slotZS R G (lo+(i:ℕ)) x))
    (hZ : ∀ i < m, (lo+(i:ℕ)).natAbs ≤ 800 ∧ (ordS G (lo+(i:ℕ))).natAbs ≤ 16000) {i : ℕ} (hi : i < 14) :
    |((digS e R G lo m i:ℝ)-(digS e R G lo m 5:ℝ))-340282366920938463463374607431768211456*(scl i*asum R G lo m t i)| ≤
      12259964326927110866866776217202473468949912977468817408 := by
  unfold digS asum
  rw [sum_span,Finset.mul_sum,Finset.mul_sum]
  push_cast
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  have step : ∀ j ∈ Finset.range m, |(((slotZS R G (lo+(j:ℕ)) true i:ℝ)*(w₁N (aN e (gau (20*(lo+(j:ℕ)).natAbs))) (gau (ordS G (lo+(j:ℕ))).natAbs):ℝ)+
      (slotZS R G (lo+(j:ℕ)) false i:ℝ)*(w₀N (aN e (gau (20*(lo+(j:ℕ)).natAbs))) (gau (ordS G (lo+(j:ℕ))).natAbs):ℝ))-
      ((slotZS R G (lo+(j:ℕ)) true 5:ℝ)*(w₁N (aN e (gau (20*(lo+(j:ℕ)).natAbs))) (gau (ordS G (lo+(j:ℕ))).natAbs):ℝ)+
      (slotZS R G (lo+(j:ℕ)) false 5:ℝ)*(w₀N (aN e (gau (20*(lo+(j:ℕ)).natAbs))) (gau (ordS G (lo+(j:ℕ))).natAbs):ℝ)))-
      340282366920938463463374607431768211456*(scl i*(one ((G:ℝ)/1000) t (lo+(j:ℕ))*ent (siteZ R G (lo+(j:ℕ))) true i+
        nul ((G:ℝ)/1000) t (lo+(j:ℕ))*ent (siteZ R G (lo+(j:ℕ))) false i))| ≤ (BIAS:ℝ)*1600000000+(BIAS:ℝ)*1600000000 := by
    intro j hj
    have hj := Finset.mem_range.mp hj
    obtain ⟨z,s⟩ := hZ j hj
    obtain ⟨a₁,a₀⟩ := weights_ok ht he z s
    have hG : G = 20*(lo+(j:ℤ))+ordS G (lo+(j:ℕ)) := by unfold ordS;ring
    have r₁ := slot_real hG (hr j hj true) i hi
    have r₀ := slot_real hG (hr j hj false) i hi
    have q₁ := slot_real hG (hr j hj true) 5 (by norm_num)
    have q₀ := slot_real hG (hr j hj false) 5 (by norm_num)
    have z5 : scl 5 = 0 := rfl
    rw [z5,zero_mul,add_zero] at q₁ q₀
    have b₁ := slot_size (hr j hj true i hi).1 (hr j hj true i hi).2 r₁
    have b₀ := slot_size (hr j hj false i hi).1 (hr j hj false i hi).2 r₀
    have hB : (0:ℝ) ≤ BIAS := Nat.cast_nonneg _
    have c₁ := mul_close b₁ a₁ hB
    have c₀ := mul_close b₀ a₀ hB
    change (slotZS R G (lo+(j:ℕ)) true i:ℝ) = _ at r₁
    change (slotZS R G (lo+(j:ℕ)) false i:ℝ) = _ at r₀
    change (slotZS R G (lo+(j:ℕ)) true 5:ℝ) = _ at q₁
    change (slotZS R G (lo+(j:ℕ)) false 5:ℝ) = _ at q₀
    change |scl i*ent (siteZ R G (lo+(j:ℕ))) true i*_-scl i*ent (siteZ R G (lo+(j:ℕ))) true i*_| ≤ _ at c₁
    change |scl i*ent (siteZ R G (lo+(j:ℕ))) false i*_-scl i*ent (siteZ R G (lo+(j:ℕ))) false i*_| ≤ _ at c₀
    change (slotZS R G (lo+(j:ℕ)) true i:ℝ) = (BIAS:ℝ)+scl i*ent (siteZ R G (lo+(j:ℕ))) true i at r₁
    change (slotZS R G (lo+(j:ℕ)) false i:ℝ) = (BIAS:ℝ)+scl i*ent (siteZ R G (lo+(j:ℕ))) false i at r₀
    rw [r₁,r₀,q₁,q₀]
    refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le _ _).trans (add_le_add c₁ c₀))
    ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum step).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hm' : (m:ℝ) ≤ 1151 := by exact_mod_cast hm
  have hB : (BIAS:ℝ) = 1393796574908163946345982392040522594136121 := by unfold BIAS;norm_num
  rw [hB]
  refine (mul_le_mul_of_nonneg_right hm' (by norm_num)).trans (by norm_num)
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
