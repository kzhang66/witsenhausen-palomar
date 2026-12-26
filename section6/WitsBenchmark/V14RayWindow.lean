/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayRatios

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}
namespace Jet
variable {a b l r : ℕ} {z : ℝ}

def pLo (r : ℕ) := 3380000000 * smallQuick (r-446058)
def pHi (l : ℕ) := 3400000000 * largeQuick (l-446083)
def qLo (a r : ℕ) := quotient (pLo r) (255 * largeQuick (a-r))
def qHi (b l : ℕ) := excess (pHi l) (212 * smallQuick (b-l))
def density (i : Bool) (z : ℝ) := (rates i).A * φ (rates i).l z

theorem pos (i : Bool) (z : ℝ) : 0 < density i z :=
  mul_pos (rates_ok i).1 (phi_pos ..)

theorem coord_gap (h : l ≤ a) : coord (a-l) = coord a - coord l := by
  rw [coord,coord,coord,Nat.cast_sub h,sub_div]

theorem share_bounds (hm : m ≤ 9) :
    2.12e-23 ≤ amount (10*m) ∧ amount (10*m) ≤ 2.55e-23 := by
  have h₀ : raw 0 = 25426628016 := by decide +kernel
  have h₉ : raw 90 = 21242634416 := by decide +kernel
  refine ⟨le_trans ?_ (level_order (b:=9) (by omega) hm),
    (level_order (a:=0) (by omega) (by omega)).trans ?_⟩
  · change 2.12e-23 ≤ amount 90
    norm_num [amount,h₉]
  change amount 0 ≤ 2.55e-23
  norm_num [amount,h₀]

theorem share_pos (hm : m ≤ 9) : 0 < amount (10*m) :=
  lt_of_lt_of_le (by norm_num) (share_bounds hm).1

theorem p_bounds (i : Bool) (hl : 470000 ≤ l) (hz : z ∈ Icc (coord l) (coord r)) :
    unit (pLo r) ≤ 10^25*density i z ∧ 10^25*density i z ≤ unit (pHi l) := by
  have ha : 3.38e-16 ≤ (rates i).A ∧ (rates i).A ≤ 3.40e-16 := by
    cases i <;> norm_num [rates]
  have hc : coord 446058 ≤ (rates i).l ∧ (rates i).l ≤ coord 446083 := by
    cases i <;> norm_num [rates,coord]
  have hx := Box.coord_mono (show 446083 ≤ l by omega)
  have hy : (rates i).l ≤ z := hc.2.trans (hx.trans hz.1)
  have hm : l ≤ r := by
    have h := hz.1.trans hz.2
    rw [coord,coord,div_le_div_iff_of_pos_right (by norm_num)] at h
    exact_mod_cast h
  have h₁ : unit (smallQuick (r-446058)) ≤ φ (rates i).l z := by
    apply Box.lower_normal
    rw [abs_of_nonneg (sub_nonneg.mpr hy),coord_gap (by omega)]
    exact sub_le_sub hz.2 hc.1
  have h₂ : φ (rates i).l z ≤ unit (largeQuick (l-446083)) := by
    apply higher_normal
    rw [abs_of_nonneg (sub_nonneg.mpr hy),coord_gap (by omega)]
    exact sub_le_sub hz.1 hc.2
  rw [pLo,pHi,u_mul,u_mul,density]
  push_cast
  constructor
  · linarith only [mul_le_mul ha.1 h₁ (unit_nonneg _) (rates_ok i).1.le]
  linarith only [mul_le_mul ha.2 h₂ (phi_pos ..).le (by norm_num)]

structure Panel (a b l r : ℕ) (x z : ℝ) : Prop where
  lo : 470000 ≤ l
  gap : r ≤ a
  signal : x ∈ Icc (coord a) (coord b)
  sample : z ∈ Icc (coord l) (coord r)

theorem distance (h : Panel a b l r x z) : coord (a-r) ≤ x-z ∧ x-z ≤ coord (b-l) := by
  have h₁ := h.signal
  have h₂ := h.sample
  have h₃ := Box.coord_mono h.gap
  have hh : l ≤ b := by
    have he := h₂.1.trans (h₂.2.trans (h₃.trans (h₁.1.trans h₁.2)))
    rw [coord,coord,div_le_div_iff_of_pos_right (by norm_num)] at he
    exact_mod_cast he
  rw [coord_gap h.gap,coord_gap hh]
  exact ⟨sub_le_sub h₁.1 h₂.2,sub_le_sub h₁.2 h₂.1⟩

theorem t_bounds (h : Panel a b l r x z) :
    unit (smallQuick (b-l)) ≤ φ x z ∧ φ x z ≤ unit (largeQuick (a-r)) := by
  have hv := distance h
  have hx : 0 ≤ x-z := le_trans (by unfold coord;positivity) hv.1
  have he : |z-x| = x-z := by rw [abs_sub_comm,abs_of_nonneg hx]
  exact ⟨Box.lower_normal (he.trans_le hv.2),higher_normal (hv.1.trans_eq he.symm)⟩

theorem q_bounds (h : Panel a b l r x z) (i : Bool) (hm : m ≤ 9) :
    unit (qLo a r) ≤ q (density i z) (amount (10*m)) z x ∧
    q (density i z) (amount (10*m)) z x ≤ unit (qHi b l) := by
  have hp := p_bounds i h.lo h.sample
  have hs := share_bounds hm
  have ht := t_bounds h
  have hw := (share_pos hm).le
  have hg : 10^25*(amount (10*m)*φ x z) ≤ unit (255*largeQuick (a-r)) := by
    rw [u_mul]
    push_cast
    linarith only [mul_le_mul hs.2 ht.2 (phi_pos ..).le (by norm_num)]
  have hd : unit (212*smallQuick (b-l)) ≤ 10^25*(amount (10*m)*φ x z) := by
    rw [u_mul]
    push_cast
    linarith only [mul_le_mul hs.1 ht.1 (unit_nonneg _) hw]
  exact ⟨q_lo (pos ..) hw hp.1 hg (add_pos_of_nonneg_of_pos (unit_nonneg _)
    (lt_of_lt_of_le (mul_pos (by norm_num) (mul_pos (share_pos hm) (phi_pos ..))) hg)),
    q_hi (pos ..) hw (by norm_num : (0:ℝ)<10^25) hp.2 hd⟩
end Jet
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
