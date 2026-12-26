/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracNatPrice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Route
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

def address (p q : ℕ) := Nat.sqrt (65536*q/p)
def band (p q : ℕ) := if q=p then 255 else address p q
def payment (l : List ℕ) (p q : ℕ) :=
  if q=0 then 0 else if q=p then p*entry (0::l) 256/10^8 else
    let i := address p q
    tabCharge p q i (entry (0::l) i) (entry (0::l) (i+1))

variable {p q : ℕ} {l : List ℕ}

theorem exact_band (hp : q < p) :
    address p q < 256 ∧ p*(address p q)^2 ≤ 65536*q ∧
    65536*q < p*(address p q+1)^2 := by
  have h1 := Nat.zero_lt_of_lt hp
  rw [address]
  constructor
  · rw [Nat.sqrt_lt',Nat.div_lt_iff_lt_mul h1];omega
  constructor
  · rw [Nat.mul_comm,← Nat.le_div_iff_mul_le h1,pow_two]
    exact Nat.sqrt_le _
  rw [Nat.mul_comm p,← Nat.div_lt_iff_lt_mul h1,pow_two]
  exact Nat.lt_succ_sqrt _

theorem band_fits (hp : q ≤ p) : Fits (band p q) p (65536*q) := by
  rw [band]
  split
  next he =>
    subst q
    unfold Fits axis
    norm_num
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) p]
  next he =>
    obtain ⟨h0,h1,h2⟩ := exact_band (lt_of_le_of_ne hp he)
    unfold Fits axis
    exact ⟨h0,by positivity,by positivity,by exact_mod_cast h1,by exact_mod_cast h2.le⟩

theorem charge_price (hc : checked l = true) (hp : q ≤ p) :
    (payment l p q : ℤ) = Price (ordinateRow l) (band p q) p q := by
  rw [payment]
  split
  next hz =>
    subst q
    by_cases he : 0=p
    · subst p
      simp [Price,fee]
    have ht : band p 0 = 0 := by simp [band,he,address]
    have hy : ordinateRow l 0 = 0 := by rw [ordinateRow,entry];norm_num
    rw [Price,ht,fee_lower,hy,axis,min_eq_right (show ((0:ℕ):ℝ) ≤ p by exact_mod_cast hp)]
    norm_num
  split
  next he =>
    rw [band,if_pos he]
    exact same_end _ _ _ he rfl
  next he =>
    rw [band,if_neg he]
    have hu := ((valid_grid hc).up _ (exact_band (lt_of_le_of_ne hp he)).1)
    unfold ordinateRow at hu
    exact exact_charge _ _ _ _ _ hp (Nat.cast_le.mp hu)
      (exact_band (lt_of_le_of_ne hp he)).2.1 rfl rfl

end Wits.Gaussian.Local.Route
