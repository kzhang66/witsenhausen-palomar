/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracGridDebit

@[expose] public section

/-! ### PracCeil -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Numbers
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 4096
def unit : ℕ := 10^24
def amount (n : ℕ) := (n:ℝ)/unit
def up (n b : ℕ) := (n+b-1)/b
def horner (a b : ℕ) : ℕ → ℕ
  | 0 => 2*unit
  | j+1 => unit + up (horner a b j*a) (b*(18-j))

def power (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j+1 => up (power n j * power n j) unit

def expUpper (a b : ℕ) := power (horner a (64*b) 18) 6

theorem unit_pos : 0 < unit := by decide
theorem unit_r : (0:ℝ) < unit := by exact_mod_cast unit_pos
theorem amount_nonneg (n : ℕ) : 0 ≤ amount n := by unfold amount;positivity

theorem round (n : ℕ) {b : ℕ} (hb : 0 < b) : n ≤ up n b*b := by
  have h1 := Nat.mod_lt (n+b-1) hb
  have h2 := Nat.div_add_mod (n+b-1) b
  rw [up,Nat.mul_comm _ b]
  omega

theorem up_r (n : ℕ) {b : ℕ} (hb : 0 < b) : (n:ℝ)/b ≤ (up n b:ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb : (0:ℝ)< b)]
  exact_mod_cast round n hb

theorem power_bound (n j : ℕ) :
    amount n ^ ((2:ℕ)^j) ≤ amount (power n j) := by
  induction j with
  | zero => simp [power]
  | succ j ih =>
    rw [pow_succ,pow_mul,power]
    refine (pow_le_pow_left₀ (pow_nonneg (amount_nonneg n) _) ih 2).trans ?_
    have hh := div_le_div_of_nonneg_right (up_r (power n j*power n j) unit_pos) unit_r.le
    rw [Nat.cast_mul] at hh
    unfold amount
    exact le_trans (le_of_eq (by ring)) hh

theorem horner_step (a b k : ℕ) (hb : 0 < b) (hk : k < 18) :
    1+amount (horner a b k)*((a:ℝ)/b)/((18-k:ℕ):ℝ) ≤ amount (horner a b (k+1)) := by
  have hv := div_le_div_of_nonneg_right
    (up_r (horner a b k*a) (Nat.mul_pos hb (show 0 < 18-k by omega))) unit_r.le
  rw [Nat.cast_mul,Nat.cast_mul] at hv
  unfold amount
  rw [horner,Nat.cast_add,add_div,div_self unit_r.ne']
  apply add_le_add le_rfl
  exact le_trans (le_of_eq (by ring)) hv

end Wits.Gaussian.Local.Numbers
end
end

/-! ### PracMomSum -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

def minimumQ (n t u : ℝ) :=
  if 0 < n then if |t| ≤ n then u-|t|^2/n else u-2*|t|+n else 0

theorem quadr_min (hn : 0 < n) (t u : ℝ) (hx : |x| ≤ 1) :
    minimumQ n t u ≤ u+2*x*t+n*x^2 := by
  rw [minimumQ,if_pos hn]
  split
  · rw [sq_abs,sub_le_comm,le_div_iff₀ hn]
    linarith only [sq_nonneg (n*x+t)]
  next ht =>
    have hh : -|x| * |t| ≤ x*t := by rw [neg_mul,← abs_mul];exact neg_abs_le _
    have hs := mul_le_mul_of_nonneg_left (sq_nonneg (1-|x|)) hn.le
    have hv := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (le_of_not_ge ht))
    rw [sub_sq,sq_abs] at hs
    linarith only [hh,hs,hv]

theorem quadr_hit (hn : 0 < n) (t u : ℝ) :
    ∃ x, |x| ≤ 1 ∧ minimumQ n t u = u+2*x*t+n*x^2 := by
  rw [minimumQ,if_pos hn]
  split
  next ht =>
    refine ⟨-t/n,?_,?_⟩
    · rw [abs_div,abs_neg,abs_of_pos hn];exact (div_le_one hn).mpr ht
    rw [sq_abs];field_simp [hn.ne'];ring
  rcases le_total 0 t with h|h
  · exact ⟨-1,by norm_num,by rw [abs_of_nonneg h];ring⟩
  exact ⟨1,by norm_num,by rw [abs_of_nonpos h];ring⟩

def count (S : Finset ℤ) (N : ℤ → ℝ) := ∑ i ∈ S, N i
def firstMoment (S : Finset ℤ) (N : ℤ → ℝ) := ∑ i ∈ S, (i:ℝ)*N i
def secondMoment (S : Finset ℤ) (N : ℤ → ℝ) := ∑ i ∈ S, (i:ℝ)^2*N i
def dispCost (S : Finset ℤ) (N : ℤ → ℝ) (v : ℝ) := ∑ i ∈ S, ((i:ℝ)+v)^2*N i
def added (S : Finset ℤ) (N : ℤ → ℝ) :=
  minimumQ (count S N) (firstMoment S N) (secondMoment S N)

theorem expand (S : Finset ℤ) (N : ℤ → ℝ) (v : ℝ) :
    dispCost S N v = secondMoment S N+2*v*firstMoment S N+count S N*v^2 := by
  unfold dispCost secondMoment firstMoment count
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem optimum_shift (S : Finset ℤ) {N : ℤ → ℝ} (hn : ∀ i ∈ S, 0 ≤ N i) :
    (∀ v, |v| ≤ 1 → added S N ≤ dispCost S N v) ∧
    (∃ v, |v| ≤ 1 ∧ added S N = dispCost S N v) := by
  rcases (Finset.sum_nonneg hn).eq_or_lt with h|h
  · have he := (Finset.sum_eq_zero_iff_of_nonneg hn).mp h.symm
    have hu (v : ℝ) : dispCost S N v=0 := Finset.sum_eq_zero fun i hi => by rw [he i hi,mul_zero]
    have ha : added S N=0 := by rw [added,minimumQ,show count S N=0 from h.symm,if_neg (lt_irrefl _)]
    exact ⟨fun v _ => by rw [ha,hu],0,by norm_num,by rw [ha,hu]⟩
  change 0 < count S N at h
  simp_rw [expand,added]
  exact ⟨fun v hv => quadr_min h _ _ hv,quadr_hit h _ _⟩

end Wits.Gaussian.Local.Sites
end
end
