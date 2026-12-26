/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFeeBound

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

def verify (k old : ℕ) : List ℕ → Bool
  | [] => true
  | v::vs => decide (old ≤ v ∧ v*k^2 ≤ old*(k+1)^2 ∧ v ≤ 10^8 ∧ v-old < 10000000) &&
      verify (k+1) v vs

def entry : List ℕ → ℕ → ℕ
  | [],_ => 0
  | u::_,0 => u
  | _::vs,i+1 => entry vs i

theorem verification (l : List ℕ) (k old : ℕ) (h : verify k old l = true)
    (i : ℕ) (hi : i < l.length) :
    entry (old::l) i ≤ entry (old::l) (i+1) ∧
    entry (old::l) (i+1)*(k+i)^2 ≤ entry (old::l) i*(k+i+1)^2 ∧
    entry (old::l) (i+1) ≤ 10^8 ∧ entry (old::l) (i+1)-entry (old::l) i < 10000000 := by
  induction l generalizing k old i with
  | nil => simp at hi
  | cons v vs ih =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    cases i with
    | zero => simpa only [entry,Nat.add_zero] using h.1
    | succ i =>
      have hv := ih (k+1) v h.2 i (by simpa using hi)
      rw [show k+1+i=k+(i+1) by omega] at hv
      exact hv

def ordinateRow (l : List ℕ) (i : ℕ) : ℝ := entry (0::l) i
def checked (l : List ℕ) := (l.length == 256) && verify 0 0 l
theorem valid_grid {l : List ℕ} (h : checked l = true) : Grid (ordinateRow l) := by
  rw [checked,Bool.and_eq_true,beq_iff_eq] at h
  have ht (i : ℕ) (hi : i < 256) := verification l 0 0 h.2 i (by rwa [h.1])
  refine ⟨fun i => Nat.cast_nonneg _,fun i hi => ?_,fun i hi => ?_⟩
  · exact Nat.cast_le.mpr (ht i hi).1
  have hh := (ht i hi).2.1
  rw [Nat.zero_add] at hh
  unfold ordinateRow axis
  exact_mod_cast hh

end Wits.Gaussian.Local.Route
