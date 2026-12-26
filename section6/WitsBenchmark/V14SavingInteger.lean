/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingKnot

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

variable {i j k i' j' m n L H : ℕ} {B : ℕ → ℤ}

def score (B : ℕ → ℤ) (i j : ℕ) : ℤ := (j+1:ℤ)*i*40000-B j

theorem scale_score (B : ℕ → ℤ) (i j : ℕ) :
    (score B i j:ℝ)/10^9 = 0.08*knot i*step (j+1)-(B j:ℝ)/10^9 := by
  unfold score knot step
  push_cast
  ring

theorem below53 (hi : i ≤ 320) (hj : j < 800) (h : 0 ≤ B j) (h' : B j < 10^12) :
    |score B i j| < 2^53 := by
  have h₁ : (j+1:ℤ)*i ≤ 800*320 :=
    mul_le_mul (by omega) (by omega) (by omega) (by norm_num)
  have h₂ : 0 ≤ (j+1:ℤ)*i := by positivity
  rw [abs_lt,score]
  omega

def Best (B : ℕ → ℤ) (i j L H : ℕ) : Prop :=
  L ≤ j ∧ j ≤ H ∧ ∀ k, L ≤ k → k ≤ H → score B i k ≤ score B i j

def Leftmost (B : ℕ → ℤ) (i j L H : ℕ) : Prop :=
  Best B i j L H ∧ ∀ k, L ≤ k → k < j → score B i k < score B i j

def scan (B : ℕ → ℤ) (i L : ℕ) : ℕ → ℕ
  | 0 => L
  | n+1 =>
    let j := scan B i L n
    if score B i j < score B i (L+n+1) then L+n+1 else j

theorem scanning (B : ℕ → ℤ) (i L : ℕ) (n : ℕ) :
    Leftmost B i (scan B i L n) L (L+n) := by
  induction n with
  | zero =>
    rw [scan,add_zero]
    exact ⟨⟨le_rfl,le_rfl,by intro k h h';rw [le_antisymm h' h]⟩,by intros;omega⟩
  | succ n ih =>
    obtain ⟨⟨hl,hu,hmax⟩,ht⟩ := ih
    rw [scan]
    split_ifs with h
    · refine ⟨⟨by omega,by omega,?_⟩,?_⟩
      · intro k hk hk'
        by_cases he : k = L+n+1
        · rw [he]
        exact (hmax k hk (by omega)).trans h.le
      · exact fun k hk hk' => (hmax k hk (by omega)).trans_lt h
    refine ⟨⟨hl,by omega,?_⟩,ht⟩
    intro k hk hk'
    by_cases he : k = L+n+1
    · rw [he];exact le_of_not_gt h
    exact hmax k hk (by omega)

theorem increasing_index (hi : i < i') (hj : Best B i j L H) (hj' : Best B i' j' L H) :
    j ≤ j' := by
  by_contra! hh
  have h₁ := hj.2.2 j' hj'.1 hj'.2.1
  have h₂ := hj'.2.2 j hj.1 hj.2.1
  unfold score at h₁ h₂
  have hp := mul_pos (show 0 < (j:ℤ)-j' by omega) (show 0 < (i':ℤ)-i by omega)
  linarith only [h₁,h₂,hp]

theorem left_unique (hj : Leftmost B i j L H) (hj' : Leftmost B i j' L H) : j=j' := by
  rcases lt_trichotomy j j' with h|h|h
  · exact False.elim ((not_lt_of_ge (hj.1.2.2 _ hj'.1.1 hj'.1.2.1)) (hj'.2 _ hj.1.1 h))
  · exact h
  exact False.elim ((not_lt_of_ge (hj'.1.2.2 _ hj.1.1 hj.1.2.1)) (hj.2 _ hj'.1.1 h))

end Wits.Gaussian.V14.Saving
