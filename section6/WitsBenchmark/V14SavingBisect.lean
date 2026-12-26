/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingInteger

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

variable {i j k i' j' n L H : ℕ} {B : ℕ → ℤ}

def pick (B : ℕ → ℤ) (i : ℕ) := scan B i 0 799
theorem global_best (B : ℕ → ℤ) (i : ℕ) : Leftmost B i (pick B i) 0 799 :=
  scanning B i 0 799

theorem pick_order (B : ℕ → ℤ) : Monotone (pick B) := by
  intro x y h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact increasing_index h (global_best B x).1 (global_best B y).1

theorem subset_scan (hj : L ≤ pick B i) (hh : pick B i ≤ H) (hu : H ≤ 799) :
    scan B i L (H-L) = pick B i := by
  have he := scanning B i L (H-L)
  rw [Nat.add_sub_of_le (hj.trans hh)] at he
  exact left_unique he ⟨⟨hj,hh,fun k _ h => (global_best B i).1.2.2 k (Nat.zero_le _) (h.trans hu)⟩,
    fun k _ h => (global_best B i).2 k (Nat.zero_le _) h⟩

/-- The source interval is half-open. The candidate column interval is closed. -/
def bisect (B : ℕ → ℤ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_,_,_ => 0
  | n+1,a,b,l,h,i =>
    let m := (a+b-1)/2
    let j := scan B m l (h-l)
    if i=m then j else if i<m then bisect B n a m l j i else bisect B n (m+1) b j h i

theorem bisection_exact (B : ℕ → ℤ) {a b : ℕ} (hi : a ≤ i) (hi' : i < b)
    (hh : H ≤ 799) (hc : ∀ k, a ≤ k → k < b → L ≤ pick B k ∧ pick B k ≤ H)
    (hn : b-a ≤ n) : bisect B n a b L H i = pick B i := by
  induction n generalizing a b L H with
  | zero => omega
  | succ n ih =>
    let m := (a+b-1)/2
    have ma : a ≤ m := by unfold m;omega
    have mb : m < b := by unfold m;omega
    obtain ⟨h₁,h₂⟩ := hc m ma mb
    rw [bisect]
    rw [subset_scan h₁ h₂ hh]
    split_ifs with h h'
    · exact congrArg (pick B) h.symm
    · refine ih hi h' (h₂.trans hh) ?_ (by omega)
      intro k hk hk'
      exact ⟨(hc k hk (hk'.trans mb)).1,pick_order B hk'.le⟩
    · refine ih (by omega) hi' hh ?_ (by omega)
      intro k hk hk'
      exact ⟨pick_order B (show m ≤ k by omega),(hc k (by omega) hk').2⟩

theorem exact_integer (B : ℕ → ℤ) (hi : i ≤ 320) :
    Leftmost B i (bisect B 321 0 321 0 799 i) 0 799 := by
  have hc (k : ℕ) (_ : 0 ≤ k) (_ : k < 321) :=
    And.intro (global_best B k).1.1 (global_best B k).1.2.1
  rw [bisection_exact B (Nat.zero_le i) (by omega : i < 321) le_rfl hc le_rfl]
  exact global_best B i

end Wits.Gaussian.V14.Saving
