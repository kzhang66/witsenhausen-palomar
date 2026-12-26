/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17SrcBase
public import WitsBenchmark.E17SrcData

@[expose] public section

/-! The kernel checks the 18,561 steps of the source table. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Src
set_option autoImplicit false
set_option maxRecDepth 100000

/-- `n` steps from entry `k` on. -/
def runs : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,k => stepOK (wt k) (jt k) (wt (k+1)) (jt (k+1)) k && runs n (k+1)
/-- `m` blocks of 128 steps from entry `k` on. -/
def blocks : ℕ → ℕ → Bool
  | 0,_ => true
  | m+1,k => runs 128 k && blocks m (k+128)

theorem runs_ok : ∀ (n k : ℕ), runs n k = true → ∀ i, k ≤ i → i < k+n →
    stepOK (wt i) (jt i) (wt (i+1)) (jt (i+1)) i = true
  | 0,k,_,i,h₁,h₂ => absurd h₂ (by omega)
  | n+1,k,h,i,h₁,h₂ => by
    simp only [runs,Bool.and_eq_true] at h
    rcases h₁.eq_or_lt with rfl|h₃
    · exact h.1
    exact runs_ok n (k+1) h.2 i h₃ (by omega)
theorem blocks_ok : ∀ (m k : ℕ), blocks m k = true → ∀ i, k ≤ i → i < k+128*m →
    stepOK (wt i) (jt i) (wt (i+1)) (jt (i+1)) i = true
  | 0,k,_,i,h₁,h₂ => absurd h₂ (by omega)
  | m+1,k,h,i,h₁,h₂ => by
    simp only [blocks,Bool.and_eq_true] at h
    rcases lt_or_ge i (k+128) with h₃|h₃
    · exact runs_ok 128 k h.1 i h₁ h₃
    exact blocks_ok m (k+128) h.2 i h₃ (by omega)

theorem b₀ : blocks 48 0 = true := by decide +kernel
theorem b₁ : blocks 48 6144 = true := by decide +kernel
theorem b₂ : blocks 49 12288 = true := by decide +kernel
theorem b₃ : runs 1 18560 = true := by decide +kernel

theorem table_ok : Steps wt jt where
  w₀ := by decide +kernel
  j₀ := by decide +kernel
  step k hk := by
    rcases lt_or_ge k 6144 with h|h
    · exact blocks_ok _ _ b₀ k (Nat.zero_le _) (by omega)
    rcases lt_or_ge k 12288 with h'|h'
    · exact blocks_ok _ _ b₁ k h (by omega)
    rcases lt_or_ge k 18560 with h''|h''
    · exact blocks_ok _ _ b₂ k h' (by omega)
    exact runs_ok _ _ b₃ k h'' (by omega)

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Src
end
