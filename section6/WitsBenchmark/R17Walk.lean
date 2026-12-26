/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EB_M
public import WitsBenchmark.E17RiskCol_T

@[expose] public section

/-! E.17, risk tables by an analytic mesh: one pass over the tree of a price table for a window of columns. -/
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option autoImplicit false

/-- The test of one absent column inside the window. -/
def tn (lo hi : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) (K : ℕ) : Bool :=
  Bool.rec (Bool.rec (f K 1 0 0) true (Nat.ble hi K)) true (Nat.ble (Nat.succ K) lo)
/-- `f K s m N` at every leaf `K` with `lo ≤ K < hi`; an absent column counts as an empty leaf. -/
def tw (lo hi : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) (t : RT) : ℕ → ℕ → Bool :=
  RT.rec (motive := fun _ => ℕ → ℕ → Bool) (fun a b => allB (Nat.sub b a) fun j => tn lo hi f (Nat.add a j)) (fun s m N a _ => f a s m N)
    (fun p _ _ l r a b => Bool.rec false (Bool.rec (r p b) true (Nat.ble hi p)) (Bool.rec (l a p) true (Nat.ble p lo))) t
/-- Leaves stand for one column. -/
def sgl (t : RT) : ℕ → ℕ → Bool := RT.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true) (fun _ _ _ a b => Nat.ble b (Nat.succ a))
    (fun p _ _ l r a b => also (l a p) (r p b)) t

theorem tw_ok {lo hi : ℕ} {f : ℕ → ℕ → ℕ → ℕ → Bool} (g : ℕ → ℕ → ℕ → ℕ → ℕ) (i : ℕ) {P : ℕ → ℕ → Prop} (g₀ : g 1 0 0 i = 0)
    (hf : ∀ K s m N, lo ≤ K → K < hi → f K s m N = true → P K (g s m N i)) : ∀ {t : RT} {a b : ℕ}, sgl t a b = true → tw lo hi f t a b = true →
    ∀ K, a ≤ K → K < b → lo ≤ K → K < hi → P K (t.at g K i)
  | .nil,a,b,_,h,K,h₁,h₂,h₃,h₄ => by
    have k := allB_ok (show allB (Nat.sub b a) (fun j => tn lo hi f (Nat.add a j)) = true from h) (K-a) (by rw [Nat.sub_eq];omega)
    rw [show Nat.add a (K-a) = K from Nat.add_sub_cancel' h₁] at k
    unfold tn at k
    rcases c₁ : Nat.ble (Nat.succ K) lo with _|_
    · rcases c₂ : Nat.ble hi K with _|_
      · rw [c₁,c₂] at k
        have := hf K 1 0 0 h₃ h₄ k
        rw [g₀] at this
        exact this
      exact absurd (le_of_ble c₂) (by omega)
    exact absurd (le_of_ble c₁) (by omega)
  | .leaf s m N,a,b,hs,h,K,h₁,h₂,h₃,h₄ => by
    have hs := le_of_ble hs
    obtain rfl : K = a := by omega
    exact hf K s m N h₃ h₄ h
  | .node p l r,a,b,hs,h,K,h₁,h₂,h₃,h₄ => by
    obtain ⟨s₁,s₂⟩ := also_true hs
    have h' : (Bool.rec false (Bool.rec (tw lo hi f r p b) true (Nat.ble hi p)) (Bool.rec (tw lo hi f l a p) true (Nat.ble p lo)) : Bool) = true := h
    have e : (RT.node p l r).at g K i = cond (Nat.ble p K) (r.at g K i) (l.at g K i) := rfl
    rw [e]
    rcases c₁ : (Bool.rec (tw lo hi f l a p) true (Nat.ble p lo) : Bool) with _|_
    · rw [c₁] at h';exact absurd h' (by simp)
    rw [c₁] at h'
    rcases hp : Nat.ble p K with _|_
    · have hp := not_ble hp
      rw [Bool.cond_false]
      have hp' : K < p := by
        rcases Nat.lt_or_eq_of_le hp with k|k
        · exact k
        exfalso
        rename_i q
        rw [k,Nat.ble_eq_true_of_le le_rfl] at q
        exact absurd q (by simp)
      rcases c₂ : Nat.ble p lo with _|_
      · rw [c₂] at c₁
        exact tw_ok g i g₀ hf s₁ c₁ K h₁ hp' h₃ h₄
      exact absurd (le_of_ble c₂) (by omega)
    rw [Bool.cond_true]
    have hp := le_of_ble hp
    rcases c₂ : Nat.ble hi p with _|_
    · rw [c₂] at h'
      exact tw_ok g i g₀ hf s₂ h' K hp h₂ h₃ h₄
    exact absurd (le_of_ble c₂) (by omega)
theorem hi0 {i : ℕ} (hi : 1 ≤ i) : leafHi 1 0 0 i = 0 := by
  unfold leafHi
  rw [Nat.ble_eq_true_of_le hi]
  change Nat.land (Nat.shiftRight 0 _) _ = 0
  rw [show ∀ x, Nat.shiftRight 0 x = 0 from Nat.zero_shiftRight]
  exact Nat.zero_and _
theorem lo0 {i : ℕ} (hi : 1 ≤ i) : leafLo 1 0 0 i = 0 := by
  unfold leafLo
  rcases h : Nat.ble i 0 with _|_
  · rfl
  exact absurd (le_of_ble h) (by omega)

/-- One of four numbers. -/
def px (a b c d K : ℕ) : ℕ := Bool.rec (Bool.rec (Bool.rec d c (Nat.beq (Nat.land K 3) 2)) b (Nat.beq (Nat.land K 3) 1)) a (Nat.beq (Nat.land K 3) 0)
theorem px_eq (X : ℕ → ℕ) (K : ℕ) : px (X 0) (X 1) (X 2) (X 3) K = X (K%4) := by
  have e : Nat.land K 3 = K%4 := by
    rw [show Nat.land K 3 = K &&& (2^2-1) from rfl,Nat.and_two_pow_sub_one_eq_mod]
  unfold px
  rw [e]
  have : K%4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize K%4 = r at *
  interval_cases r <;> rfl
theorem shr2 (K : ℕ) : Nat.shiftRight K 2 = K/4 := by
  rw [show Nat.shiftRight K 2 = K/2^2 from Nat.shiftRight_eq_div_pow _ _]
  norm_num

end Wits.Gaussian.V14.R17
end
