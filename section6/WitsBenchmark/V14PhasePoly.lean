/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseMass

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

def ct (x d : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => x
  | k+2 => 2*x*ct x d (k+1) - d^2*ct x d k

def cd (x d : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => d
  | k+2 => 2*d*ct x d (k+1) + 2*x*cd x d (k+1) - d^2*cd x d k

theorem ct_eq (x d : ℤ) (h : 0 < d) (n : ℕ) :
    (ct x d n:ℝ) = cheb n (x/(d:ℝ))*(d:ℝ)^n := by
  have hp : (d:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast h)
  induction n using Nat.twoStepInduction with
  | zero => simp [ct,cheb]
  | one => simp [ct,cheb,hp]
  | more n h₀ h₁ =>
    rw [ct,cheb]
    push_cast
    rw [h₁,h₀]
    field_simp
    ring

theorem cd_eq (x d : ℤ) (h : 0 < d) (n : ℕ) :
    (cd x d n:ℂ) = Ddisk n (↑(x/(d:ℝ))) * ((d:ℝ):ℂ)^n := by
  have hp : ((d:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (by exact_mod_cast h))
  induction n using Nat.twoStepInduction with
  | zero => simp [cd,Ddisk]
  | one => simp [cd,Ddisk]
  | more n h₀ h₁ =>
    have hh := congrArg Complex.ofReal (ct_eq x d h (n+1))
    rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_intCast,← Treal] at hh
    rw [cd,Ddisk]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_pow]
    rw [hh,h₁,h₀]
    rw [Complex.ofReal_div,Complex.ofReal_intCast]
    simp only [Complex.ofReal_intCast] at hp ⊢
    field_simp
    ring

def τ7 (n : Fin 7) := sweep (sample7 n)
def ax7 (n : Fin 7) : ℤ := 7*((n.val:ℤ)-3)
def den7 : ℤ := 2400000
def scale7 : ℤ := den7^4*arcScale
theorem den7_pos : 0 < den7 := by decide +kernel
theorem scale7_pos : 0 < scale7 := by decide +kernel

theorem index7 (n : Fin 7) : phaseVar (τ7 n) = (ax7 n:ℝ)/den7 := by
  simp only [phaseVar,τ7,sweep,sample7,den7,ax7]
  push_cast
  ring

theorem within7 (n : Fin 7) : |τ7 n-pinned| ≤ 0.004 := by
  refine (sweep_range (r := sample7 n) ?_).trans (by norm_num)
  fin_cases n <;> norm_num [sample7,abs_le]

theorem high_zero : ∀ i : Fin 157, ∀ k : Fin 21, 5 ≤ k.val →
    atIndex (arcColumns i) k.val = 0 := by decide +kernel

theorem take5 {α : Type} [CommRing α] (i : Fin 157) (g : ℕ → α) :
    ∑ k ∈ Finset.range 21, (atIndex (arcColumns i) k:α) * g k =
    ∑ k ∈ Finset.range 5, (atIndex (arcColumns i) k:α) * g k := by
  symm
  refine Finset.sum_subset (Finset.range_mono (by decide : 5 ≤ 21)) ?_
  intro k hk hn
  have hz := high_zero i ⟨k,Finset.mem_range.mp hk⟩
    (le_of_not_gt (mt Finset.mem_range.mpr hn))
  simp only [hz,Int.cast_zero,zero_mul]

end Wits.Gaussian.V14.Phase
