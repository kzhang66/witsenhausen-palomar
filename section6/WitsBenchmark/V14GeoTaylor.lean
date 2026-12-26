/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoConvex_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}

def series (f : ℕ → ℝ → ℝ) (n i : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.range n, f (i+k) 0 * x^k / k.factorial

def error (f : ℕ → ℝ → ℝ) (n i : ℕ) (x : ℝ) := f i x - series f n i x

def limitTerm (c : ℝ) (n : ℕ) (x : ℝ) := c*x^n/n.factorial

theorem term_d (c : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (limitTerm c (n+1)) (limitTerm c n x) x := by
  unfold limitTerm
  convert (((hasDerivAt_id' x).pow (n+1)).const_mul c).div_const ((n+1).factorial:ℝ) using 1
  rw [Nat.factorial_succ]
  simp only [Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_one]
  have h : 0 < (n:ℝ)+1 := by positivity
  field_simp

theorem series_d (f : ℕ → ℝ → ℝ) (n i : ℕ) (x : ℝ) :
    HasDerivAt (series f (n+1) i) (series f n (i+1) x) x := by
  have hh := HasDerivAt.fun_sum (u:=Finset.range n)
    (A:=fun k => limitTerm (f (i+1+k) 0) (k+1))
    (fun k _ => term_d (f (i+1+k) 0) k x)
  have hf : series f (n+1) i = fun y => (∑ k ∈ Finset.range n, limitTerm (f (i+1+k) 0) (k+1) y) + f i 0 := by
    funext y
    rw [series,Finset.sum_range_succ']
    simp only [Nat.add_zero,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [limitTerm,show i+(j+1)=i+1+j by omega]
  rw [hf]
  exact hh.add_const (f i 0)

theorem difference_up {F G : ℝ → ℝ} (hf : ∀ t, HasDerivAt F (G t) t)
    (hx : 0 ≤ x) (h0 : F 0 = 0) (hg : ∀ t ∈ Icc 0 x, 0 ≤ G t) :
    0 ≤ F x := by
  have hm : MonotoneOn F (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hf t).deriv]
    exact hg t (interior_subset ht)
  exact h0 ▸ hm ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx

theorem error_zero (f : ℕ → ℝ → ℝ) (n i : ℕ) : error f (n+1) i 0 = 0 := by
  rw [error,series,Finset.sum_range_succ']
  simp

theorem remainder_bounds (f : ℕ → ℝ → ℝ)
    (hd : ∀ i x, HasDerivAt (f i) (f (i+1) x) x)
    {L U A : ℝ} (hb : ∀ i x, x ∈ Icc (0:ℝ) A → f i x ∈ Icc L U)
    (n i : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) A) :
    error f n i x ∈ Icc (limitTerm L n x) (limitTerm U n x) := by
  induction n generalizing i x with
  | zero => simpa [error,series,limitTerm] using hb i x hx
  | succ n ih =>
    have he (t : ℝ) : HasDerivAt (error f (n+1) i) (error f n (i+1) t) t :=
      (hd i t).sub (series_d f n i t)
    constructor
    · apply sub_nonneg.mp
      apply difference_up (fun t => (he t).sub (term_d L n t)) hx.1
      · simp [error_zero,limitTerm]
      intro t ht
      exact sub_nonneg.mpr (ih (i+1) ⟨ht.1,ht.2.trans hx.2⟩).1
    apply sub_nonneg.mp
    apply difference_up (fun t => (term_d U n t).sub (he t)) hx.1
    · simp [error_zero,limitTerm]
    intro t ht
    exact sub_nonneg.mpr (ih (i+1) ⟨ht.1,ht.2.trans hx.2⟩).2

end Wits.Gaussian.V14.Geo
