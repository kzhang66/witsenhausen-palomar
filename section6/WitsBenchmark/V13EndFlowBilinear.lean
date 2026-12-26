/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowTestRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

def atCut (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (θ : ℝ) (k : Fin n) :=
  f (left (C k.succ) θ)*(C k.succ).vl

def trial (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K θ a : ℝ) :=
  2*pairing C f θ (fieldQ C) (Gfield C f K a) +
    ∑ k : Fin n, atCut C f θ k * jump C f K a k

def gram (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K θ a : ℝ) :=
  pairing C f θ (fieldQ C) (gfield C f K a) +
    ∑ k : Fin n, atCut C f θ k * bCut C f K a k

theorem derivative_trial (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K θ : ℝ) :
    HasDerivAt (trial C f K θ) (2*gram C f K θ t) t := by
  have hd := (field_test h hf hp hs hc K θ (u:=fieldQ C)
    (fun _ => continuous_const)).const_mul 2
  have he := HasDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun k a => atCut C f θ k * jump C f K a k)
    (fun k _ => (jump_rate h hf hp hs hc K k).const_mul (atCut C f θ k))
  refine HasDerivAt.congr_deriv (f:=trial C f K θ) (hd.add he) ?_
  simp only [gram,mul_add,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem diagonal (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (K : ℝ) :
    HasDerivAt (fitted C f K) (trial C f K t t) t := by
  rw [trial,pairing,Finset.mul_sum]
  convert cut_variation h hf hp hs K using 1
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    unfold withinCell Gfield fieldQ
    ring

theorem slope_gives_increment {F G : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hd : ∀ r ∈ Icc a b, HasDerivAt F (G r) r)
    (hl : ∀ r ∈ Icc a b, m ≤ G r) :
    F a + m*(b-a) ≤ F b := by
  rcases hab.eq_or_lt with h|h
  · simp [h]
  have hc : ContinuousOn F (Icc a b) := fun r hr => (hd r hr).continuousAt.continuousWithinAt
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope F G h hc
    (fun r hr => hd r (Ioo_subset_Icc_self hr))
  have hh := hl r (Ioo_subset_Icc_self hr)
  rw [he,le_div_iff₀ (sub_pos.mpr h)] at hh
  linarith

theorem lift {L H : ℝ → ℝ} {B e : ℝ}
    (hd : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt L (H r) r)
    (h : ∀ r ∈ Icc (0:ℝ) 1, 2*B*r - e ≤ H r) :
    B-e ≤ L 1-L 0 := by
  have hu (r) (hr : r ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun x => L x-B*x^2) (H r-2*B*r) r := by
    convert (hd r hr).sub (((hasDerivAt_id' r).pow 2).const_mul B) using 1
    ring
  have he := slope_gives_increment zero_le_one hu (m:=-e)
    (fun r hr => by linarith [h r hr])
  norm_num at he
  linarith

end Wits.Gaussian.V13.Flow
