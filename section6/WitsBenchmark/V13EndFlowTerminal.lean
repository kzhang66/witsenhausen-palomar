/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowCauchy

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

theorem rate_cont (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K : ℝ) (i : Fin (n+1)) :
    Continuous (gfield C f K t i) := by
  exact continuous_iff_continuousAt.mpr fun x =>
    ContinuousAt.comp (g:=fun p : ℝ × ℝ => gfield C f K p.1 i p.2)
      (f:=fun y => (t,y)) (g_joint h hf hp hs hc K i x) (by fun_prop)

theorem terminal_norm (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ a ∈ Icc (0:ℝ) 1, ∀ i, left (C i) a < right (C i) a)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (K : ℝ) {A d : ℝ}
    (ha : fieldNorm C f 1 (Gfield C f K 0) ≤ A)
    (hd : ∀ a ∈ Icc (0:ℝ) 1, fieldNorm C f 1 (gfield C f K a) ≤ d) :
    fieldNorm C f 1 (Gfield C f K 1) ≤ A+d := by
  let w := Gfield C f K 1
  let N := fieldNorm C f 1 w
  have hn : 0 ≤ N := Real.sqrt_nonneg _
  have h₀ := hs 0 (left_mem_Icc.mpr zero_le_one)
  have h₁ := hs 1 (right_mem_Icc.mpr zero_le_one)
  have hw : ∀ i, Continuous (w i) := field_cont hf hp h₁ K
  have hi : pairing C f 1 w (Gfield C f K 0) ≤ N*A :=
    (le_abs_self _).trans ((field_cs hf hp h₁ hw (field_cont hf hp h₀ K)).trans
      (mul_le_mul_of_nonneg_left ha hn))
  have hb (a) (ha : a ∈ Icc (0:ℝ) 1) : -(N*d) ≤ -pairing C f 1 w (gfield C f K a) :=
    neg_le_neg ((le_abs_self _).trans ((field_cs hf hp h₁ hw
      (rate_cont h hf hp (hs a ha) hc K)).trans (mul_le_mul_of_nonneg_left (hd a ha) hn)))
  have hh := slope_gives_increment zero_le_one
    (F:=fun a => -pairing C f 1 w (Gfield C f K a))
    (fun a ha => (field_test h hf hp (hs a ha) hc K 1 hw).neg) hb
  have he : N^2 = pairing C f 1 w (Gfield C f K 1) := norm_sq hp h₁ w
  change N ≤ A+d
  rcases hn.eq_or_lt with h'|h'
  · rw [←h']
    exact add_nonneg ((Real.sqrt_nonneg _).trans ha)
      ((Real.sqrt_nonneg _).trans (hd 0 (left_mem_Icc.mpr zero_le_one)))
  exact le_of_mul_le_mul_left (by linarith only [he,hh,hi]) h'

theorem initial_bound (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t)
    (h₀ : ∀ i, left (C i) 0 < right (C i) 0) (K : ℝ) {A R Z : ℝ}
    (ha : fieldNorm C f t (Gfield C f K 0) ≤ A)
    (hq : fieldNorm C f t (fieldQ C) ≤ R)
    (hz : -Z ≤ ∑ k : Fin n, atCut C f t k * jump C f K 0 k) :
    -(2*R*A+Z) ≤ trial C f K t 0 := by
  have hh : |pairing C f t (fieldQ C) (Gfield C f K 0)| ≤ R*A :=
    (field_cs hf hp hs (u:=fieldQ C) (fun _ => continuous_const) (field_cont hf hp h₀ K)).trans
      (mul_le_mul hq ha (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hq))
  unfold trial
  linarith [(abs_le.mp hh).1]

end Wits.Gaussian.V13.Flow
