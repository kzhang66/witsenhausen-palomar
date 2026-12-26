/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracTraceBox

@[expose] public section

/-! ### PracBoundReal -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

theorem exp_product_min (x : ℝ) : -0.37 ≤ x*exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x-1)) (Real.exp_pos x).le
  rw [← Real.exp_add,show -x-1+x = -1 by ring,Real.exp_neg] at h
  have h1 : (exp 1)⁻¹ ≤ 0.37 := by
    rw [inv_eq_one_div,div_le_iff₀ (Real.exp_pos 1)]
    linarith only [Real.exp_one_gt_d9]
  linarith only [h,h1]

theorem offset_safe (hd : 0 < d) (hm : μ ∈ Icc (0:ℝ) 1) (ht : θ ∈ Icc (0:ℝ) 1)
    (he : exp (d^2/2) ≤ H) (h1 : 0 ≤ ℓ-θ*d-c)
    (h2 : 0.37*(μ*H-θ) ≤ d*(ℓ-θ*d-c)) (z : ℝ) :
    c ≤ shiftDen d μ ((1-μ)/d) ℓ θ z := by
  let y := z-d
  let A := exp (d^2/2)
  have hf : 1 ≤ A := Real.one_le_exp (by positivity)
  have hk : d*((1-μ)/d) = 1-μ := by field_simp
  have hw : likelihood d z = A*exp (d*y) := by
    unfold likelihood A y
    rw [← Real.exp_add]
    ring_nf
  have hs : shiftDen d μ ((1-μ)/d) ℓ θ z =
      (ℓ-θ*d)+((1-μ)/d)*likelihood d z+y*(μ*likelihood d z-θ) := by
    unfold shiftDen y
    ring
  rw [hs]
  have h3 : 0 ≤ (1-μ)/d := div_nonneg (sub_nonneg.mpr hm.2) hd.le
  have h4 : 0 ≤ μ := hm.1
  generalize hk' : (1-μ)/d = k at hk h3 ⊢
  rcases le_total 0 y with hy|hy
  · have h5 : 1+d*y ≤ likelihood d z := by
      rw [hw]
      rw [add_comm 1]
      exact (Real.add_one_le_exp (d*y)).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le hf)
    have h6 : 0 ≤ k + μ*y := add_nonneg h3 (mul_nonneg h4 hy)
    linarith only [h1,h3,mul_le_mul_of_nonneg_left ht.2 hy,
      mul_le_mul_of_nonneg_left h5 h6,congrArg (fun w => w*y) hk,
      mul_nonneg (mul_nonneg h4 hd.le) (sq_nonneg y)]
  have h5 : exp (d*y) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hd.le hy)
  have h6 : 0 ≤ k*likelihood d z :=
    mul_nonneg h3 (by unfold likelihood;positivity)
  have h7 : y*(μ*A-θ)*exp (d*y) ≤ y*(μ*likelihood d z-θ) := by
    rw [hw]
    linarith only [mul_le_mul_of_nonpos_left h5 (mul_nonpos_of_nonpos_of_nonneg hy ht.1)]
  rcases le_total (μ*A) θ with ht'|ht'
  · have h8 := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hy (sub_nonpos.mpr ht')) (Real.exp_pos (d*y)).le
    linarith only [h1,h6,h7,h8]
  have h8 := mul_le_mul_of_nonneg_left (exp_product_min (d*y)) (sub_nonneg.mpr ht')
  apply le_of_mul_le_mul_left _ hd
  change A ≤ H at he
  have h9 : -0.37*(μ*H-θ) ≤ d*(y*(μ*likelihood d z-θ)) := by
    calc
      _ ≤ (μ*A-θ)*(-0.37) := by linarith only [mul_le_mul_of_nonneg_left he h4]
      _ ≤ _ := h8
      _ = d*(y*(μ*A-θ)*exp (d*y)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 hd.le
  rw [neg_mul] at h9
  have he10 := (neg_le_neg h2).trans h9
  calc
    d*c = d*(ℓ-θ*d) + -(d*(ℓ-θ*d-c)) := by ring
    _ ≤ d*((ℓ-θ*d)+k*likelihood d z) + d*(y*(μ*likelihood d z-θ)) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h6) hd.le) he10
    _ = _ := by rw [mul_add d (ℓ-θ*d+k*likelihood d z)]

end Wits.Gaussian.Local.Low
end
end

/-! ### PracTraceWitness -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

open Trace
theorem departure_signals (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hcut : FirstDeparture (R (p.fit T)) a L q) :
    let r := a+q
    Opt 0.04 (R (p.fit T)) r (leftSignal T r) ∧ Opt 0.04 (R (p.fit T)) r (T r) ∧
    leftSignal T r-a < 0.90 ∧ 2.55 < T r-a ∧ 1.65 < T r-leftSignal T r := by
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  have hm := mono_choice (by norm_num : (0:ℝ) < 0.04) ho
  obtain ⟨u,w,hu,hw,h1,h2⟩ := hcut.2.1
  have hl : Opt 0.04 (R (p.fit T)) (a+q) (leftSignal T (a+q)) :=
    closed_choice (actual ht).diff.continuous (tendsto_id.mono_left nhdsWithin_le_nhds)
      (hm.tendsto_nhdsLT (a+q)) (.of_forall ho)
  have h3 : leftSignal T (a+q) ≤ u := by
    apply csSup_le (nonempty_Iio.image T)
    rintro _ ⟨y,hy,rfl⟩
    exact ordered (by norm_num) hy (ho _) hu
  have h4 : w ≤ T (a+q) := by
    apply ge_of_tendsto (ht.2.2 (a+q))
    filter_upwards [self_mem_nhdsWithin] with y hy using ordered (by norm_num) hy hw (ho _)
  refine ⟨hl,ho _,?_,?_,?_⟩ <;> linarith only [h1,h2,h3,h4]

theorem departure_bill (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hnear : NearConclusion (R (p.fit T)) a L)
    (hcut : FirstDeparture (R (p.fit T)) a L q) :
    ∀ y ∈ Icc 0 q, ∀ v, Opt 0.04 (R (p.fit T)) (a+y) v →
      R (p.fit T) a+0.032*y^2 ≤ row 0.04 (R (p.fit T)) (a+y) v := by
  intro y hy v hv
  apply near_price _ hy.1 (basic_center ht ha) hv
  intro x hx
  have hh : x ∈ Icc 0 L := ⟨hx.1,hx.2.trans (hy.2.trans hcut.1.2)⟩
  have h0 : ∃ u, Opt 0.04 (R (p.fit T)) (a+x) u ∧ u-a < 0.90 := by
    rcases (hx.2.trans hy.2).eq_or_lt with he|he
    · subst x
      obtain ⟨u,_,hu,_,h1,_⟩ := hcut.2.1
      exact ⟨u,hu,h1⟩
    obtain ⟨u,hu,_⟩ := last_exists (by norm_num : (0:ℝ)<0.04)
      (actual ht).diff.continuous (R_nn _) (a+x)
    exact ⟨u,hu,hcut.2.2.1 x ⟨hx.1,he⟩ u hu⟩
  obtain ⟨u,hu,h1⟩ := h0
  exact ⟨u,hu,(hnear.2.1 x hh u hu h1).1⟩

end Wits.Gaussian.Local.Low
end
end
