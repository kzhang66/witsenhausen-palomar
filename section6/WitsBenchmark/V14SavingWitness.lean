/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingGrid
public import WitsBenchmark.V14Propagate_T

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

def WCell (g V l t : ℝ) (i : ℕ) (w : ℝ) : Prop :=
  (ratio t (node (i+1)) < l ∧ quadraticBill l (ratio t (node (i+1))) t ≤ w) ∨
  ∃ (j : Fin 445) (k : Fin 109), V < traceSum g (weightAt j) k ∧ zTrial k ≤ node i ∧
    linearBill (g*weightAt j*exp (-g*(node i-zTrial k))) g l (ratio t (node (i+1))) t ≤ w

theorem local_charge {i : ℕ} (hT : Trace.pair p T)
    (ho : Wits.Opt (p.k^2) (R (p.fit T)) r u) (hg : 0 < g)
    (hgap : g ≤ u-leftSignal T r) (hv : R (p.fit T) u ≤ V) (ht : 0 ≤ t)
    (h : WCell g V l t i w) :
    bill (Trace.U p.source (Iic r) T u (node i)) g l (ratio t (node (i+1))) t ≤ w := by
  rcases h with ⟨hb,hh⟩|⟨j,k,hj,hk,hw⟩
  · rw [bill,if_pos hb]
    exact (min_le_right _ _).trans hh
  have h₁ := propagate_right hT ho hg hgap j k hv hj hk
  have h₂ := (U_anti (p:=p) hT.1.sig (switch_order hT ho hgap).1 hg).1 (node i)
  exact (bill_linear _ _ _ _ _).trans ((linear_mono h₂.le h₁.le
    (show 0 < ratio t (node (i+1)) from Real.exp_pos _) le_rfl hg ht l).trans hw)

theorem must_propagate (hT : Trace.pair p T) (ho : Wits.Opt (p.k^2) (R (p.fit T)) r u)
    (hg : 3.5 ≤ g) (hg' : g ≤ 10.4) (hgap : g ≤ u-leftSignal T r) (hv : R (p.fit T) u ≤ V)
    (ht : 0 < t) (ht' : t ≤ 1) (hl₁ : l ≤ 1) (h : WCell g V l t 1999 w) :
    Trace.U p.source (Iic r) T u 5 ≤ 10.4*3.01*exp (-3.5*5.8) := by
  rcases h with ⟨hb,_⟩|⟨j,k,hj,_,_⟩
  · rw [show node (1999+1) = 5 by norm_num [node],ratio] at hb
    have he := Real.one_le_exp_iff.mpr (show 0 ≤ t*5-t^2/2 by nlinarith)
    exact False.elim ((not_lt.mpr (hl₁.trans he)) hb)
  obtain ⟨ha,ha'⟩ := weight_domain j
  have hz := (z_bounds k).1.2
  have hh := propagate_right hT ho (by linarith) hgap j k hv hj
    (by linarith only [hz] : zTrial k ≤ 5)
  exact last_trial (f:=Trace.U p.source (Iic r) T u) hg hg' ha ha'.le hz hh.le

def upperMass (P W : ℕ → ℝ) := ∑ i ∈ Finset.range 2000, (1/200:ℝ)*(P i*W i)

theorem finite_price (hT : Trace.pair p T)
    (ho : Wits.Opt (p.k^2) (R (p.fit T)) r u) (hg : 0 < g)
    (hgap : g ≤ u-leftSignal T r) (hv : R (p.fit T) u ≤ V) (ht : 0 ≤ t)
    {P W : ℕ → ℝ}
    (hP : ∀ i < 2000, ∀ z ∈ Ioc (node i) (node (i+1)), φ 0 z ≤ P i)
    (hW : ∀ i < 2000, WCell g V l t i (W i)) :
    Wsum g l t P (fun i => Trace.U p.source (Iic r) T u (node i)) ≤ upperMass P W := by
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hh := Finset.mem_range.mp hi
  have hp : 0 ≤ P i := (phi_pos 0 _).le.trans (hP i hh (node (i+1))
    ⟨by linarith only [(span i).2],le_rfl⟩)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (local_charge hT ho hg hgap hv ht (hW i hh)) hp) (by norm_num)

end Wits.Gaussian.V14.Saving
