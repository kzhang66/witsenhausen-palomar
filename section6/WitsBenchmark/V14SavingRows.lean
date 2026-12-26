/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInStop
public import WitsBenchmark.V13ActTriangle_T_M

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

def C (f : ℝ → ℝ) (r u e : ℝ) := f (u+e)-f u+0.04*e*(2*(u-r)+e)
def A (f T : ℝ → ℝ) (r u s : ℝ) :=
  f u+0.04*(u-r-s)^2-Wits.row 0.04 f (r+s) (T (r+s))

theorem C_sign (hu : Wits.Opt 0.04 f r u) (e : ℝ) : 0 ≤ C f r u e := by
  have h := hu (u+e)
  unfold Wits.row at h
  unfold C
  linarith only [h]

theorem lower (ht : ∀ x, Wits.Opt 0.04 f x (T x)) (e : ℝ) :
    0.08*s*e-C f r u e ≤ A f T r u s := by
  have h := ht (r+s) (u+e)
  unfold Wits.row at h
  unfold C A Wits.row
  linarith only [h]

theorem origin (ht : ∀ x, Wits.Opt 0.04 f x (T x)) (hu : Wits.Opt 0.04 f r u) :
    A f T r u 0 = 0 := by
  have hh := (ht r u).antisymm (hu (T r))
  unfold A
  rw [add_zero,sub_zero,hh,Wits.row]
  ring

theorem nonnegative (ht : ∀ x, Wits.Opt 0.04 f x (T x)) (r u s : ℝ) :
    0 ≤ A f T r u s := by simpa [C] using lower (r:=r) (u:=u) (s:=s) ht 0

theorem realization (ht : ∀ x, Wits.Opt 0.04 f x (T x)) (hu : Wits.Opt 0.04 f r u)
    (hs : 0 ≤ s) :
    ∃ e : ℝ, 0 ≤ e ∧ A f T r u s = 0.08*s*e-C f r u e := by
  rcases eq_or_lt_of_le hs with h|h
  · subst s
    exact ⟨0,le_rfl,by rw [origin ht hu];simp [C]⟩
  have hh := Wits.ordered (by norm_num) (lt_add_of_pos_right r h) hu (ht _)
  refine ⟨_,sub_nonneg.mpr hh,?_⟩
  unfold A C Wits.row
  rw [add_sub_cancel]
  ring

theorem supremum (ht : ∀ x, Wits.Opt 0.04 f x (T x)) (hu : Wits.Opt 0.04 f r u)
    (hs : 0 ≤ s) :
    A f T r u s = sSup ((fun e => 0.08*s*e-C f r u e) '' Ici 0) := by
  obtain ⟨e,he,hh⟩ := realization ht hu hs
  have hmax : IsGreatest ((fun e => 0.08*s*e-C f r u e) '' Ici 0) (A f T r u s) :=
    ⟨⟨e,he,hh.symm⟩,by rintro _ ⟨i,_,rfl⟩; exact lower ht i⟩
  exact hmax.csSup_eq.symm

theorem increasing (ht : ∀ x, Wits.Opt 0.04 f x (T x)) (hu : Wits.Opt 0.04 f r u) :
    MonotoneOn (A f T r u) (Ici 0) := by
  intro s hs t _ hst
  obtain ⟨e,he,hh⟩ := realization ht hu hs
  rw [hh]
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hst (by norm_num : (0:ℝ) ≤ 0.08)) he) le_rfl) (lower ht e)

theorem convex (ht : ∀ x, Wits.Opt 0.04 f x (T x)) (hu : Wits.Opt 0.04 f r u) :
    ConvexOn ℝ (Ici 0) (A f T r u) := by
  refine ⟨convex_Ici 0,?_⟩
  intro s hs t ht' a b ha hb hab
  simp only [smul_eq_mul]
  have hn : 0 ≤ a*s+b*t := add_nonneg (mul_nonneg ha hs) (mul_nonneg hb ht')
  obtain ⟨e,_,he⟩ := realization ht hu hn
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (lower (s:=s) (r:=r) (u:=u) ht e) ha,
    mul_le_mul_of_nonneg_left (lower (s:=t) (r:=r) (u:=u) ht e) hb,
    congrArg (fun x => x*C f r u e) hab]

end Wits.Gaussian.V14.Saving
