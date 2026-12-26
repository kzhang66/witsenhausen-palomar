/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeV14ActionTails
public import Wits.RemoteReflect

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Parameters Search Reference
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

def conclusion (T : ℝ → ℝ) : Prop :=
    rms classical.source (firstError T) < 1.29e-4 ∧
    rms Reference.law (secondError T (classical.fit T)) < 1.32e-4 ∧
    rms Reference.law (obsDiff (classical.fit T)) < 1.34e-7 ∧
    classical.cost I94 (classical.fit T)-classical.optimum ≤ 1.79e-14

namespace Orient
open Remote
variable {A h g : ℝ → ℝ}

theorem mirrors (c : ℝ) (ps : List Piece) : flipLaw (Reference.odd c ps) = Reference.odd c ps := by
  funext x
  rcases lt_trichotomy x 0 with h|h|h
  · simp [flipLaw,Reference.odd,h,h.ne,not_lt.mpr h.le,neg_pos.mpr h]
  · simp [h,flipLaw,Reference.odd]
  · simp [flipLaw,Reference.odd,h,h.ne',not_lt.mpr (neg_nonpos.mpr h.le)]

theorem mirror_recv (ha : Measurable A) (he : flipLaw A = A) :
    flipLaw (classical.fit A) = classical.fit A := by
  rw [← reflect_fit classical ha,he]

def both := Prod.map (fun x : ℝ => -x) (fun z : ℝ => -z)

theorem change (F : ℝ × ℝ → ℝ) (hf : Measurable F) :
    (∫ w, F (both w) ∂Reference.law) = ∫ w, F w ∂Reference.law := by
  have h₁ : MeasurePreserving (fun x => -x) classical.source classical.source :=
    ⟨measurable_neg,reflect_map _⟩
  have h₂ : MeasurePreserving (fun z => -z) noise noise := ⟨measurable_neg,reflect_map _⟩
  have h : MeasurePreserving both Reference.law Reference.law := h₁.prod h₂
  have hh := integral_map (μ:=Reference.law) h.measurable.aemeasurable hf.aestronglyMeasurable
  rw [h.map_eq] at hh
  exact hh.symm

theorem norm_first (ha : Measurable A) (he : flipLaw A = A) (ht : Measurable T) :
    rms classical.source (fun x => A x-flipLaw T x) =
      rms classical.source (fun x => A x-T x) := by
  have hh (x : ℝ) : -A (-x) = A x := congrFun he x
  unfold rms
  congr 1
  apply Eq.trans _ (reflect_int _ (show Measurable (fun x => (A x-T x)^2) by fun_prop))
  exact integral_congr_ae (.of_forall fun x => by dsimp only;rw [←hh x,flipLaw];ring)

theorem run_flip (T h : ℝ → ℝ) (w : ℝ × ℝ) :
    executed (flipLaw T) (flipLaw h) w = -executed T h (both w) := by
  simp [executed,flipLaw,both,sub_eq_add_neg,add_comm]

theorem norm_second (ha : Measurable A) (he : flipLaw A = A)
    (hg : Measurable g) (hf : flipLaw g = g) (ht : Measurable T) (hh : Measurable h) :
    rms Reference.law (fun w => executed (flipLaw T) (flipLaw h) w - executed A g w) =
    rms Reference.law (fun w => executed T h w - executed A g w) := by
  have hr (w) := run_flip A g w
  rw [he,hf] at hr
  unfold rms
  congr 1
  apply Eq.trans _ (change (fun w => (executed T h w-executed A g w)^2) (by unfold executed;fun_prop))
  exact integral_congr_ae (.of_forall fun w => by dsimp only;rw [run_flip,hr w];ring)

theorem price (ha : Measurable A) (he : flipLaw A = A) (hh : Measurable h) :
    classical.cost A (flipLaw h) = classical.cost A h := by
  have hr (w) := run_flip A h w
  rw [he] at hr
  have hd (x : ℝ) : -A (-x) = A x := congrFun he x
  unfold Parameters.cost J
  congr 1
  apply Eq.trans _ (change (squareErr A h) (by unfold squareErr;fun_prop))
  apply integral_congr_ae
  filter_upwards with w
  change (A w.1-executed A (flipLaw h) w)^2 = (A (-w.1)-executed A h (both w))^2
  rw [←hd w.1,hr w];ring

theorem negated (ht : T ∈ classical.canonical) (hc : conclusion T) :
    conclusion (flipLaw T) := by
  have he : flipLaw I94 = I94 := mirrors _ _
  have hg : flipLaw (recv classical) = recv classical := mirror_recv reference_meas he
  have hn := norm_second reference_meas he (reference_feasible classical).recv hg ht.1.sig ht.1.recv
  have hw := norm_second reference_meas he (reference_feasible classical).recv hg reference_meas ht.1.recv
  rw [he] at hw
  unfold conclusion firstError secondError obsDiff
  rw [reflect_fit classical ht.1.sig,norm_first reference_meas he ht.1.sig,
    hn,hw,price reference_meas he ht.1.recv]
  exact hc

variable {h : ℝ → ℝ}

theorem transfer (hs : Measurable S) (ht : Measurable T)
    (hf : Measurable (classical.fit T)) (he : S =ᵐ[classical.source] T) (hc : conclusion T) :
    conclusion S := by
  have hfit : classical.fit S = classical.fit T := by
    rw [Parameters.fit,Parameters.fit,Measure.map_congr he]
  have hw := (same_of_ae hs hf ht hf he (Filter.EventuallyEq.refl _ _)).2
  have h₁ : rms classical.source (firstError S) = rms classical.source (firstError T) := by
    unfold rms
    congr 1
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp only [firstError,hx]
  have h₂ : rms Reference.law (secondError S (classical.fit T)) =
      rms Reference.law (secondError T (classical.fit T)) := by
    unfold rms
    congr 1
    apply integral_congr_ae
    filter_upwards [hw] with w h
    simp only [secondError,h]
  unfold conclusion
  rw [hfit,h₁,h₂]
  exact hc


/-- No parity of optimal policies, and no uniqueness assumption. -/
theorem lift_optimal
    (ho : ∀ U ∈ classical.canonical, ∃ T ∈ classical.canonical,
      (U =ᵐ[classical.source] T ∨ U =ᵐ[classical.source] flipLaw T) ∧ conclusion T)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    conclusion S := by
  obtain ⟨r,hr,he⟩ := classical.exact_optimal_rep hs hp
  obtain ⟨T,ht,hu,hc⟩ := ho _ (classical.in_canonical hr).1
  rcases hu with hu|hu
  · exact transfer hs.sig ht.1.sig ht.1.recv (he.1.trans hu) hc
  apply transfer hs.sig (ht.1.sig.comp measurable_neg).neg _ (he.1.trans hu) (negated ht hc)
  change Measurable (classical.fit (flipLaw T))
  rw [reflect_fit classical ht.1.sig]
  exact (ht.1.recv.comp measurable_neg).neg


end Orient
end Wits.Gaussian.V14.Inward
