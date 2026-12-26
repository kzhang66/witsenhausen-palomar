/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14NewPhasePrices
public import WitsBenchmark.V14RefAnchor
public import WitsBenchmark.CP65Trials_T

@[expose] public section

section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Zone
open Central Parameters MovingPanels Trial Layer
set_option maxHeartbeats 15500000
set_option maxRecDepth 31000
set_option Elab.async false

def amount (i : Fin 13) : ℕ := ∑ j, (Lift.matrix i j).natAbs*longSpeed j

theorem check : ∀ i, amount i < 280*2^105 := by decide +kernel

theorem fixed13 {v : Fin 11 → ℝ} (hv : Long v) (i : Fin 13) :
    |Lift.shift v i| < 0.28 := by
  unfold Lift.shift
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  refine lt_of_le_of_lt (b:=((amount i:ℕ):ℝ)/(1000*2^105)) ?_ ?_
  · rw [amount,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^105),
      Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
    have hi := mul_le_mul_of_nonneg_left (hv j) (abs_nonneg (Lift.matrix i j:ℝ))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ 1000*2^105)]
  · have he : (amount i:ℝ) < 280*2^105 := by exact_mod_cast check i
    rw [div_lt_iff₀ (by positivity)]
    linarith

theorem fixed12 {v : Fin 8 → ℝ} (hv : Short v) (k : Fin 32) (i : Fin 12) :
    |Rows.Twelve.translate k i v| < 0.29 := by
  apply lt_of_lt_of_le (Rows.Twelve.nominal_shift hv k i)
  split <;> norm_num

theorem row13 : ∀ i, 10*(∑ j, (Lift.matrix i j).natAbs) < 11*2^105 := by decide +kernel

theorem coeff {m n d : ℕ} {i : Fin m} {j : Fin n} {P : Panel} (r : Fin n → ℤ)
    (hc : component P i.val j.val * 2^d = r j * MovingPanels.D)
    (hr : 10*(∑ k, (r k).natAbs) < 11*2^d) :
    |qentry P i j| ≤ 1.1 := by
  have hle : (r j).natAbs ≤ ∑ k, (r k).natAbs :=
    Finset.single_le_sum (f:=fun k => (r k).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hl : 10*(r j).natAbs < 11*2^d := (Nat.mul_le_mul_left 10 hle).trans_lt hr
  have h : 10*((r j).natAbs:ℝ) < 11*2^d := by exact_mod_cast hl
  rw [Nat.cast_natAbs,Int.cast_abs] at h
  rw [extraction _ _ _ hc,abs_div,abs_of_pos (by positivity : (0:ℝ)<2^d),
    div_le_iff₀ (by positivity)]
  linarith only [h]

theorem coeff12 (k : Fin 32) (i : Fin 12) (j : Fin 8) :
    |qentry (MovingPanels.twelve k) i j| ≤ 1.1 := by
  apply coeff (Rows.Twelve.matrix k i) (twelve_register k i j)
  simpa only [Rows.Twelve.amount,mul_one] using Rows.Twelve.row_norm k i

theorem coeffWide (k : Fin 4) (i : Fin 13) (j : Fin 11) :
    |qentry (MovingPanels.thirteen k) i j| ≤ 1.1 :=
  coeff (Lift.matrix i) (wide_register k i j) (row13 i)

theorem coeffLocal (i : Fin 13) (j : Fin 11) :
    |qentry panel_local_0 i j| ≤ 1.1 :=
  coeff (Lift.matrix i) (local_register i j) (row13 i)

end Wits.Gaussian.V14.Outer.Debit.Moving.Zone

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Trial
set_option maxRecDepth 26000
set_option maxHeartbeats 14000000
set_option Elab.async false
open Central Parameters Layer
variable {m n : ℕ} {θ : ℝ} {v : Fin n → ℝ}
    {C : Fin (m+1) → V13.Flow.Cell}

theorem speed_lim (sel : Fin n → Fin m) (hv : ∀ i, |v i| ≤ 0.45) (k : Fin (m+2)) :
    |speed sel v k| ≤ 0.45 := by
  simpa only [one_mul] using travel sel hv (show (1:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) k

theorem wide_width (hθ : |θ-phase| ≤ 0.12) {w : Fin 11 → ℝ} (hv : Long w) :
    Widths (wideTrial θ w) := by
  have ht : |Wide13.argument θ| ≤ 0.75 := by
    change |(θ-phase)/0.16| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),div_le_iff₀ (by norm_num)]
    linarith only [hθ]
  have chk : ∀ i : Fin 13, Outer.lower phaseB 7500 (-122000)
      (minus (Wide13.cuts i.castSucc) (Wide13.cuts i.succ)) = true := by decide +kernel
  intro i
  refine ⟨?_,Or.inl (lt_trans (by norm_num) (Wide13.nominal_width ht i)),
    speed_lim longSel hv.cap _,speed_lim longSel hv.cap _⟩
  have e := lower13 ht (chk i)
  change Wide13.location i.succ _ - Wide13.location i.castSucc _ < 12.2
  unfold Wide13.location
  norm_num at e
  linarith only [e]

theorem local_width (hθ : |θ-phase| ≤ 0.002) {w : Fin 11 → ℝ} (hv : Long w) :
    Widths (localTrial θ w) := by
  have ht := small_argument (hθ.trans (by norm_num))
  have chk : ∀ i : Fin 13, Outer.lower phaseB 7500 (-122000)
      (minus (Local13.cuts i.castSucc) (Local13.cuts i.succ)) = true := by decide +kernel
  intro i
  refine ⟨?_,Or.inl (lt_trans (by norm_num) (Local13.nominal_width ht i)),
    speed_lim longSel hv.cap _,speed_lim longSel hv.cap _⟩
  have e := lower13 ht (chk i)
  change Local13.location i.succ _ - Local13.location i.castSucc _ < 12.2
  unfold Local13.location
  norm_num at e
  linarith only [e]

theorem short_widths (hl : 0 ≤ θ) (hr : θ ≤ 3.355) (k : Fin 32)
    {w : Fin 8 → ℝ} (hv : Short w) : Widths (shortTrial k θ w) := by
  have ht : |Arc.argument θ| ≤ phaseA.value := phase_ellipse hl (by linarith only [hr])
  have hi : ∀ i : Fin 12, Outer.lower phaseA 10454 (-122000)
      (minus (Arc.cuts i.castSucc) (Arc.cuts i.succ)) = true := by decide +kernel
  have hj : ∀ i : Fin 12, Outer.lower phaseA 10454
      (if i = 0 ∨ i = 11 then 35000 else 65000)
      (minus (Arc.cuts i.succ) (Arc.cuts i.castSucc)) = true := by decide +kernel
  have hv' (j : Fin 8) : |w j| ≤ 0.45 := (hv.cap j).trans (by norm_num)
  intro i
  refine ⟨?_,?_,speed_lim shortSel hv' _,speed_lim shortSel hv' _⟩
  · have e := lower12 ht (hi i)
    change Arc.location i.succ _ - Arc.location i.castSucc _ < 12.2
    unfold Arc.location
    norm_num at e
    linarith only [e]
  have e := lower12 ht (hj i)
  have r := short_grid hl hr k hv.cap
  by_cases h : i = 0 ∨ i = 11
  · rw [if_pos h] at e
    have hs : (3.5:ℝ) < (shortTrial k θ w i).r - (shortTrial k θ w i).l :=
      lt_of_eq_of_lt (by norm_num : (3.5:ℝ) = ((35000:ℤ):ℝ)/10000) e
    refine Or.inr ⟨hs,?_⟩
    rcases h with h|h <;> subst i
    · exact ⟨r.join.start,(r.join.speed 0).trans (r.pin 0 (by decide +kernel))⟩
    exact ⟨r.pin 10 (by decide +kernel),r.join.stop⟩
  rw [if_neg h] at e
  exact Or.inl (lt_of_eq_of_lt (by norm_num : (6.5:ℝ) = ((65000:ℤ):ℝ)/10000) e)

end Wits.Gaussian.V14.Outer.Debit.Moving.Trial

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Zone
open Central Parameters MovingPanels
set_option maxRecDepth 32000
set_option maxHeartbeats 29000000
set_option Elab.async false
variable {n m : ℕ} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ}

theorem tested_lower :
    (∀ i, MovingPanels.D ≤ 100000000 * Common.rawScale i) ∧
    (∀ k i, MovingPanels.D ≤ 100000000 * wideInt k i) ∧
    (∀ k i, MovingPanels.D ≤ 100000000 * arcInt k i) := by decide +kernel

theorem arc_minimum (k : Fin 32) (i : Fin 8) : 1e-8 ≤ arcLambda k i :=
  tiny (tested_lower.2.2 k i)

theorem wide_minimum (k : Fin 4) (i : Fin 11) : 1e-8 ≤ wideLambda k i :=
  tiny (tested_lower.2.1 k i)

end Wits.Gaussian.V14.Outer.Debit.Moving.Zone

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Poly
open V13.FixedPath Phase.Ellipse
set_option maxRecDepth 27000
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem arc : ∀ i, tested phaseA (Arc.cells i) = true := by decide +kernel
theorem wide : ∀ i, tested phaseB (Wide13.cells i) = true := by decide +kernel
end Wits.Gaussian.V14.Outer.Debit.Moving.Poly

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open Central Parameters V13.Flow Zone MovingPanels Phase.Ellipse Phase.Ellipse.Motion
set_option maxRecDepth 31000
set_option maxHeartbeats 15500000
set_option Elab.async false
variable {m : ℕ} {C : Fin (m+1) → Cell} {t a θ : ℝ}

theorem envelope12 (hl : 0 ≤ θ) (hr : θ ≤ 3.355) (k : Fin 32)
    {w : Fin 8 → ℝ} (hv : Short w) : FullEnvelope (Trial.shortTrial k θ w) := by
  have ht : |Arc.argument θ| ≤ phaseA.value := phase_ellipse hl (by linarith only [hr])
  exact ⟨Trial.short_widths hl hr k hv, fun i =>
    ⟨phaseA,Arc.cells i,Arc.argument θ,by decide,by norm_num [phaseA,Axis.value],
      ht,Poly.arc i,fun _ => rfl⟩,fun i => (fixed12 hv k i).le.trans (by norm_num)⟩

theorem envelopeWide (hθ : |θ-phase| ≤ 0.12) {w : Fin 11 → ℝ} (hv : Long w) :
    FullEnvelope (Trial.wideTrial θ w) := by
  have ht : |Wide13.argument θ| ≤ phaseB.value := by
    change |(θ-phase)/0.16| ≤ _
    norm_num [phaseB,Axis.value,abs_le]
    constructor <;> linarith only [(abs_le.mp hθ).1,(abs_le.mp hθ).2]
  exact ⟨Trial.wide_width hθ hv, fun i =>
    ⟨phaseB,Wide13.cells i,Wide13.argument θ,by decide,by norm_num [phaseB,Axis.value],
      ht,Poly.wide i,fun _ => rfl⟩,fun i => (fixed13 hv i).le.trans (by norm_num)⟩

theorem envelopeLocal (hθ : |θ-phase| ≤ 0.002) {w : Fin 11 → ℝ} (hv : Long w) :
    FullEnvelope (Trial.localTrial θ w) := by
  have ht : |Local13.argument θ| ≤ phaseB.value := by
    apply (small_argument (hθ.trans (by norm_num))).trans
    norm_num [phaseB,Axis.value]
  exact ⟨Trial.local_width hθ hv, fun i =>
    ⟨phaseB,Local13.cells i,Local13.argument θ,by decide,by norm_num [phaseB,Axis.value],
      ht,Poly.central i,fun _ => rfl⟩,fun i => (fixed13 hv i).le.trans (by norm_num)⟩

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open V13.Flow Central Parameters
set_option maxRecDepth 26000
set_option maxHeartbeats 12500000
set_option Elab.async false
variable {n m : ℕ} {c v l : Fin n → ℝ} {a t : ℝ} {p : Parameters}
    {C : Fin (m+1) → Cell} {sel : Fin n → Fin m} {A : Fin (m+1) → Fin n → ℝ}

variable {P : MovingPanels.Panel}

theorem forms (hp : p.σ = 5) (r : Grid C sel c v) (hl : ∀ j, 0 < l j)
    (hq : ∀ i, (C i).q = ∑ j, Zone.qentry P i j*v j) (h : Entries p P l sel C) :
    Forms p P l v C := by
  constructor
  · intro t ht a ha
    exact (both hp r hl hq h (Ioo_subset_Icc_self ht) ⟨ha.1.le,(ha.2.trans ht.2).le⟩).1
  intro a ha
  exact (both hp r hl hq h (show (1:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) ha).2

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open Central Parameters V13.Flow Zone MovingPanels
set_option maxRecDepth 30000
set_option maxHeartbeats 19000000
set_option Elab.async false
variable {n m : ℕ} {c v l : Fin n → ℝ} {a t : ℝ} {p : Parameters}
    {C : Fin (m+1) → Cell} {sel : Fin n → Fin m} {P : Panel}

theorem resolve (hp : p.σ = 5) (hm : m ≤ 12) (hw : Trial.Widths C)
    (hh : ∀ i : Fin (m+1), ∀ j : Fin n, |qentry P i j / l j| ≤ 1e19)
    (r : Grid C sel c v) (hl : ∀ j, 0 < l j)
    (hq : ∀ i, (C i).q = ∑ j, qentry P i j * v j)
    (h : AllNodes p P l sel C) : Forms p P l v C :=
  forms hp r hl hq (entries hp hm hw hh h)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open Central Parameters V13.Flow Zone MovingPanels Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 15500000
set_option Elab.async false
variable {n m : ℕ} {c v l : Fin n → ℝ} {a t L θ : ℝ} {p : Parameters}
    {C : Fin (m+1) → Cell} {sel : Fin n → Fin m} {P : Panel}

/-- The unresolved observation quadrature and enclosures concern these
    real sample values. No complex regularity or x-integral is a premise. -/
def Coverage (p : Parameters) (P : Panel) (l : Fin n → ℝ)
    (sel : Fin n → Fin m) (C : Fin (m+1) → Cell) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) 1,
  let A : Fin (m+1) → Fin n → ℝ := qentry P
  let g := gcol p C sel A l a
  ∃ (S : Samples n ((m+1)*48)) (R : Fin n → Fin n → ℝ),
    S.lift = samples C t (qcol A l) ∧
    Fits S (mass p C t) (samples C t g) ∧
    Cuts (boundary p C sel A l t a) R ∧ Recorded P S R

theorem Coverage.complete (h : Coverage p P l sel C)
    (hp : p.σ = 5) (hm : m ≤ 12) (e : FullEnvelope C) (r : Grid C sel c v)
    (h₀ : (C 0).l = -L) (h₁ : (C (Fin.last m)).r = L) (hL : L ≤ 50)
    (hl : ∀ j, 1e-8 ≤ l j)
    (hA : ∀ i : Fin (m+1), ∀ j : Fin n, |qentry P i j| ≤ 1.1)
    (hq : ∀ i, (C i).q = ∑ j, qentry P i j * v j) :
    Forms p P l v C := by
  refine resolve hp hm e.width (fun i j => (Zone.scalar (hl j) (hA i j)).trans (by norm_num))
    r (fun j => lt_of_lt_of_le (by norm_num) (hl j)) hq ?_
  exact fun t ht a ha =>
    ⟨e.analytic hp r (partition r h₀ h₁) hL ht ha hl hA,h t ht a ha⟩

theorem twelve {v : Fin 8 → ℝ} (hp : p.σ = 5) (hv : Short v)
    (k : Fin 32) (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32)
    (h : Coverage p (MovingPanels.twelve k) (arcLambda k) shortSel (shortTrial k θ v)) :
    Price p 44 (shortCuts θ) v shortSel (shortTrial k θ v) 0.020 0.063 0.008 1.35 := by
  obtain ⟨ha,hb⟩ := short_range k hl hr
  have H := short_ends θ
  exact short_price hp hv k hl hr
    (h.complete hp (by decide) (envelope12 ha hb k hv) (short_grid ha hb k hv.cap)
      (L:=44) H.1 H.2 (by norm_num) (arc_minimum k) (coeff12 k) (fun i => twelve_shift k i v))

theorem thirteen {v : Fin 11 → ℝ} (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12)
    (hv : Long v) (k : Fin 4) (hl : phase-0.12 + 0.06*k.val ≤ θ)
    (hr : θ ≤ phase-0.12 + 0.06*(k.val+1))
    (h : Coverage p (MovingPanels.thirteen k) (wideLambda k) longSel (wideTrial θ v)) :
    Price p 49.4 (wideCuts θ) v longSel (wideTrial θ v) 0.020 0.063 0.008 1.50 := by
  have H := wide_ends θ
  exact wide_price hp hθ hv k hl hr
    (h.complete hp (by decide) (envelopeWide hθ hv) (wide_grid hθ hv.cap)
      (L:=49.4) H.1 H.2 (by norm_num) (wide_minimum k) (coeffWide k) (fun i => wide_shift k i v))

theorem central {v : Fin 11 → ℝ} (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002)
    (hv : Long v) (h : Coverage p panel_local_0 Common.lam longSel (localTrial θ v)) :
    Price p 49.4 (localCuts θ) v longSel (localTrial θ v) 0.020 0.063 0.008 1.50 ∧
    Price p 49.4 (localCuts θ) v longSel (localTrial θ v) 0.060 0.085 0.020 1.50 := by
  have H := actual_ends (Local13.argument θ)
  exact local_price hp hθ hv
    (h.complete hp (by decide) (envelopeLocal hθ hv) (local_grid hθ hv.cap)
      (L:=49.4) H.1 H.2 (by norm_num) local_minimum coeffLocal (fun i => local_shift i v))

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
/-! Restrict the observation comparisons to their two actual time sets. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open Central Parameters V13.Flow Zone MovingPanels Trial
set_option maxRecDepth 38000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false
variable {n m : ℕ} {c v l : Fin n → ℝ} {a t L θ : ℝ} {p : Parameters}
    {C : Fin (m+1) → Cell} {sel : Fin n → Fin m} {P : Panel} {j η ζ : ℝ}

def observed (p : Parameters) (P : Panel) (l : Fin n → ℝ)
    (sel : Fin n → Fin m) (C : Fin (m+1) → Cell) (t a : ℝ) :=
  let A : Fin (m+1) → Fin n → ℝ := qentry P
  let g := gcol p C sel A l a
  ∃ (S : Samples n ((m+1)*48)) (R : Fin n → Fin n → ℝ),
    S.lift = samples C t (qcol A l) ∧
    Fits S (mass p C t) (samples C t g) ∧
    Cuts (boundary p C sel A l t a) R ∧ Recorded P S R

structure ObservationTests (p : Parameters) (P : Panel) (sel : Fin n → Fin m)
    (c l : Fin n → ℝ) (C : Fin (m+1) → Cell) (j η ζ : ℝ) : Prop where
  value : j ≤ fitted C (dens p) 0.04 0
  gradient : fieldNorm C (dens p) 0 (Gfield C (dens p) 0.04 0) ≤ η
  jump : (∑ i, dens p (c i)*(contrast p C sel i)^2) ≤ ζ^2
  strip : ∀ t ∈ Icc (0:ℝ) 1, ∀ i, ∀ x ∈ Icc (left (C i) t)
      (right (C i) t) \ Icc (left (C i) 0) (right (C i) 0),
      |Gfield C (dens p) 0.04 0 i x| ≤ 5e-11
  mixed : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t, observed p P l sel C t a
  terminal : ∀ a ∈ Icc (0:ℝ) 1, observed p P l sel C 1 a

theorem ObservationTests.checked (h : ObservationTests p P sel c l C j η ζ)
    (hp : p.σ = 5) (hm : m ≤ 12) (e : FullEnvelope C) (r : Grid C sel c v)
    (h₀ : (C 0).l = -L) (h₁ : (C (Fin.last m)).r = L) (hL : L ≤ 50)
    (hl : ∀ j, 1e-8 ≤ l j)
    (hA : ∀ i : Fin (m+1), ∀ j : Fin n, |qentry P i j| ≤ 1.1)
    (hq : ∀ i, (C i).q = ∑ j, qentry P i j * v j) :
    PathTests p P sel c v l C j η ζ := by
  have pos (j) : 0 < l j := lt_of_lt_of_le (by norm_num) (hl j)
  have price (t a : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1)
      (ho : observed p P l sel C t a) :=
    from_nodes hp hm e.width (fun i j => (Zone.scalar (hl j) (hA i j)).trans (by norm_num))
      ht (show Evaluation p P l sel C t a from
        ⟨e.analytic hp r (partition r h₀ h₁) hL ht ha hl hA,ho⟩)
  refine ⟨h.value,h.gradient,h.jump,h.strip,?_,?_⟩
  · intro t ht a ha
    have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,(ha.2.trans ht.2).le⟩
    rw [mixed_eq hp r ha' pos hq,coords pos]
    exact lower (price t a (Ioo_subset_Icc_self ht) ha' (h.mixed t ht a ha)).1 _
  intro a ha
  rw [square_eq hp r ha pos hq (by norm_num),coords pos]
  exact upper (price 1 a (by norm_num) ha (h.terminal a ha)).2 _

theorem arc_observed {v : Fin 8 → ℝ} (hp : p.σ = 5) (hv : Short v)
    (k : Fin 32) (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32)
    (h : ObservationTests p (MovingPanels.twelve k) shortSel (shortCuts θ) (arcLambda k)
          (shortTrial k θ v) j η ζ) :
    PathTests p (MovingPanels.twelve k) shortSel (shortCuts θ) v (arcLambda k)
          (shortTrial k θ v) j η ζ := by
  obtain ⟨ha,hb⟩ := short_range k hl hr
  have H := short_ends θ
  exact h.checked hp (by decide) (envelope12 ha hb k hv) (short_grid ha hb k hv.cap)
    (L:=44) H.1 H.2 (by norm_num) (arc_minimum k) (coeff12 k) (fun i => twelve_shift k i v)

theorem wide_observed {v : Fin 11 → ℝ} (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12)
    (hv : Long v) (k : Fin 4)
    (h : ObservationTests p (MovingPanels.thirteen k) longSel (wideCuts θ) (wideLambda k)
          (wideTrial θ v) j η ζ) :
    PathTests p (MovingPanels.thirteen k) longSel (wideCuts θ) v (wideLambda k)
          (wideTrial θ v) j η ζ := by
  have H := wide_ends θ
  exact h.checked hp (by decide) (envelopeWide hθ hv) (wide_grid hθ hv.cap)
    (L:=49.4) H.1 H.2 (by norm_num) (wide_minimum k) (coeffWide k) (fun i => wide_shift k i v)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix

end
end
section
/-! Separate the actual nominal row (independent of velocity and panel)
from the mixed and terminal observations. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Moving.Trial
open Central Parameters V13.FixedPath
set_option maxHeartbeats 18000000
set_option maxRecDepth 45000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {m n : ℕ} {sel : Fin n → Fin m} {v c : Fin n → ℝ}
    {a : Fin (m+2) → ℝ} {P : Fin (m+1) → Outer.Polynomial} {t L η ζ : ℝ}
    {q : Fin (m+1) → ℝ} {C : Fin (m+1) → V13.Flow.Cell}

def basic (a : Fin (m+2) → ℝ) (P : Fin (m+1) → Outer.Polynomial) (t : ℝ) :=
  assemble a (u a P t)
def baseFit (p : Parameters) (L : ℝ) (a : Fin (m+2) → ℝ)
    (P : Fin (m+1) → Outer.Polynomial) (t : ℝ) := V13.FixedPath.post (mu p L) (basic a P t) 0 0
def staticSlope (p : Parameters) (L : ℝ) (a : Fin (m+2) → ℝ)
    (P : Fin (m+1) → Outer.Polynomial) (t : ℝ) (i : Fin (m+1)) (x : ℝ) :=
  V13.Flow.rowSlope 0.04 (baseFit p L a P t) x (u a P t i x)
def staticJump (p : Parameters) (L : ℝ) (a : Fin (m+2) → ℝ)
    (P : Fin (m+1) → Outer.Polynomial) (t : ℝ) (i : Fin m) :=
  let x := a i.succ.castSucc
  V13.Flow.rowPrice 0.04 (baseFit p L a P t) x (u a P t i.castSucc x) -
    V13.Flow.rowPrice 0.04 (baseFit p L a P t) x (u a P t i.succ x)
def mobile (sel : Fin n → Fin m) (i : Fin (m+1)) :=
  ∃ j, idx sel j = i.castSucc ∨ idx sel j = i.succ

structure StaticChecks (p : Parameters) (L : ℝ) (a : Fin (m+2) → ℝ)
    (P : Fin (m+1) → Outer.Polynomial) (t : ℝ) (sel : Fin n → Fin m)
    (c : Fin n → ℝ) (η ζ : ℝ) : Prop where
  gradient : TrialCost.score p L (basic a P t) ≤ η
  jumps : (∑ i, dens p (c i)*(staticJump p L a P t (sel i))^2) ≤ ζ^2
  strip : ∀ i, mobile sel i → ∀ x ∈ Icc (a i.castSucc-0.45) (a i.succ+0.45),
    |staticSlope p L a P t i x| ≤ 5e-11

theorem zero_signal (a : Fin (m+2) → ℝ) (P : Fin (m+1) → Outer.Polynomial)
    (t : ℝ) (sel : Fin n → Fin m) (v : Fin n → ℝ) (q : Fin (m+1) → ℝ) :
    let D := state a P t sel v q
    signal D (edges D) 0 = basic a P t := by
  let D := state a P t sel v q
  have he : edges D 0 = a := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change a 0 + 0 * speed sel v 0 = a 0
      rw [zero_mul,add_zero]
    change a j.succ + 0 * speed sel v j.succ = a j.succ
    rw [zero_mul,add_zero]
  change signal D (edges D) 0 = _
  rw [signal,he,basic]
  apply congrArg (assemble a)
  funext i y
  change u a P t i y + 0 * q i = _
  rw [zero_mul,add_zero]

theorem zero_score (hL : 0 < L) (r : Grid C sel c v) (b : Partition L C (edges C))
    (p : Parameters) :
    V13.Flow.fieldNorm C (dens p) 0 (V13.Flow.Gfield C (dens p) 0.04 0) =
      TrialCost.score p L (signal C (edges C) 0) := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  obtain ⟨H,hd⟩ := signal_data p hL C (edges C) 0
  have hs : ∀ᵐ x ∂mu p L, x ∈ Icc (-L) L := ae_restrict_mem measurableSet_Icc
  have hi := gradient_square hd (effort_data hd hL.le (hs.mono fun _ h => abs_le.mpr h)) 0.04
  apply congrArg Real.sqrt
  symm
  let G := V13.Flow.Gfield C (dens p) 0.04 0
  refine split r b h₀ _ (fun i x => G i x * G i x) hi ?_
  intro i x hx
  have he : signal C (edges C) 0 x = V13.Flow.val (C i) 0 x := one_cell r b h₀ hx _
  have hpost := posterior hL r b h₀ p
  unfold Moving.mu at hpost
  simp only [gradient,id_eq,hpost,he,G,V13.Flow.Gfield,sq]

theorem mobile_at {i : Fin (m+1)} {x z : ℝ} (hz : z ∈ Icc (0:ℝ) 1)
    (hv : ∀ j, |v j| ≤ 0.45)
    (hx : x ∈ Icc (a i.castSucc + z*speed sel v i.castSucc)
      (a i.succ + z*speed sel v i.succ) \ Icc (a i.castSucc) (a i.succ)) :
    mobile sel i ∧ x ∈ Icc (a i.castSucc-0.45) (a i.succ+0.45) := by
  refine ⟨?_,by linarith only [hx.1.1,(abs_le.mp (travel sel hv hz i.castSucc)).1],
    by linarith only [hx.1.2,(abs_le.mp (travel sel hv hz i.succ)).2]⟩
  by_contra h
  have hl : ¬ ∃ j, idx sel j = i.castSucc := fun ⟨j,hj⟩ => h ⟨j,.inl hj⟩
  have hr : ¬ ∃ j, idx sel j = i.succ := fun ⟨j,hj⟩ => h ⟨j,.inr hj⟩
  exact hx.2 (by simpa only [speed,dif_neg hl,dif_neg hr,mul_zero,add_zero] using hx.1)

theorem StaticChecks.initial (h : StaticChecks p L a P t sel c η ζ) (hL : 0 < L)
    (hv : ∀ j, |v j| ≤ 0.45) (r : Grid (state a P t sel v q) sel c v)
    (hl : a 0 = -L) (hr : a (Fin.last (m+1)) = L) :
    let D := state a P t sel v q
    V13.Flow.fitted D (dens p) 0.04 0 = fittedJ (mu p L) 0.04 (basic a P t) ∧
    V13.Flow.fieldNorm D (dens p) 0 (V13.Flow.Gfield D (dens p) 0.04 0) ≤ η ∧
    (∑ i, dens p (c i)*(contrast p D sel i)^2) ≤ ζ^2 ∧
    ∀ z ∈ Icc (0:ℝ) 1, ∀ i, ∀ x ∈ Icc (V13.Flow.left (D i) z)
      (V13.Flow.right (D i) z) \ Icc (V13.Flow.left (D i) 0) (V13.Flow.right (D i) 0),
      |V13.Flow.Gfield D (dens p) 0.04 0 i x| ≤ 5e-11 := by
  have b := partition (L:=L) r hl hr
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  have he := zero_signal a P t sel v q
  have hb := posterior hL r b h₀ p
  rw [he] at hb
  refine ⟨?_,?_,?_,?_⟩
  · rw [agrees hL r b h₀ p,he]
  · rw [zero_score hL r b p,he]
    exact h.gradient
  · have hc (i) : contrast p (state a P t sel v q) sel i = staticJump p L a P t (sel i) := by
      simp only [contrast,V13.Flow.jump,V13.Flow.left,V13.Flow.cut,V13.Flow.val,←hb,
        zero_mul,add_zero]
      rfl
    simp only [hc]
    exact h.jumps
  intro z hz i x hx
  simp only [V13.Flow.left,V13.Flow.right,V13.Flow.cut,zero_mul,add_zero] at hx
  have ha := mobile_at (a:=a) (sel:=sel) (i:=i) hz hv hx
  simp only [V13.Flow.Gfield,V13.Flow.val,←hb,zero_mul,add_zero]
  exact h.strip i ha.1 x ha.2

end Wits.Gaussian.V14.Outer.Debit.Moving.Trial

end
end
section
/-! Apply both derivative-to-price estimates to the original policies
without introducing the optimal cost as an upper benchmark. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
set_option maxHeartbeats 17000000
set_option maxRecDepth 45000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ : ℝ} {x : Fin 13 → ℝ} {c : Fin 14 → ℝ}

def arcCost (θ : ℝ) := Outer.fittedJ (Moving.mu classical 44) 0.04
  (basic (Moving.Trial.short θ) Outer.Arc.cells (Outer.Arc.argument θ))
def wideCost (θ : ℝ) := Outer.fittedJ (Moving.mu classical 49.4) 0.04
  (basic (Moving.Trial.wide θ) Outer.Wide13.cells (Outer.Wide13.argument θ))

open Reference.Rule.Block.Half

theorem wide_eq (θ : ℝ) : wideCost θ = Fill.WideLift.chargeWide classical θ := by
  have hs : Outer.Rows.Thirteen.shift (Moving.Trial.wide θ) (Moving.Trial.wide θ) =
      fun _ => 0 := by
    funext i
    simp [Outer.Rows.Thirteen.shift,Outer.Lift.shift]
  change wideCost θ = Outer.fittedJ _ _
    (Outer.Rows.Thirteen.piecewise Outer.Wide13.cells (Outer.Wide13.argument θ)
      (Moving.Trial.wide θ) (Moving.Trial.wide θ))
  unfold Outer.Rows.Thirteen.piecewise
  rw [hs]
  simp only [add_zero]
  rfl

theorem wide_at_pin : wideCost phase = Rule.centralOpt := by
  have he : Fill.WideLift.refcut phase = refcut phase := funext Outer.Debit.Align.cuts
  have hv : Outer.Rows.Thirteen.localPoly Outer.Wide13.cells (Outer.Wide13.argument phase)
      (refcut phase) = Outer.Rows.Thirteen.localPoly Outer.Local13.cells
        (Outer.Local13.argument phase) (refcut phase) := by
    funext i x
    exact Outer.Debit.Align.cells i _
  have hd : Fill.WideLift.chargeWide classical phase = rowValue classical phase := by
    rw [Fill.WideLift.chargeWide,rowValue,Fill.WideLift.signal,anchorSignal,he]
    unfold Outer.Rows.Thirteen.piecewise
    rw [hv]
  rw [wide_eq,hd,Joint.row_eq (θ:=phase) (show |phase-phase| ≤ 0.003 by norm_num)]
  exact Link.central_identity

theorem wide_anchor (hi : InteriorArc) :
    4.32112011e-23 < benchmark-wideCost phase ∧ benchmark-wideCost phase < 4.32112013e-23 := by
  rw [wide_at_pin]
  exact eq_S2_1 (price_of_interior hi)

structure ArcData : Prop where
  first : ∀ t ∈ Icc (0:ℝ) phase, PhasePrices.Test arcCost t 1.7e-8
  next : ∀ t ∈ Icc phase (phase+0.070), PhasePrices.Test arcCost t 2.8e-8
  anchor : 1.17127e-16 < arcCost phase-benchmark
  edge : deriv arcCost phase ∈ Ioo (2.60e-16:ℝ) 2.602e-16
  rows : ∀ t ∈ Icc (0:ℝ) (phase+0.070),
    StaticChecks classical 44 (Moving.Trial.short t) Outer.Arc.cells (Outer.Arc.argument t)
      shortSel (shortCuts t) (arcEta t) (arcZeta t)

structure WideData : Prop where
  curvature : ∀ t, |t-phase| ≤ 0.12 → DifferentiableAt ℝ wideCost t ∧
    DifferentiableAt ℝ (deriv wideCost) t ∧ |deriv (deriv wideCost) t - 2.1275e-7| ≤ 9e-9
  edge : |deriv wideCost phase| < 1e-24
  rows : ∀ t, |t-phase| ≤ 0.12 →
    StaticChecks classical 49.4 (Moving.Trial.wide t) Outer.Wide13.cells (Outer.Wide13.argument t)
      longSel (wideCuts t) 3e-12 3e-12

theorem ArcData.price (h : ArcData) (ht : θ ∈ Icc (0:ℝ) (phase+0.070)) :
    benchmark+1.1e-16+Fill.pen θ ≤ arcCost θ :=
  PhasePrices.twelve (j:=arcCost) (I:=benchmark) (x:=θ) h.first h.next h.anchor.le
    Outer.Arc.Endpoint.origin_price (Ioo_subset_Icc_self h.edge) ht

theorem WideData.price (h : WideData) (hi : InteriorArc) (ht : |θ-phase| ≤ 0.12) :
    benchmark-4.324e-23+1e-7*(θ-phase)^2 ≤ wideCost θ :=
  PhasePrices.thirteen (j:=wideCost) (I:=benchmark) (x:=θ) ht ((wide_anchor hi).2.le.trans (by norm_num))
    (h.edge.le.trans (by norm_num)) h.curvature

theorem ArcData.path (h : ArcData) (hv : Moving.Short (delta12 θ x)) (k : Fin 32)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32)
    (hm : Forms classical (MovingPanels.twelve k) (arcLambda k) (delta12 θ x)
       (shortTrial k θ (delta12 θ x))) : arcTests θ x k := by
  obtain ⟨ha,hb⟩ := short_range k hl hr
  have ht : θ ∈ Icc (0:ℝ) (phase+0.070) := ⟨ha,hb.trans (by norm_num [phase])⟩
  obtain ⟨he,hg,hj,hs⟩ := (h.rows θ ht).initial (by norm_num)
    (fun i => (hv.cap i).trans (by norm_num)) (short_grid ha hb k hv.cap)
    (short_ends θ).1 (short_ends θ).2
  refine ⟨?_,hg,hj,hs,hm⟩
  refine le_trans ?_ ((h.price ht).trans he.ge)
  unfold price12
  linarith only [eq_6_4_left]

theorem WideData.path (h : WideData) (hi : InteriorArc) (hv : Long (Fill.WideLift.diffcut c θ))
    (ht : |θ-phase| ≤ 0.12) (k : Fin 4)
    (hm : Forms classical (MovingPanels.thirteen k) (wideLambda k) (Fill.WideLift.diffcut c θ)
       (wideTrial θ (Fill.WideLift.diffcut c θ))) : wideTests θ c k := by
  obtain ⟨he,hg,hj,hs⟩ := (h.rows θ ht).initial (by norm_num) hv.cap
    (wide_grid ht hv.cap) (wide_ends θ).1 (wide_ends θ).2
  refine ⟨?_,hg,hj,hs,hm⟩
  refine le_trans ?_ ((h.price hi ht).trans he.ge)
  linarith only [eq_6_4_left]

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid

end
end
section
/-! Physical rows with only pointwise observation tests and nominal rows
    as trial inputs. The terminal separation is derived on this same graph. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
set_option maxHeartbeats 11000000
set_option maxRecDepth 45000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ : ℝ} {x : Fin 13 → ℝ} {c : Fin 14 → ℝ}

def arc_observations (θ : ℝ) (x : Fin 13 → ℝ) (k : Fin 32) :=
  Moving.Matrix.ObservationTests classical (MovingPanels.twelve k) shortSel
    (shortCuts θ) (arcLambda k) (shortTrial k θ (delta12 θ x)) (price12 θ) (arcEta θ) (arcZeta θ)

def wide_observations (θ : ℝ) (c : Fin 14 → ℝ) (k : Fin 4) :=
  Moving.Matrix.ObservationTests classical (MovingPanels.thirteen k) longSel (wideCuts θ)
    (wideLambda k) (wideTrial θ (Fill.WideLift.diffcut c θ))
    (classical.optimum-4.324e-23+1e-7*(θ-phase)^2) 3e-12 3e-12



end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid

end
end
section
/-! Exact input to the physical-row conclusion after the nominal and
    observation reductions. No extra test on the chosen competitor. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
set_option maxHeartbeats 16000000
set_option maxRecDepth 45000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ : ℝ} {x : Fin 13 → ℝ} {c : Fin 14 → ℝ}

structure ObservationRows {m n : ℕ} (P : MovingPanels.Panel) (l : Fin n → ℝ)
    (sel : Fin n → Fin m) (C : Fin (m+1) → V13.Flow.Cell) : Prop where
  mixed : ∀ t ∈ Ioo (0:ℝ) 1, ∀ a ∈ Ioo (0:ℝ) t, Moving.Matrix.observed classical P l sel C t a
  terminal : ∀ a ∈ Icc (0:ℝ) 1, Moving.Matrix.observed classical P l sel C 1 a

def arcRows (θ : ℝ) (x : Fin 13 → ℝ) (k : Fin 32) :=
  ObservationRows (MovingPanels.twelve k) (arcLambda k) shortSel (shortTrial k θ (delta12 θ x))

def wideRows (θ : ℝ) (c : Fin 14 → ℝ) (k : Fin 4) :=
  ObservationRows (MovingPanels.thirteen k) (wideLambda k) longSel (wideTrial θ (Fill.WideLift.diffcut c θ))

theorem ArcData.observations (h : ArcData) (hv : Moving.Short (delta12 θ x)) (k : Fin 32)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32)
    (hm : arcRows θ x k) : arc_observations θ x k := by
  obtain ⟨ha,hb⟩ := short_range k hl hr
  have ht : θ ∈ Icc (0:ℝ) (phase+0.070) := ⟨ha,hb.trans (by norm_num [phase])⟩
  obtain ⟨he,hg,hj,hs⟩ := (h.rows θ ht).initial (by norm_num)
    (fun i => (hv.cap i).trans (by norm_num)) (short_grid ha hb k hv.cap)
    (short_ends θ).1 (short_ends θ).2
  refine ⟨?_,hg,hj,hs,hm.mixed,hm.terminal⟩
  refine le_trans ?_ ((h.price ht).trans he.ge)
  unfold price12
  linarith only [eq_6_4_left]

theorem WideData.observations (h : WideData) (hi : Rule.Block.Half.InteriorArc)
    (hv : Long (Fill.WideLift.diffcut c θ))
    (ht : |θ-phase| ≤ 0.12) (k : Fin 4)
    (hm : wideRows θ c k) : wide_observations θ c k := by
  obtain ⟨he,hg,hj,hs⟩ := (h.rows θ ht).initial (by norm_num) hv.cap
    (wide_grid ht hv.cap) (wide_ends θ).1 (wide_ends θ).2
  refine ⟨?_,hg,hj,hs,hm.mixed,hm.terminal⟩
  refine le_trans ?_ ((h.price hi ht).trans he.ge)
  linarith only [eq_6_4_left]


end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid

end
end
