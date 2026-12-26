/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP63Integral

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Calc
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s j w z A B i l : ℕ} {m : ℝ}

open Rows60Fine (adjusted relative)
variable {t b h k : ℕ} {β L ξ c y v : ℝ} {next : Bool}

variable {d : ℕ}

open TableBound (bell)
namespace Trim
def odds (z d t : ℕ) := min (Fine.odds z d t) (10*unit)
theorem cap (z d t : ℕ) : val (odds z d t) ≤ 10 := by
  rw [val,div_le_iff₀ unit_pos]
  exact_mod_cast (min_le_right (Fine.odds z d t) (10*unit))

theorem matched (hz : 0 < z) :
    val (odds z d t) ≤ baseOdds (Numeric.trial z) ((d:ℝ)/1000) (edge t) := by
  refine le_trans ?_ (Fine.matched hz)
  unfold val
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (min_le_left (Fine.odds z d t) _)) unit_pos.le

def share (z l t : ℕ) := odds z l t * unit / (unit+odds z l t)
theorem share_lower {P : ℝ} (h : val (odds z i t) ≤ P) :
    val (share z i t) ≤ P/(1+P) := by
  have hz := val_nonneg (odds z i t)
  have hp := hz.trans h
  refine le_trans ?_ (show val (odds z i t) / (1+val (odds z i t)) ≤ P/(1+P) from ?_)
  · have hm := lower_div (odds z i t*unit) (unit+odds z i t)
    rw [Nat.cast_add,Nat.cast_mul] at hm
    have hu := unit_pos
    unfold val share
    rw [show (1:ℝ)+odds z i t/(unit:ℝ) = (unit+odds z i t)/(unit:ℝ) by
      rw [add_div,div_self hu.ne'],div_div_div_cancel_right₀ hu.ne',
      div_le_div_iff₀ hu (by positivity)]
    exact hm
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

def ratio (z d l t : ℕ) := adjusted ((l-468)/25) (share z d t) t
def piece (z d l t : ℕ) :=
  let r := ratio z d l t
  3989*ar ((t+1)^2)*r*r/(1000000*unit^2)
def tally (z d l : ℕ) := GateCount.block (fun u => piece z d l (80+u)) (count l)

def floorRect (z d : ℕ) (G : ℝ) (i : ℕ) :=
  let P := val (odds z d i)
  bell (-edge (i+1))*(barrier (G*(P/(1+P))) (-edge i)/G)^2

theorem single63 (hi : 3600 ≤ l) (ht : 0 < t) :
    val (piece z d l t) ≤
      floorRect z d (((l:ℝ)-468)/1000) t / 100 := by
  have hg : (((l-468)/25:ℕ):ℝ)/40 ≤ ((l:ℝ)-468)/1000 := by
    have h : 25*((l-468)/25)+468 ≤ l := by omega
    have h' := Nat.cast_le (α:=ℝ) |>.mpr h
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at h'
    linarith only [h']
  have hs := share_lower (le_refl (val (odds z d t)))
  have h := relative (by omega : 0 < (l-468)/25) ht hg hs
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 100)]
  have he := lower_div (3989 * ar ((t+1)^2) * ratio z d l t * ratio z d l t) (1000000*unit^2)
  push_cast at he
  apply le_trans (scalar_bound unit_pos he)
  have hy : |-edge (t+1)| ≤ Outer.Gap.tick (t+1) := by
    rw [edge,neg_neg,abs_of_nonneg (by positivity)]
    exact le_rfl
  exact mul_le_mul (bell_floor hy) (pow_le_pow_left₀ (val_nonneg _) h 2)
    (sq_nonneg _) (gaussianPDFReal_nonneg ..)

private theorem sum_le63 (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℝ)
    (h : ∀ u < n, val (f u) ≤ g u) :
    val (GateCount.block f n) ≤ ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp [GateCount.block,val]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine le_trans ?_ (add_le_add (ih (fun u hu => h u (by omega))) (h n (Nat.lt_succ_self _)))
    change val (GateCount.block f n + f n) ≤ _
    rw [val,val,val,Nat.cast_add,add_div]

theorem price63 (hi : 3600 ≤ l) :
    val (tally z d l) ≤
      rectangles 80 (count l) (floorRect z d (((l:ℝ)-468)/1000)) := by
  apply sum_le63 (count l) (fun u => piece z d l (80+u))
    (fun t => floorRect z d (((l:ℝ)-468)/1000) (80+t)/100)
  intro t _
  exact single63 hi (by omega)



variable {T : ℝ → ℝ} {r u G g x : ℝ}

theorem price_point (ht : T ∈ p.canonical)
    (ho : Opt (p.k^2) (R (p.fit T)) r u) (hg : 0 < u-leftSignal T r)
    (hG : 0 < G) (h : G ≤ g) (hi : 0 < i) (hx : x ∈ Ioc (edge (i+1)) (edge i))
    (hf : g*(val (odds z d i)/(1+val (odds z d i))) ≤ Trace.F p.source (Iic r) T u x) :
    g^2 * floorRect z d G i ≤ (u-p.fit T (u+x))^2 * φ 0 x := by
  let P := val (odds z d i)
  have hp : 0 ≤ P := val_nonneg _
  have ha : 0 < -edge i := by unfold edge;rw [neg_neg];positivity
  have h₁ := relative_barrier (x:=P/(1+P)) hG h (by positivity) ha
  have h₀ := hG.trans_le h
  have hx₀ : x < 0 := by linarith only [hx.2,ha]
  have h₂ := (barrier_A_mono (show 0 ≤ g*(P/(1+P)) by positivity) ha (neg_le_neg hx.2)).trans
    (barrier_mono (by linarith only [hx₀]) hf)
  have h₃ := ((lemma_E14 (Saving.pair ht) ho hg le_rfl).1 x hx₀).trans
    (max_le (le_abs_self _) (abs_nonneg _))
  have h₄ := ((le_div_iff₀' h₀).mp h₁).trans (h₂.trans h₃)
  have h₅ : 0 ≤ g * (barrier (G*(P/(1+P))) (-edge i)/G) :=
    mul_nonneg h₀.le (div_nonneg (le_max_right _ _) hG.le)
  have h₆ := pow_le_pow_left₀ h₅ h₄ 2
  rw [mul_pow,sq_abs] at h₆
  unfold floorRect
  dsimp only
  rw [mul_left_comm,mul_comm _ (φ 0 x)]
  exact mul_le_mul (phi_edge hx) h₆ (by positivity) (phi_pos _ _).le

theorem posterior_sum (ht : T ∈ p.canonical)
    (ho : Opt (p.k^2) (R (p.fit T)) r u) (hg : 0 < u-leftSignal T r)
    (hl : 4025 ≤ l) (h : ((l:ℝ)-468)/1000 ≤ g) (hz : 0 < z)
    (hf : ∀ x ∈ Icc (1-(l:ℝ)/1000) (-0.8), ∀ v : ℝ, 0 ≤ v → v ≤ 10 →
      v ≤ baseOdds (Numeric.trial z) ((d:ℝ)/1000) x →
      g*(v/(1+v)) ≤ Trace.F p.source (Iic r) T u x) :
    g^2 * val (tally z d l) ≤ R (p.fit T) u := by
  haveI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit T) := post_cont _
  have hr : 0 ≤ 2*p.σ := by have := p.hs; positivity
  let e := fun x => p.fit T (u+x)-u
  have hm : Measurable e := by unfold e;fun_prop
  have hi : Integrable (fun x => (0-e (0+x))^2) noise := by
    simpa [e,noise] using R_integrable hc hr (Remote.canonical_policy ht).recv u
  have hh : R (p.fit T) u = R e 0 := by simp [R,e]
  rw [hh,translated 0 hm]
  have hv := translated_int 0 hm hi
  refine le_trans ?_ (setIntegral_le_integral (s:=Ioc (edge (80+count l)) (edge 80))
    hv (.of_forall (fun x => mul_nonneg (sq_nonneg _) (phi_pos _ _).le)))
  have hG : 0 < ((l:ℝ)-468)/1000 := by
    have h₁ : (4025:ℝ) ≤ l := by exact_mod_cast hl
    linarith only [h₁]
  have hw := lower_sum 80 (count l)
    (w:=fun j => g^2 * floorRect z d (((l:ℝ)-468)/1000) j) hv.integrableOn
  refine (mul_le_mul_of_nonneg_left (price63 (z:=z) (d:=d) (l:=l) (by omega)) (sq_nonneg g)).trans ?_
  rw [show g^2 * rectangles 80 (count l) (floorRect z d (((l:ℝ)-468)/1000)) =
    rectangles 80 (count l) (fun j => g^2 * floorRect z d (((l:ℝ)-468)/1000) j)
    by simp only [rectangles,Finset.mul_sum,mul_div_assoc]]
  apply hw
  intro j hj hj' x hx
  rw [show 0-e x = u-p.fit T (u+x) by unfold e;ring]
  have h₁ : x ∈ Icc (1-(l:ℝ)/1000) (-0.8) := by
    have hu : 10*(j+1)+1000 ≤ l := by unfold count at hj';omega
    have hu' := Nat.cast_le (α:=ℝ) |>.mpr hu
    push_cast at hu'
    have he := hx.1
    rw [edge_step,edge] at he
    have hv' := hx.2
    rw [edge] at hv'
    have hj'' : (80:ℝ) ≤ j := by exact_mod_cast hj
    constructor <;> linarith only [hu',he,hv',hj'']
  exact price_point ht ho hg hG h (by omega) hx (hf x h₁ _ (val_nonneg _) (cap _ _ _)
    ((matched hz).trans (odds_order (Numeric.positive hz) (by positivity) hx.2)))

end Trim
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine
