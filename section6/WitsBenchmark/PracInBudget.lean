/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInDiscount
public import WitsBenchmark.PracInForce
public import WitsBenchmark.PracInWalls

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def regular (c : Tune) := |size c.eta| ≤ 0.7 ∧ 0 ≤ size c.k ∧ 0 ≤ size c.u

def charge (t a : ℝ) (c : Tune) (g : ℝ) (H : ℝ → ℝ) (z : ℝ) :=
  basic t z (H z) + (discount a (size c.k) (size c.u) g H z +
    size c.eta*bell z*(z*H z^2-2*H z))

def whole (t a : ℝ) (c d : Tune) (g : ℝ) (H : ℝ → ℝ) (z : ℝ) :=
  blend (portion a t) (charge t a c g H z) (charge t (a+0.025) d g H z)

theorem charge_mean {c : Tune} (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (hg : 0 < g)
    (hj : g ≤ T r-leftSignal T r) (hc : regular c) (t a : ℝ) :
    Integrable (charge t a c g (localH p T r)) ∧
    (∫ z, charge t a c g (localH p T r) z) ≤
      deriv (deriv (R (p.fit T))) (T r+t)/2 - 1 - 0.08*size c.eta*(T r-r) := by
  obtain ⟨hm,hd,he⟩ := physical_gap ht hg hj
  obtain ⟨hi,hw⟩ := discount_average hd hm he hc.2.1 hc.2.2 a
  let f := fun z => boundCost t 0 (size c.eta) z (localH p T r z)
  have hf : Avg f (deriv (deriv (R (p.fit T))) (T r+t)/2 - 1 + 0*R (p.fit T) (T r) -
      0.08*size c.eta*(T r-r)) := actual_cost ht hk r t 0 (size c.eta)
  have hh := (Resolution.unit_pdf f).1.mp hf.1
  have hx := hf.2
  rw [(Resolution.unit_pdf f).2] at hx
  have h1 : charge t a c g (localH p T r) =
      (fun z => f z*bell z + discount a (size c.k) (size c.u) g (localH p T r) z) := by
    funext z
    unfold charge f boundCost baseCost basic h2
    rw [← shift_eq]
    ring
  rw [h1,integral_add hh hi,hx]
  exact ⟨hh.add hi,by linarith only [hw]⟩

theorem whole_mean {c d : Tune} (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (hg : 0 < g)
    (hj : g ≤ T r-leftSignal T r) (hc : regular c) (hd : regular d) (hx : t ∈ shortInterval a) :
    Integrable (whole t a c d g (localH p T r)) ∧
    (∫ z, whole t a c d g (localH p T r) z) ≤
      deriv (deriv (R (p.fit T))) (T r+t)/2 - 1 -
        0.08*blend (portion a t) (size c.eta) (size d.eta)*(T r-r) := by
  obtain ⟨hi,hw⟩ := charge_mean ht hk hg hj hc t a
  obtain ⟨hi',hw'⟩ := charge_mean ht hk hg hj hd t (a+0.025)
  unfold whole blend
  refine ⟨(hi.const_mul _).add (hi'.const_mul _),?_⟩
  rw [integral_add (hi.const_mul _) (hi'.const_mul _),integral_const_mul,integral_const_mul]
  refine le_trans (blend_le (part_unit hx) hw hw') ?_
  unfold portion blend
  exact le_of_eq (by ring)

end Wits.Gaussian.Local.Low.Incoming
