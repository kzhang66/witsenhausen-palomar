/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInConvex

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

variable {j : ℕ} {b : Region} {c d : Tune} {A : List ℤ} {v w E q : ℤ}
def hurdle (q : ℤ) := (q:ℝ)/100000
def action (E : ℤ) := (E:ℝ)/800000

theorem pair_value (E v w : ℤ) :
    action (E+v+w) = action E + (price v+price w)/80 := by
  unfold action price;push_cast;ring

theorem beats (he : q < 10*v) : hurdle q < price v := by
  have h : (q:ℝ) < 10*v := by exact_mod_cast he
  unfold hurdle price;linarith only [h]

theorem linear_strict {b : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (ha : x < a) (hb : x < b) : x < blend r a b :=
  lt_of_lt_of_le (lt_min ha hb) (blend_high hr (min_le_left _ _) (min_le_right _ _))

theorem earn (ht : T ∈ p.canonical) (r a : ℝ)
    (he : ∀ t ∈ shortInterval a, blend (portion a t) (price v) (price w) ≤
      deriv (deriv (R (p.fit T))) (T r+t)/2) :
    (price v+price w)/80 ≤
      deriv (R (p.fit T)) (T r+(a+0.025))/2-deriv (R (p.fit T)) (T r+a)/2 := by
  let f := fun x => deriv (R (p.fit T)) (T r+x)/2
  have h1 (x : ℝ) : HasDerivAt f (deriv (deriv (R (p.fit T))) (T r+x)/2) x := by
    have hs := ((actual ht).diff₂ (T r+x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_add (T r))
    simpa only [mul_one,Function.comp_def,f] using hs.div_const 2
  have hc : Continuous (fun t => blend (portion a t) (price v) (price w)) := by
    unfold blend portion;fun_prop
  rw [← linear_int a]
  exact below_deriv hc h1 (by linarith) he

def Route (A : List ℤ) (b : Region) (q : ℤ) (j : ℕ) (c : Tune) (v E : ℤ) :=
  valid A b c j v = true ∧ q < 10*v ∧
  ∀ {p : Parameters} {T : ℝ → ℝ} {r : ℝ}, T ∈ p.canonical → p.k^2=0.04 →
    covered A b (localH p T r) → size b.jump ≤ T r-leftSignal T r → T r-r ∈ band b →
    (action E ≤ deriv (R (p.fit T)) (T r+coord j)/2-deriv (R (p.fit T)) (T r)/2) ∧
    (0 < j → ∀ t ∈ Icc (0:ℝ) (coord j),
      hurdle q < deriv (deriv (R (p.fit T))) (T r+t)/2)

theorem start_run (hv : valid A b c 0 v = true) (he : q < 10*v) : Route A b q 0 c v 0 := by
  refine ⟨hv,he,?_⟩
  intro p T r _ _ _ _ _
  simp [coord,action]

theorem move_run (h : Route A b q j c v E) (hw : valid A b d (j+1) w = true)
    (he : q < 10*w) (hn : j < 24) : Route A b q (j+1) d w (E+v+w) := by
  refine ⟨hw,he,?_⟩
  intro p T r ht hk hh hj hd
  obtain ⟨hr,hl⟩ := h.2.2 ht hk hh hj hd
  have h0 := fun x hx => interval_floor ht hk hh hj hd h.1 hw hn (t:=x) hx
  rw [Int.natCast_add,Int.natCast_one,next_coord,pair_value]
  constructor
  · have hx := earn ht r _ h0
    linarith only [hx,hr]
  intro _ t htx
  by_cases ha : t < coord (j:ℤ)
  · have hp : 0 < j := by
      by_contra! hh'
      simp only [Nat.eq_zero_of_le_zero hh',Nat.cast_zero,coord,Int.cast_zero,zero_div] at ha
      exact not_lt_of_ge htx.1 ha
    exact hl hp t ⟨htx.1,ha.le⟩
  have h1 : t ∈ shortInterval (coord j) := ⟨le_of_not_gt ha,htx.2⟩
  exact (linear_strict (part_unit h1) (beats h.2.1) (beats he)).trans_le (h0 t h1)

end Wits.Gaussian.Local.Low.Incoming
