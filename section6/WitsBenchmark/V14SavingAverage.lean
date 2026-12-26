/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOrder
public import WitsBenchmark.V14SavingTriangle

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

open Central

def after (p : Parameters) (r V : ℝ) :=
  V*Geo.tail p (r+16) +
    0.04*((25+r^2)*Geo.tail p (r+16)+25*dens p (r+16)*(r+16-2*r))

theorem after_integral (hp : p.σ=5) (r V : ℝ) :
    Integrable (fun x => V+0.04*(x-r)^2) p.source ∧
      (∫ x in Ioi (r+16), V+0.04*(x-r)^2 ∂p.source) = after p r V := by
  have hi : Integrable (fun x => (x-r)^2) p.source := by
    simp_rw [show ∀ x : ℝ, (x-r)^2=(r-x)^2 from fun x => by ring]
    exact (centered_integral p.source_moment.1 r).1
  have h₁ := hi.const_mul (0.04:ℝ)
  refine ⟨(integrable_const _).add h₁,?_⟩
  rw [integral_add (integrable_const _) h₁.integrableOn,integral_const_mul,Geo.tail_square hp,
    setIntegral_const,smul_eq_mul,after,Geo.tail,mul_comm _ V]

def hats (p : Parameters) (r : ℝ) (B : ℕ → ℝ) (N : ℕ) :=
  ∑ i ∈ Finset.range N, hat p r (knot i) (knot (i+1)) (B i) (B (i+1))

theorem hat_sum (hp : p.σ=5) (hf : ConvexOn ℝ (Ici 0) f)
    (hi : Integrable (fun x => f (x-r)) p.source)
    (B : ℕ → ℝ) (N : ℕ) (hb : ∀ i ≤ N, f (knot i) ≤ B i) :
    (∫ x in Ioi r, f (x-r) ∂p.source) ≤ hats p r B N +
      (∫ x in Ioi (r+knot N), f (x-r) ∂p.source) := by
  induction N with
  | zero => simp [hats,knot]
  | succ n ih =>
    have h₀ : 0 ≤ knot n := by unfold knot; positivity
    have hs : knot n < knot (n+1) := by unfold knot;push_cast;linarith
    have hl := hat_bound hp hf hi h₀ hs (hb n (Nat.le_succ _)) (hb (n+1) le_rfl)
    have ht := ih (fun i h => hb i (Nat.le_succ_of_le h))
    rw [split_tail hi (show r+knot n ≤ r+knot (n+1) by linarith)] at ht
    rw [hats,Finset.sum_range_succ,add_assoc]
    exact ht.trans (add_le_add le_rfl (add_le_add hl le_rfl))

def Aupper (p : Parameters) (r V : ℝ) (B : ℕ → ℝ) :=
  (hats p r B 320+after p r V)/Geo.tail p r

theorem saved (hp : p.σ=5) (hf : ∀ x, 0 ≤ f x) (hc : Measurable f)
    (hm : Measurable T) (ht : ∀ x, Wits.Opt 0.04 f x (T x))
    (hu : Wits.Opt 0.04 f r u) (ha : a ≤ r) (hd : 0 ≤ u-r) (hD : u-r ≤ 32)
    (hv : f u ≤ V) (B : ℕ → ℝ) (hb : ∀ i ≤ 320, A f T r u (knot i) ≤ B i) :
    E p r (A f T r u) ≤ Aupper p a V B := by
  apply le_trans (lower_cut hp hf hc hm ht hu ha)
  have hi := saving_source hf hc hm ht p r u a
  have h₁ := hat_sum hp (convex ht hu) hi B 320 hb
  rw [show knot 320 = 16 by norm_num [knot]] at h₁
  rw [E,Geo.conditional_formula,Aupper]
  refine div_le_div_of_nonneg_right
    (h₁.trans (add_le_add le_rfl ?_)) (Geo.tpos _ _).le
  obtain ⟨hi',he⟩ := after_integral hp a V
  rw [← he]
  apply setIntegral_mono_on hi.integrableOn hi'.integrableOn measurableSet_Ioi
  intro x hx
  exact (beyond_input hf hd hD (by linarith only [mem_Ioi.mp hx] : 16 ≤ x-a)).trans
    (add_le_add hv le_rfl)

end Wits.Gaussian.V14.Saving
