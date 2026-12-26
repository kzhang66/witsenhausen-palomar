/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMoveCost

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

open Central
variable {T : ℝ → ℝ}

def site (i : ℤ) := (0.04:ℝ)*i
def siteMass (p : Parameters) (i : ℤ) := dens p (site i)*factor (site i)

theorem mass_sum (p : Parameters) (hw : 0 < w) (S : Finset ℤ) :
    ∑ i ∈ S, mass p w (w*i) ≤ 1 := by
  have hj (i : ℤ) (_ : i ∈ S) : Integrable (hat w (w*i)) p.source := hat_int p.source hw _
  have hh : (∫ x, ∑ i ∈ S, hat w (w*i) x ∂p.source) ≤ ∫ _ : ℝ, (1:ℝ) ∂p.source := by
    apply integral_mono (integrable_finsetSum _ hj) (integrable_const _)
    intro x
    have he := sum_two hw (f := fun _ => 1) (fun _ => zero_le_one) x S
    rw [(edge_weight hw x).1,(edge_weight hw x).2,mul_one,mul_one,← add_div,
      show right w x-x+(x-left w x)=w by unfold right;ring,div_self hw.ne'] at he
    simpa only [tabulate,mul_one] using he
  rw [integral_finsetSum _ hj,integral_const,probReal_univ,one_smul] at hh
  exact hh

theorem site_budget (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (S : Finset ℤ) {Q : ℤ → ℝ} (hQ : ∀ i ∈ S, 0 ≤ Q i ∧ Q i ≤ siteMass p i) :
    ∑ i ∈ S, Q i ≤ 1 ∧
    ∑ i ∈ S, Q i*Remote.score p T (p.fit T) (site i) ≤ p.optimum+0.04*0.04^2/6 := by
  have hh (i : ℤ) (hi : i ∈ S) : Q i ≤ mass p 0.04 (0.04*i) :=
    (hQ i hi).2.trans (mass_site hs (site i))
  have he := interpolation ht (by norm_num : (0:ℝ) < 0.04) S
  rw [hk] at he
  exact ⟨(Finset.sum_le_sum hh).trans (mass_sum p (by norm_num) S),
    le_trans (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hh i hi)
      (Central.nonnegative p T (site i))) he⟩

def Quote (x m : ℝ) (f : ℝ → ℝ) :=
    (∃ W a : ℝ, Local.poly W |x-a| ≤ m ∧ f = roundedG W a x) ∨
    (∃ r a : ℝ, profileD r |x-a| ≤ m ∧ f = roundedD r a x) ∨
    (∃ c : ℝ, c ≤ m ∧ f = fun _ => c)

theorem quote_avg (h : Quote x m f) :
    Integrable f uniform ∧ (∫ t, f t ∂uniform) ≤ m + 0.04*0.04^2/4 := by
  rcases h with ⟨W,a,he,rfl⟩|⟨r,a,he,rfl⟩|⟨c,he,rfl⟩
  · exact ⟨(move_g W a x).1,(move_g W a x).2.trans (by linarith)⟩
  · exact ⟨(move_d r a x).1,(move_d r a x).2.trans (by linarith)⟩
  exact ⟨integrable_const _,by rw [integral_const,probReal_univ,one_smul];linarith⟩

end Wits.Gaussian.Local.Sites
