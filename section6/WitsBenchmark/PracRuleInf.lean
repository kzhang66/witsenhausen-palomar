/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleFlip

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def values (P : (ℝ → ℝ) → ℝ) := P '' {f | Receiver f}
def optimal (P : (ℝ → ℝ) → ℝ) := sInf (values P)
def Nonnegative (P : (ℝ → ℝ) → ℝ) := ∀ f, Receiver f → 0 ≤ P f

theorem zero_receiver : Receiver (fun _ => 0) :=
  ⟨measurable_const,fun _ => by norm_num⟩

theorem inf_below {P : (ℝ → ℝ) → ℝ} (h : Nonnegative P) (hf : Receiver f) :
    optimal P ≤ P f := by
  have hh : BddBelow (values P) := by
    refine ⟨0,?_⟩
    rintro _ ⟨g,hg,rfl⟩
    exact h g hg
  exact csInf_le hh ⟨f,hf,rfl⟩

theorem below_inf {P : (ℝ → ℝ) → ℝ} (h : ∀ f, Receiver f → x ≤ P f) :
    x ≤ optimal P := by
  apply le_csInf (show (values P).Nonempty from ⟨_,_,zero_receiver,rfl⟩)
  rintro _ ⟨g,hg,rfl⟩
  exact h g hg

theorem price_nonnegative {cs : List Piece} (hs : ∀ c ∈ cs, ValidCell c) :
    Nonnegative (aggregate priceCell cs) := by
  intro f hf
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    have hh := (hs c List.mem_cons_self).2.1
    unfold half at hh
    rw [aggregate,priceCell]
    refine add_nonneg (intervalIntegral.integral_nonneg (by linarith) ?_)
      (ih (fun d hd => hs d (List.mem_cons_of_mem _ hd)))
    intro t _
    have hn : 0 ≤ R f (branch c t) := integral_nonneg fun _ => sq_nonneg _
    unfold physical row Central.dens
    exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (add_nonneg (by positivity) hn)

theorem inf_difference {P Q : (ℝ → ℝ) → ℝ} (hq : Nonnegative Q)
    (h : ∀ f, Receiver f → |P f-Q f| ≤ B) : |optimal P - optimal Q| ≤ B := by
  have hl : BddBelow (values P) := by
    refine ⟨-B,?_⟩
    rintro _ ⟨g,hg,rfl⟩
    exact le_trans (abs_le.mp (h g hg)).1 (sub_le_self _ (hq g hg))
  rw [abs_le]
  constructor
  · have hh : optimal Q-B ≤ optimal P := by
      apply below_inf
      intro f hf
      linarith only [inf_below hq hf,(abs_le.mp (h f hf)).1]
    linarith
  have hh : optimal P-B ≤ optimal Q := by
    apply below_inf
    intro f hf
    have hi : optimal P ≤ P f := csInf_le hl ⟨f,hf,rfl⟩
    linarith only [hi,(abs_le.mp (h f hf)).2]
  linarith

theorem optimized_rule {cs : List Piece} (hs : Checked cs) :
    |optimal (aggregate estimate cs) - optimal (aggregate priceCell cs)| < 3/10^41 := by
  apply lt_of_le_of_lt _ all_cell_error
  apply inf_difference (price_nonnegative hs.2)
  intro f hf
  exact (sum_error hf.1 hf.2 hs.2).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs.1) (by unfold error;positivity))

theorem reference_quadrature :
    |optimal (aggregate estimate (doubled pieces)) - optimal (aggregate priceCell (doubled pieces))| <
      3/10^41 := optimized_rule all_reference

end Wits.Gaussian.Reference.Rule
