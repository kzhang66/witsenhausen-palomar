/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleCells0_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def aggregate (P : Piece → (ℝ → ℝ) → ℝ) : List Piece → (ℝ → ℝ) → ℝ
  | [], _ => 0
  | c::cs, f => P c f + aggregate P cs f

def Checked (cs : List Piece) : Prop := cs.length ≤ 18 ∧ ∀ c ∈ cs, ValidCell c

theorem sum_error (hm : Measurable f) (hf : ∀ t, |f t| ≤ 65)
    {cs : List Piece} (hs : ∀ c ∈ cs, ValidCell c) :
    |aggregate estimate cs f - aggregate priceCell cs f| ≤ cs.length * error (4*10^9) := by
  induction cs with
  | nil => simp [aggregate]
  | cons c cs ih =>
    rw [aggregate,aggregate,add_sub_add_comm,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (_*_)]
    exact (abs_add_le _ _).trans (add_le_add (rule_physical (hs c List.mem_cons_self) hm hf)
      (ih (fun d hd => hs d (List.mem_cons_of_mem _ hd))))

theorem full_error (hm : Measurable f) (hf : ∀ t, |f t| ≤ 65)
    {cs : List Piece} (hs : Checked cs) :
    |aggregate estimate cs f - aggregate priceCell cs f| < 3/10^41 := by
  have hl : (cs.length:ℝ) ≤ 18 := by exact_mod_cast hs.1
  exact (sum_error hm hf hs.2).trans_lt
    ((mul_le_mul_of_nonneg_right hl (by unfold error;positivity)).trans_lt all_cell_error)

def Receiver (f : ℝ → ℝ) := Measurable f ∧ ∀ t, |f t| ≤ 65

def leastValue (P : (ℝ → ℝ) → ℝ) (x : ℝ) :=
  (∃ f, Receiver f ∧ x=P f) ∧ (∀ f, Receiver f → x ≤ P f)

theorem changing_minima {P Q : (ℝ → ℝ) → ℝ}
    (hp : leastValue P x) (hq : leastValue Q y)
    (h : ∀ f, Receiver f → |P f-Q f| < B) : |x-y| < B := by
  obtain ⟨⟨p,hp,rfl⟩,h₁⟩ := hp
  obtain ⟨⟨q,hq,rfl⟩,h₂⟩ := hq
  have hl := (abs_lt.mp (h _ hp)).1
  have hr := (abs_lt.mp (h _ hq)).2
  exact abs_lt.mpr ⟨by linarith only [hl,h₂ _ hp],by linarith only [hr,h₁ _ hq]⟩

theorem refit_error {cs : List Piece} (hs : Checked cs)
    (hp : leastValue (aggregate estimate cs) x)
    (hq : leastValue (aggregate priceCell cs) y) : |x-y| < 3/10^41 :=
  changing_minima hp hq fun _ h => full_error h.1 h.2 hs

end Wits.Gaussian.Reference.Rule
