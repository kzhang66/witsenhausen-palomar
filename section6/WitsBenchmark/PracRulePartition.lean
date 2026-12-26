/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleParity
public import WitsBenchmark.PracRuleValidD

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Central

inductive Covers : ℝ → ℝ → List Piece → Prop
  | empty (a : ℝ) : Covers a a []
  | put {b : ℝ} {c : Piece} {cs : List Piece} (hc : ValidCell c) (ht : Covers c.2.1 b cs) :
      Covers c.1 b (c::cs)

def Matches (T : ℝ → ℝ) (cs : List Piece) :=
  ∀ c ∈ cs, EqOn T (branch c) (Ioo c.1 c.2.1)

def payAt (T f : ℝ → ℝ) (x : ℝ) := dens classical x * row 0.04 (R f) x (T x)

variable {c : Piece} {cs ds : List Piece} {T : ℝ → ℝ}

theorem forward (hc : ValidCell c) : c.1 < c.2.1 := by
  have hh := hc.2.1
  unfold half at hh
  linarith

theorem covers_inc (h : Covers a b cs) : a ≤ b := by
  induction h with
  | empty => exact le_rfl
  | put hc _ ih => exact (forward hc).le.trans ih

theorem covers_join (h : Covers a b cs) (k : Covers b r ds) : Covers a r (cs++ds) := by
  induction h with
  | empty => exact k
  | put hc _ ih => exact Covers.put hc (ih k)

theorem fits_in (h : Covers a b cs) (hc : c ∈ cs) : a ≤ c.1 ∧ c.2.1 ≤ b ∧ ValidCell c := by
  induction h with
  | empty => simp at hc
  | put hd ht ih =>
    rcases List.mem_cons.mp hc with he|he
    · subst c;exact ⟨le_rfl,covers_inc ht,hd⟩
    obtain ⟨h0,h1,h2⟩ := ih he
    exact ⟨(forward hd).le.trans h0,h1,h2⟩

theorem matches_choose (h : Covers a b cs) (e : ℝ) : Matches (choose e cs) cs := by
  induction h with
  | empty => intro c hc;cases hc
  | @put b d ds hd ht ih =>
    intro c hc x hx
    rcases List.mem_cons.mp hc with he|he
    · subst c;rw [choose,if_pos hx.2]
    have hh := (fits_in ht he).1
    rw [choose,if_neg (not_lt.mpr (hh.trans hx.1.le))]
    exact ih _ he hx

theorem joined_cells (h : Covers a b cs) (ht : Matches T cs)
    (hf : IntervalIntegrable (payAt T f) volume a b) :
    aggregate priceCell cs f = ∫ x in a..b, payAt T f x := by
  induction h with
  | empty => simp [aggregate]
  | @put b d ds hd hu ih =>
    have h1 := (forward hd).le
    have h2 := covers_inc hu
    have h3 := h1.trans h2
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h3] at hf
    have h4 := (intervalIntegrable_iff_integrableOn_Ioc_of_le h1).mpr
      (hf.mono_set (Ioc_subset_Ioc le_rfl h2))
    have h5 := (intervalIntegrable_iff_integrableOn_Ioc_of_le h2).mpr
      (hf.mono_set (Ioc_subset_Ioc h1 le_rfl))
    rw [aggregate,ih (fun c hc => ht _ (List.mem_cons_of_mem _ hc)) h5,
      ← intervalIntegral.integral_add_adjacent_intervals h4 h5,priceCell]
    congr 1
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ d.2.1 := by simp [ae_iff]
    filter_upwards [hne] with x hx hxs
    rw [uIoc_of_le h1] at hxs
    have he := ht d List.mem_cons_self (show x ∈ Ioo d.1 d.2.1 from
      ⟨hxs.1,lt_of_le_of_ne hxs.2 hx⟩)
    rw [physical,payAt,he]

end Wits.Gaussian.Reference.Rule
