/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockReceipt

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

variable {ps : List Head} {ls rs : List ℕ}

theorem unpack_all (hg : Well ps) (hl : ps.length ≤ 864) (t n : ℕ) :
    unpack n (coded ps t n) = (portion (totalD ps) t n,portion (totalE ps) t n,
      portion (totalP ps) t n,0) := by
  induction n generalizing t with
  | zero => simp [portion,unpack,coded]
  | succ n ih =>
    obtain ⟨ha,hb,hc⟩ := next_digits hg hl t n
    simp only [unpack,ha,hb,hc,cut_tail hg hl,ih,portion_head]
    rfl

structure Answers (ps : List Head) (t b d s f : ℕ) : Prop where
  density : d = portion (totalD ps) t b
  second : s = portion (totalE ps) t b
  proj : f = portion (totalP ps) t b

theorem block_sound {s f : ℕ} (hg : Well ps) (hl : ps.length ≤ 864)
    (hv : verify b t ps ls rs = (d,s,f,0)) :
    (EastAll ps t ls → EastAll ps (t+b) rs) ∧
    (WestAll ps (t+b) rs → WestAll ps t ls) ∧
    (EastAll ps t ls → WestAll ps (t+b) rs → Answers ps t b d s f) := by
  have hh := blocks_agree hg (passes hv)
  refine ⟨hh.1,hh.2.1,?_⟩
  intro hx hy
  rw [verify,hh.2.2 hx hy,encode_linear,unpack_all hg hl] at hv
  simp only [Prod.mk.injEq,and_true] at hv
  exact ⟨hv.1.symm,hv.2.1.symm,hv.2.2.symm⟩

theorem join_answers {s f g k r : ℕ} (h : Answers ps t b d s f)
    (hh : Answers ps (t+b) n g k r) : Answers ps t (b+n) (d+g) (s+k) (f+r) := by
  constructor
  · rw [portion_join,h.density,hh.density]
  · rw [portion_join,h.second,hh.second]
  rw [portion_join,h.proj,hh.proj]

end Wits.Gaussian.Reference.Rule.Block
