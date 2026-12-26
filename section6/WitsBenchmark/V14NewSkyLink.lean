/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockCore_M
public import WitsBenchmark.PracRiseTable

@[expose] public section

namespace Wits.Gaussian.Local.Low.Rise.Out
set_option maxRecDepth 50000
set_option maxHeartbeats 700000000
set_option Elab.async false

def attempt (w : Small.Attempt) : Attempt := ⟨w.z,w.c,w.allL,w.farL⟩
def band (u : Band) : Small.Band := ⟨u.base,u.k,u.l,u.j⟩

theorem amount (u : Band) (w : Small.Attempt) (k : Nat) :
    sumCell u (attempt w) k = Small.sumCell (band u) w k := rfl

theorem sum_amount (u : Band) (w : Small.Attempt) (k : Nat) :
    sumTop u (attempt w) k = Small.sumTop (band u) w k := by
  unfold sumTop Small.sumTop
  rw [funext (amount u w)]

theorem point (u : Band) (w : Small.Attempt) :
    accept u (attempt w) = Small.accept (band u) w := by
  unfold accept Small.accept
  rw [sum_amount]
  rfl

theorem grid (u : Band) (w : List Small.Attempt) (t : w.all (Small.accept (band u)) = true) :
    (w.map attempt).all (accept u) = true := by
  rw [List.all_map]
  have eq : accept u ∘ attempt = Small.accept (band u) := funext (point u)
  rwa [eq]

end Wits.Gaussian.Local.Low.Rise.Out
