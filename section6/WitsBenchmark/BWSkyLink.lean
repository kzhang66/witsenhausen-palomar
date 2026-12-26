/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14NewSkyLink
public import WitsBenchmark.BWSky

@[expose] public section

/-! The same fast test for the second copy `Rise.Small.accept` of the definition. -/
namespace BW.Sky
open Wits.Gaussian.Local.Low.Rise
theorem small_of {u : Small.Band} {A : List Small.Attempt} (h : tests ⟨u.base,u.k,u.l,u.j⟩ (A.map Out.attempt) = true) :
    A.all (Small.accept u) = true := by
  have k := all_of h
  rw [List.all_map] at k
  have e : accept ⟨u.base,u.k,u.l,u.j⟩ ∘ Out.attempt = Small.accept u := funext fun w => Out.point ⟨u.base,u.k,u.l,u.j⟩ w
  rwa [e] at k
end BW.Sky
