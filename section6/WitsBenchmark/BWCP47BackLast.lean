/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee0
public import WitsBenchmark.BWVerify
public import WitsBenchmark.V14CP46BackCore

@[expose] public section

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast0_40_101 : ∀ u : Fin 5, Verify 40 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 40 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 40 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 40 6 101 5 5513 (by decide +kernel)
theorem checkBackLast0_40_106 : ∀ u : Fin 5, Verify 40 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 40 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 40 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 40 6 106 5 5513 (by decide +kernel)
theorem checkBackLast0_40_111 : ∀ u : Fin 5, Verify 40 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 40 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 40 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 40 6 111 5 5513 (by decide +kernel)
theorem checkBackLast0_41_101 : ∀ u : Fin 5, Verify 41 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 41 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 41 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 41 6 101 5 5513 (by decide +kernel)
theorem checkBackLast0_41_106 : ∀ u : Fin 5, Verify 41 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 41 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 41 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 41 6 106 5 5513 (by decide +kernel)
theorem checkBackLast0_41_111 : ∀ u : Fin 5, Verify 41 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 41 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 41 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 41 6 111 5 5513 (by decide +kernel)
theorem checkBackLast0_42_101 : ∀ u : Fin 5, Verify 42 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 42 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 42 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 42 6 101 5 5513 (by decide +kernel)
theorem checkBackLast0_42_106 : ∀ u : Fin 5, Verify 42 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 42 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 42 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 42 6 106 5 5513 (by decide +kernel)
theorem checkBackLast0_42_111 : ∀ u : Fin 5, Verify 42 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 42 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 42 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 42 6 111 5 5513 (by decide +kernel)
theorem checkBackLast0_43_101 : ∀ u : Fin 5, Verify 43 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 43 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 43 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 43 6 101 5 5513 (by decide +kernel)
theorem checkBackLast0_43_106 : ∀ u : Fin 5, Verify 43 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 43 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 43 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 43 6 106 5 5513 (by decide +kernel)
theorem checkBackLast0_43_111 : ∀ u : Fin 5, Verify 43 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 43 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 43 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 43 6 111 5 5513 (by decide +kernel)
theorem checkBackLast0_44_101 : ∀ u : Fin 5, Verify 44 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 44 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 44 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 44 6 101 5 5513 (by decide +kernel)
theorem checkBackLast0_44_106 : ∀ u : Fin 5, Verify 44 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 44 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 44 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 44 6 106 5 5513 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast0_44_111 : ∀ u : Fin 5, Verify 44 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 44 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 44 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 44 6 111 5 5513 (by decide +kernel)
theorem checkBackLast0_45_101 : ∀ u : Fin 5, Verify 45 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 45 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 45 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 45 6 101 5 5513 (by decide +kernel)
theorem checkBackLast0_45_106 : ∀ u : Fin 5, Verify 45 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 45 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 45 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 45 6 106 5 5513 (by decide +kernel)
theorem checkBackLast0_45_111 : ∀ u : Fin 5, Verify 45 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 45 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 45 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 45 6 111 5 5513 (by decide +kernel)
theorem checkBackLast0_46_101 : ∀ u : Fin 5, Verify 46 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 46 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 46 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 46 6 101 5 5513 (by decide +kernel)
theorem checkBackLast0_46_106 : ∀ u : Fin 5, Verify 46 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 46 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 46 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 46 6 106 5 5513 (by decide +kernel)
theorem checkBackLast0_46_111 : ∀ u : Fin 5, Verify 46 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 46 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 46 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 46 6 111 5 5513 (by decide +kernel)
theorem checkBackLast0_47_101 : ∀ u : Fin 5, Verify 47 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 47 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 47 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 47 6 101 5 5513 (by decide +kernel)
theorem checkBackLast0_47_106 : ∀ u : Fin 5, Verify 47 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 47 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 47 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 47 6 106 5 5513 (by decide +kernel)
theorem checkBackLast0_47_111 : ∀ u : Fin 5, Verify 47 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 47 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 47 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 47 6 111 5 5513 (by decide +kernel)
theorem checkBackLast0_48_101 : ∀ u : Fin 5, Verify 48 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 48 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 48 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 48 6 101 5 5513 (by decide +kernel)
theorem checkBackLast0_48_106 : ∀ u : Fin 5, Verify 48 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 48 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 48 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 48 6 106 5 5513 (by decide +kernel)
theorem checkBackLast0_48_111 : ∀ u : Fin 5, Verify 48 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 48 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 48 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 48 6 111 5 5513 (by decide +kernel)
theorem checkBackLast0_49_101 : ∀ u : Fin 5, Verify 49 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 49 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 49 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 49 6 101 5 5513 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast0_49_106 : ∀ u : Fin 5, Verify 49 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 49 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 49 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 49 6 106 5 5513 (by decide +kernel)
theorem checkBackLast0_49_111 : ∀ u : Fin 5, Verify 49 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 49 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 49 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 49 6 111 5 5513 (by decide +kernel)
theorem checkBackLast0_50_101 : ∀ u : Fin 5, Verify 50 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 50 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 50 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 50 6 101 5 5513 (by decide +kernel)
theorem checkBackLast0_50_106 : ∀ u : Fin 5, Verify 50 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 50 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 50 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 50 6 106 5 5513 (by decide +kernel)
theorem checkBackLast0_50_111 : ∀ u : Fin 5, Verify 50 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 50 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 50 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 50 6 111 5 5513 (by decide +kernel)
theorem checkBackLast0_51_101 : ∀ u : Fin 5, Verify 51 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 51 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 51 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 51 6 101 5 5513 (by decide +kernel)
theorem checkBackLast0_51_106 : ∀ u : Fin 5, Verify 51 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 51 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 51 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 51 6 106 5 5513 (by decide +kernel)
theorem checkBackLast0_51_111 : ∀ u : Fin 5, Verify 51 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 51 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 51 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 51 6 111 5 5513 (by decide +kernel)
theorem checkBackLast0_52_101 : ∀ u : Fin 5, Verify 52 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 52 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 52 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 52 6 101 5 5513 (by decide +kernel)
theorem checkBackLast0_52_106 : ∀ u : Fin 5, Verify 52 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 52 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 52 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 52 6 106 5 5513 (by decide +kernel)
theorem checkBackLast0_52_111 : ∀ u : Fin 5, Verify 52 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 52 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 52 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 52 6 111 5 5513 (by decide +kernel)
theorem checkBackLast0_53_101 : ∀ u : Fin 5, Verify 53 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 53 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 53 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 53 6 101 5 5513 (by decide +kernel)
theorem checkBackLast0_53_106 : ∀ u : Fin 5, Verify 53 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 53 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 53 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 53 6 106 5 5513 (by decide +kernel)
theorem checkBackLast0_53_111 : ∀ u : Fin 5, Verify 53 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 53 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 53 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 53 6 111 5 5513 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast0_54_101 : ∀ u : Fin 5, Verify 54 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 54 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 54 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 54 6 101 5 5513 (by decide +kernel)
theorem checkBackLast0_54_106 : ∀ u : Fin 5, Verify 54 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 54 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 54 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 54 6 106 5 5513 (by decide +kernel)
theorem checkBackLast0_54_111 : ∀ u : Fin 5, Verify 54 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 54 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 54 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 54 6 111 5 5513 (by decide +kernel)
theorem checkBackLast0_55_101 : ∀ u : Fin 5, Verify 55 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 55 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 55 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 55 6 101 5 5513 (by decide +kernel)
theorem checkBackLast0_55_106 : ∀ u : Fin 5, Verify 55 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 55 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 55 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 55 6 106 5 5513 (by decide +kernel)
theorem checkBackLast0_55_111 : ∀ u : Fin 5, Verify 55 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 55 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 55 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 55 6 111 5 5513 (by decide +kernel)
theorem checkBackLast0_56_101 : ∀ u : Fin 5, Verify 56 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 56 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 56 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 56 6 101 5 5513 (by decide +kernel)
theorem checkBackLast0_56_106 : ∀ u : Fin 5, Verify 56 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 56 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 56 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 56 6 106 5 5513 (by decide +kernel)
theorem checkBackLast0_56_111 : ∀ u : Fin 5, Verify 56 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 56 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 56 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 56 6 111 5 5513 (by decide +kernel)
theorem checkBackLast0_57_101 : ∀ u : Fin 5, Verify 57 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 57 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 57 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 57 6 101 5 5513 (by decide +kernel)
theorem checkBackLast0_57_106 : ∀ u : Fin 5, Verify 57 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 57 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 57 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 57 6 106 5 5513 (by decide +kernel)
theorem checkBackLast0_57_111 : ∀ u : Fin 5, Verify 57 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 57 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 57 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 57 6 111 5 5513 (by decide +kernel)
theorem checkBackLast0_58_101 : ∀ u : Fin 5, Verify 58 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 58 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 58 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 58 6 101 5 5513 (by decide +kernel)
theorem checkBackLast0_58_106 : ∀ u : Fin 5, Verify 58 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 58 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 58 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 58 6 106 5 5513 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast0_58_111 : ∀ u : Fin 5, Verify 58 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 58 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 58 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 58 6 111 5 5513 (by decide +kernel)
theorem checkBackLast0_59_101 : ∀ u : Fin 5, Verify 59 6 (101+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 59 (101+u.val)) ((fun s j => 171+(15*s+7*j)/10) 59 (101+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 59 6 101 5 5513 (by decide +kernel)
theorem checkBackLast0_59_106 : ∀ u : Fin 5, Verify 59 6 (106+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 59 (106+u.val)) ((fun s j => 171+(15*s+7*j)/10) 59 (106+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 59 6 106 5 5513 (by decide +kernel)
theorem checkBackLast0_59_111 : ∀ u : Fin 5, Verify 59 6 (111+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 59 (111+u.val)) ((fun s j => 171+(15*s+7*j)/10) 59 (111+u.val)) 5513 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 59 6 111 5 5513 (by decide +kernel)
theorem checkBackLast1_40_116 : ∀ u : Fin 5, Verify 40 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 40 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 40 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 40 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_40_121 : ∀ u : Fin 5, Verify 40 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 40 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 40 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 40 6 121 5 5340 (by decide +kernel)
theorem checkBackLast1_40_126 : ∀ u : Fin 5, Verify 40 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 40 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 40 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 40 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_40_131 : ∀ u : Fin 5, Verify 40 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 40 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 40 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 40 6 131 5 5340 (by decide +kernel)
theorem checkBackLast1_40_136 : ∀ u : Fin 5, Verify 40 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 40 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 40 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 40 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_40_141 : ∀ u : Fin 5, Verify 40 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 40 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 40 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 40 6 141 5 5340 (by decide +kernel)
theorem checkBackLast1_41_116 : ∀ u : Fin 5, Verify 41 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 41 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 41 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 41 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_41_121 : ∀ u : Fin 5, Verify 41 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 41 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 41 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 41 6 121 5 5340 (by decide +kernel)
theorem checkBackLast1_41_126 : ∀ u : Fin 5, Verify 41 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 41 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 41 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 41 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_41_131 : ∀ u : Fin 5, Verify 41 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 41 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 41 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 41 6 131 5 5340 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast1_41_136 : ∀ u : Fin 5, Verify 41 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 41 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 41 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 41 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_41_141 : ∀ u : Fin 5, Verify 41 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 41 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 41 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 41 6 141 5 5340 (by decide +kernel)
theorem checkBackLast1_42_116 : ∀ u : Fin 5, Verify 42 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 42 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 42 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 42 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_42_121 : ∀ u : Fin 5, Verify 42 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 42 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 42 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 42 6 121 5 5340 (by decide +kernel)
theorem checkBackLast1_42_126 : ∀ u : Fin 5, Verify 42 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 42 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 42 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 42 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_42_131 : ∀ u : Fin 5, Verify 42 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 42 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 42 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 42 6 131 5 5340 (by decide +kernel)
theorem checkBackLast1_42_136 : ∀ u : Fin 5, Verify 42 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 42 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 42 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 42 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_42_141 : ∀ u : Fin 5, Verify 42 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 42 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 42 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 42 6 141 5 5340 (by decide +kernel)
theorem checkBackLast1_43_116 : ∀ u : Fin 5, Verify 43 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 43 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 43 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 43 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_43_121 : ∀ u : Fin 5, Verify 43 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 43 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 43 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 43 6 121 5 5340 (by decide +kernel)
theorem checkBackLast1_43_126 : ∀ u : Fin 5, Verify 43 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 43 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 43 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 43 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_43_131 : ∀ u : Fin 5, Verify 43 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 43 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 43 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 43 6 131 5 5340 (by decide +kernel)
theorem checkBackLast1_43_136 : ∀ u : Fin 5, Verify 43 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 43 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 43 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 43 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_43_141 : ∀ u : Fin 5, Verify 43 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 43 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 43 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 43 6 141 5 5340 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast1_44_116 : ∀ u : Fin 5, Verify 44 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 44 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 44 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 44 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_44_121 : ∀ u : Fin 5, Verify 44 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 44 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 44 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 44 6 121 5 5340 (by decide +kernel)
theorem checkBackLast1_44_126 : ∀ u : Fin 5, Verify 44 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 44 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 44 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 44 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_44_131 : ∀ u : Fin 5, Verify 44 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 44 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 44 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 44 6 131 5 5340 (by decide +kernel)
theorem checkBackLast1_44_136 : ∀ u : Fin 5, Verify 44 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 44 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 44 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 44 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_44_141 : ∀ u : Fin 5, Verify 44 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 44 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 44 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 44 6 141 5 5340 (by decide +kernel)
theorem checkBackLast1_45_116 : ∀ u : Fin 5, Verify 45 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 45 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 45 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 45 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_45_121 : ∀ u : Fin 5, Verify 45 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 45 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 45 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 45 6 121 5 5340 (by decide +kernel)
theorem checkBackLast1_45_126 : ∀ u : Fin 5, Verify 45 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 45 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 45 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 45 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_45_131 : ∀ u : Fin 5, Verify 45 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 45 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 45 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 45 6 131 5 5340 (by decide +kernel)
theorem checkBackLast1_45_136 : ∀ u : Fin 5, Verify 45 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 45 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 45 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 45 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_45_141 : ∀ u : Fin 5, Verify 45 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 45 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 45 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 45 6 141 5 5340 (by decide +kernel)
theorem checkBackLast1_46_116 : ∀ u : Fin 5, Verify 46 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 46 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 46 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 46 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_46_121 : ∀ u : Fin 5, Verify 46 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 46 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 46 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 46 6 121 5 5340 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast1_46_126 : ∀ u : Fin 5, Verify 46 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 46 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 46 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 46 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_46_131 : ∀ u : Fin 5, Verify 46 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 46 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 46 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 46 6 131 5 5340 (by decide +kernel)
theorem checkBackLast1_46_136 : ∀ u : Fin 5, Verify 46 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 46 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 46 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 46 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_46_141 : ∀ u : Fin 5, Verify 46 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 46 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 46 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 46 6 141 5 5340 (by decide +kernel)
theorem checkBackLast1_47_116 : ∀ u : Fin 5, Verify 47 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 47 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 47 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 47 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_47_121 : ∀ u : Fin 5, Verify 47 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 47 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 47 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 47 6 121 5 5340 (by decide +kernel)
theorem checkBackLast1_47_126 : ∀ u : Fin 5, Verify 47 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 47 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 47 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 47 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_47_131 : ∀ u : Fin 5, Verify 47 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 47 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 47 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 47 6 131 5 5340 (by decide +kernel)
theorem checkBackLast1_47_136 : ∀ u : Fin 5, Verify 47 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 47 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 47 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 47 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_47_141 : ∀ u : Fin 5, Verify 47 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 47 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 47 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 47 6 141 5 5340 (by decide +kernel)
theorem checkBackLast1_48_116 : ∀ u : Fin 5, Verify 48 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 48 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 48 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 48 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_48_121 : ∀ u : Fin 5, Verify 48 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 48 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 48 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 48 6 121 5 5340 (by decide +kernel)
theorem checkBackLast1_48_126 : ∀ u : Fin 5, Verify 48 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 48 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 48 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 48 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_48_131 : ∀ u : Fin 5, Verify 48 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 48 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 48 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 48 6 131 5 5340 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast1_48_136 : ∀ u : Fin 5, Verify 48 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 48 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 48 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 48 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_48_141 : ∀ u : Fin 5, Verify 48 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 48 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 48 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 48 6 141 5 5340 (by decide +kernel)
theorem checkBackLast1_49_116 : ∀ u : Fin 5, Verify 49 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 49 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 49 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 49 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_49_121 : ∀ u : Fin 5, Verify 49 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 49 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 49 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 49 6 121 5 5340 (by decide +kernel)
theorem checkBackLast1_49_126 : ∀ u : Fin 5, Verify 49 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 49 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 49 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 49 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_49_131 : ∀ u : Fin 5, Verify 49 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 49 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 49 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 49 6 131 5 5340 (by decide +kernel)
theorem checkBackLast1_49_136 : ∀ u : Fin 5, Verify 49 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 49 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 49 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 49 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_49_141 : ∀ u : Fin 5, Verify 49 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 49 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 49 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 49 6 141 5 5340 (by decide +kernel)
theorem checkBackLast1_50_116 : ∀ u : Fin 5, Verify 50 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 50 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 50 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 50 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_50_121 : ∀ u : Fin 5, Verify 50 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 50 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 50 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 50 6 121 5 5340 (by decide +kernel)
theorem checkBackLast1_50_126 : ∀ u : Fin 5, Verify 50 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 50 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 50 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 50 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_50_131 : ∀ u : Fin 5, Verify 50 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 50 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 50 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 50 6 131 5 5340 (by decide +kernel)
theorem checkBackLast1_50_136 : ∀ u : Fin 5, Verify 50 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 50 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 50 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 50 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_50_141 : ∀ u : Fin 5, Verify 50 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 50 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 50 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 50 6 141 5 5340 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast1_51_116 : ∀ u : Fin 5, Verify 51 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 51 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 51 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 51 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_51_121 : ∀ u : Fin 5, Verify 51 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 51 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 51 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 51 6 121 5 5340 (by decide +kernel)
theorem checkBackLast1_51_126 : ∀ u : Fin 5, Verify 51 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 51 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 51 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 51 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_51_131 : ∀ u : Fin 5, Verify 51 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 51 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 51 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 51 6 131 5 5340 (by decide +kernel)
theorem checkBackLast1_51_136 : ∀ u : Fin 5, Verify 51 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 51 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 51 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 51 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_51_141 : ∀ u : Fin 5, Verify 51 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 51 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 51 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 51 6 141 5 5340 (by decide +kernel)
theorem checkBackLast1_52_116 : ∀ u : Fin 5, Verify 52 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 52 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 52 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 52 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_52_121 : ∀ u : Fin 5, Verify 52 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 52 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 52 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 52 6 121 5 5340 (by decide +kernel)
theorem checkBackLast1_52_126 : ∀ u : Fin 5, Verify 52 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 52 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 52 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 52 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_52_131 : ∀ u : Fin 5, Verify 52 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 52 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 52 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 52 6 131 5 5340 (by decide +kernel)
theorem checkBackLast1_52_136 : ∀ u : Fin 5, Verify 52 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 52 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 52 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 52 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_52_141 : ∀ u : Fin 5, Verify 52 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 52 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 52 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 52 6 141 5 5340 (by decide +kernel)
theorem checkBackLast1_53_116 : ∀ u : Fin 5, Verify 53 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 53 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 53 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 53 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_53_121 : ∀ u : Fin 5, Verify 53 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 53 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 53 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 53 6 121 5 5340 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast1_53_126 : ∀ u : Fin 5, Verify 53 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 53 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 53 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 53 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_53_131 : ∀ u : Fin 5, Verify 53 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 53 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 53 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 53 6 131 5 5340 (by decide +kernel)
theorem checkBackLast1_53_136 : ∀ u : Fin 5, Verify 53 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 53 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 53 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 53 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_53_141 : ∀ u : Fin 5, Verify 53 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 53 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 53 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 53 6 141 5 5340 (by decide +kernel)
theorem checkBackLast1_54_116 : ∀ u : Fin 5, Verify 54 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 54 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 54 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 54 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_54_121 : ∀ u : Fin 5, Verify 54 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 54 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 54 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 54 6 121 5 5340 (by decide +kernel)
theorem checkBackLast1_54_126 : ∀ u : Fin 5, Verify 54 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 54 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 54 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 54 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_54_131 : ∀ u : Fin 5, Verify 54 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 54 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 54 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 54 6 131 5 5340 (by decide +kernel)
theorem checkBackLast1_54_136 : ∀ u : Fin 5, Verify 54 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 54 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 54 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 54 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_54_141 : ∀ u : Fin 5, Verify 54 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 54 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 54 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 54 6 141 5 5340 (by decide +kernel)
theorem checkBackLast1_55_116 : ∀ u : Fin 5, Verify 55 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 55 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 55 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 55 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_55_121 : ∀ u : Fin 5, Verify 55 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 55 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 55 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 55 6 121 5 5340 (by decide +kernel)
theorem checkBackLast1_55_126 : ∀ u : Fin 5, Verify 55 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 55 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 55 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 55 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_55_131 : ∀ u : Fin 5, Verify 55 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 55 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 55 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 55 6 131 5 5340 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast1_55_136 : ∀ u : Fin 5, Verify 55 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 55 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 55 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 55 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_55_141 : ∀ u : Fin 5, Verify 55 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 55 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 55 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 55 6 141 5 5340 (by decide +kernel)
theorem checkBackLast1_56_116 : ∀ u : Fin 5, Verify 56 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 56 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 56 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 56 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_56_121 : ∀ u : Fin 5, Verify 56 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 56 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 56 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 56 6 121 5 5340 (by decide +kernel)
theorem checkBackLast1_56_126 : ∀ u : Fin 5, Verify 56 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 56 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 56 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 56 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_56_131 : ∀ u : Fin 5, Verify 56 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 56 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 56 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 56 6 131 5 5340 (by decide +kernel)
theorem checkBackLast1_56_136 : ∀ u : Fin 5, Verify 56 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 56 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 56 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 56 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_56_141 : ∀ u : Fin 5, Verify 56 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 56 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 56 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 56 6 141 5 5340 (by decide +kernel)
theorem checkBackLast1_57_116 : ∀ u : Fin 5, Verify 57 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 57 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 57 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 57 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_57_121 : ∀ u : Fin 5, Verify 57 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 57 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 57 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 57 6 121 5 5340 (by decide +kernel)
theorem checkBackLast1_57_126 : ∀ u : Fin 5, Verify 57 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 57 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 57 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 57 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_57_131 : ∀ u : Fin 5, Verify 57 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 57 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 57 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 57 6 131 5 5340 (by decide +kernel)
theorem checkBackLast1_57_136 : ∀ u : Fin 5, Verify 57 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 57 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 57 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 57 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_57_141 : ∀ u : Fin 5, Verify 57 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 57 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 57 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 57 6 141 5 5340 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast1_58_116 : ∀ u : Fin 5, Verify 58 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 58 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 58 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 58 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_58_121 : ∀ u : Fin 5, Verify 58 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 58 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 58 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 58 6 121 5 5340 (by decide +kernel)
theorem checkBackLast1_58_126 : ∀ u : Fin 5, Verify 58 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 58 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 58 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 58 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_58_131 : ∀ u : Fin 5, Verify 58 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 58 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 58 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 58 6 131 5 5340 (by decide +kernel)
theorem checkBackLast1_58_136 : ∀ u : Fin 5, Verify 58 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 58 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 58 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 58 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_58_141 : ∀ u : Fin 5, Verify 58 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 58 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 58 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 58 6 141 5 5340 (by decide +kernel)
theorem checkBackLast1_59_116 : ∀ u : Fin 5, Verify 59 6 (116+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 59 (116+u.val)) ((fun s j => 171+(15*s+7*j)/10) 59 (116+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 59 6 116 5 5340 (by decide +kernel)
theorem checkBackLast1_59_121 : ∀ u : Fin 5, Verify 59 6 (121+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 59 (121+u.val)) ((fun s j => 171+(15*s+7*j)/10) 59 (121+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 59 6 121 5 5340 (by decide +kernel)
theorem checkBackLast1_59_126 : ∀ u : Fin 5, Verify 59 6 (126+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 59 (126+u.val)) ((fun s j => 171+(15*s+7*j)/10) 59 (126+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 59 6 126 5 5340 (by decide +kernel)
theorem checkBackLast1_59_131 : ∀ u : Fin 5, Verify 59 6 (131+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 59 (131+u.val)) ((fun s j => 171+(15*s+7*j)/10) 59 (131+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 59 6 131 5 5340 (by decide +kernel)
theorem checkBackLast1_59_136 : ∀ u : Fin 5, Verify 59 6 (136+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 59 (136+u.val)) ((fun s j => 171+(15*s+7*j)/10) 59 (136+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 59 6 136 5 5340 (by decide +kernel)
theorem checkBackLast1_59_141 : ∀ u : Fin 5, Verify 59 6 (141+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 59 (141+u.val)) ((fun s j => 171+(15*s+7*j)/10) 59 (141+u.val)) 5340 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 59 6 141 5 5340 (by decide +kernel)
theorem checkBackLast2_40_146 : ∀ u : Fin 5, Verify 40 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 40 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 40 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 40 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_40_151 : ∀ u : Fin 5, Verify 40 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 40 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 40 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 40 6 151 5 5013 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast2_40_156 : ∀ u : Fin 5, Verify 40 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 40 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 40 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 40 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_40_161 : ∀ u : Fin 5, Verify 40 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 40 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 40 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 40 6 161 5 5013 (by decide +kernel)
theorem checkBackLast2_40_166 : ∀ u : Fin 5, Verify 40 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 40 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 40 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 40 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_40_171 : ∀ u : Fin 5, Verify 40 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 40 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 40 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 40 6 171 5 5013 (by decide +kernel)
theorem checkBackLast2_40_176 : ∀ u : Fin 5, Verify 40 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 40 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 40 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 40 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_40_181 : ∀ u : Fin 5, Verify 40 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 40 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 40 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 40 6 181 5 5013 (by decide +kernel)
theorem checkBackLast2_41_146 : ∀ u : Fin 5, Verify 41 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 41 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 41 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 41 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_41_151 : ∀ u : Fin 5, Verify 41 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 41 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 41 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 41 6 151 5 5013 (by decide +kernel)
theorem checkBackLast2_41_156 : ∀ u : Fin 5, Verify 41 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 41 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 41 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 41 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_41_161 : ∀ u : Fin 5, Verify 41 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 41 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 41 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 41 6 161 5 5013 (by decide +kernel)
theorem checkBackLast2_41_166 : ∀ u : Fin 5, Verify 41 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 41 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 41 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 41 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_41_171 : ∀ u : Fin 5, Verify 41 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 41 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 41 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 41 6 171 5 5013 (by decide +kernel)
theorem checkBackLast2_41_176 : ∀ u : Fin 5, Verify 41 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 41 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 41 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 41 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_41_181 : ∀ u : Fin 5, Verify 41 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 41 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 41 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 41 6 181 5 5013 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast2_42_146 : ∀ u : Fin 5, Verify 42 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 42 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 42 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 42 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_42_151 : ∀ u : Fin 5, Verify 42 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 42 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 42 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 42 6 151 5 5013 (by decide +kernel)
theorem checkBackLast2_42_156 : ∀ u : Fin 5, Verify 42 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 42 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 42 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 42 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_42_161 : ∀ u : Fin 5, Verify 42 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 42 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 42 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 42 6 161 5 5013 (by decide +kernel)
theorem checkBackLast2_42_166 : ∀ u : Fin 5, Verify 42 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 42 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 42 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 42 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_42_171 : ∀ u : Fin 5, Verify 42 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 42 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 42 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 42 6 171 5 5013 (by decide +kernel)
theorem checkBackLast2_42_176 : ∀ u : Fin 5, Verify 42 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 42 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 42 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 42 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_42_181 : ∀ u : Fin 5, Verify 42 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 42 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 42 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 42 6 181 5 5013 (by decide +kernel)
theorem checkBackLast2_43_146 : ∀ u : Fin 5, Verify 43 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 43 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 43 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 43 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_43_151 : ∀ u : Fin 5, Verify 43 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 43 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 43 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 43 6 151 5 5013 (by decide +kernel)
theorem checkBackLast2_43_156 : ∀ u : Fin 5, Verify 43 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 43 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 43 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 43 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_43_161 : ∀ u : Fin 5, Verify 43 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 43 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 43 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 43 6 161 5 5013 (by decide +kernel)
theorem checkBackLast2_43_166 : ∀ u : Fin 5, Verify 43 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 43 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 43 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 43 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_43_171 : ∀ u : Fin 5, Verify 43 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 43 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 43 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 43 6 171 5 5013 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast2_43_176 : ∀ u : Fin 5, Verify 43 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 43 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 43 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 43 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_43_181 : ∀ u : Fin 5, Verify 43 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 43 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 43 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 43 6 181 5 5013 (by decide +kernel)
theorem checkBackLast2_44_146 : ∀ u : Fin 5, Verify 44 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 44 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 44 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 44 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_44_151 : ∀ u : Fin 5, Verify 44 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 44 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 44 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 44 6 151 5 5013 (by decide +kernel)
theorem checkBackLast2_44_156 : ∀ u : Fin 5, Verify 44 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 44 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 44 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 44 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_44_161 : ∀ u : Fin 5, Verify 44 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 44 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 44 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 44 6 161 5 5013 (by decide +kernel)
theorem checkBackLast2_44_166 : ∀ u : Fin 5, Verify 44 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 44 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 44 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 44 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_44_171 : ∀ u : Fin 5, Verify 44 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 44 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 44 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 44 6 171 5 5013 (by decide +kernel)
theorem checkBackLast2_44_176 : ∀ u : Fin 5, Verify 44 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 44 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 44 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 44 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_44_181 : ∀ u : Fin 5, Verify 44 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 44 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 44 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 44 6 181 5 5013 (by decide +kernel)
theorem checkBackLast2_45_146 : ∀ u : Fin 5, Verify 45 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 45 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 45 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 45 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_45_151 : ∀ u : Fin 5, Verify 45 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 45 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 45 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 45 6 151 5 5013 (by decide +kernel)
theorem checkBackLast2_45_156 : ∀ u : Fin 5, Verify 45 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 45 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 45 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 45 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_45_161 : ∀ u : Fin 5, Verify 45 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 45 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 45 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 45 6 161 5 5013 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast2_45_166 : ∀ u : Fin 5, Verify 45 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 45 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 45 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 45 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_45_171 : ∀ u : Fin 5, Verify 45 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 45 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 45 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 45 6 171 5 5013 (by decide +kernel)
theorem checkBackLast2_45_176 : ∀ u : Fin 5, Verify 45 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 45 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 45 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 45 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_45_181 : ∀ u : Fin 5, Verify 45 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 45 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 45 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 45 6 181 5 5013 (by decide +kernel)
theorem checkBackLast2_46_146 : ∀ u : Fin 5, Verify 46 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 46 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 46 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 46 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_46_151 : ∀ u : Fin 5, Verify 46 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 46 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 46 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 46 6 151 5 5013 (by decide +kernel)
theorem checkBackLast2_46_156 : ∀ u : Fin 5, Verify 46 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 46 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 46 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 46 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_46_161 : ∀ u : Fin 5, Verify 46 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 46 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 46 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 46 6 161 5 5013 (by decide +kernel)
theorem checkBackLast2_46_166 : ∀ u : Fin 5, Verify 46 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 46 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 46 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 46 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_46_171 : ∀ u : Fin 5, Verify 46 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 46 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 46 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 46 6 171 5 5013 (by decide +kernel)
theorem checkBackLast2_46_176 : ∀ u : Fin 5, Verify 46 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 46 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 46 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 46 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_46_181 : ∀ u : Fin 5, Verify 46 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 46 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 46 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 46 6 181 5 5013 (by decide +kernel)
theorem checkBackLast2_47_146 : ∀ u : Fin 5, Verify 47 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 47 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 47 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 47 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_47_151 : ∀ u : Fin 5, Verify 47 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 47 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 47 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 47 6 151 5 5013 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast2_47_156 : ∀ u : Fin 5, Verify 47 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 47 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 47 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 47 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_47_161 : ∀ u : Fin 5, Verify 47 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 47 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 47 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 47 6 161 5 5013 (by decide +kernel)
theorem checkBackLast2_47_166 : ∀ u : Fin 5, Verify 47 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 47 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 47 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 47 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_47_171 : ∀ u : Fin 5, Verify 47 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 47 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 47 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 47 6 171 5 5013 (by decide +kernel)
theorem checkBackLast2_47_176 : ∀ u : Fin 5, Verify 47 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 47 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 47 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 47 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_47_181 : ∀ u : Fin 5, Verify 47 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 47 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 47 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 47 6 181 5 5013 (by decide +kernel)
theorem checkBackLast2_48_146 : ∀ u : Fin 5, Verify 48 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 48 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 48 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 48 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_48_151 : ∀ u : Fin 5, Verify 48 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 48 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 48 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 48 6 151 5 5013 (by decide +kernel)
theorem checkBackLast2_48_156 : ∀ u : Fin 5, Verify 48 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 48 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 48 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 48 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_48_161 : ∀ u : Fin 5, Verify 48 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 48 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 48 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 48 6 161 5 5013 (by decide +kernel)
theorem checkBackLast2_48_166 : ∀ u : Fin 5, Verify 48 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 48 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 48 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 48 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_48_171 : ∀ u : Fin 5, Verify 48 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 48 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 48 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 48 6 171 5 5013 (by decide +kernel)
theorem checkBackLast2_48_176 : ∀ u : Fin 5, Verify 48 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 48 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 48 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 48 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_48_181 : ∀ u : Fin 5, Verify 48 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 48 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 48 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 48 6 181 5 5013 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast2_49_146 : ∀ u : Fin 5, Verify 49 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 49 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 49 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 49 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_49_151 : ∀ u : Fin 5, Verify 49 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 49 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 49 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 49 6 151 5 5013 (by decide +kernel)
theorem checkBackLast2_49_156 : ∀ u : Fin 5, Verify 49 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 49 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 49 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 49 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_49_161 : ∀ u : Fin 5, Verify 49 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 49 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 49 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 49 6 161 5 5013 (by decide +kernel)
theorem checkBackLast2_49_166 : ∀ u : Fin 5, Verify 49 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 49 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 49 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 49 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_49_171 : ∀ u : Fin 5, Verify 49 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 49 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 49 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 49 6 171 5 5013 (by decide +kernel)
theorem checkBackLast2_49_176 : ∀ u : Fin 5, Verify 49 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 49 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 49 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 49 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_49_181 : ∀ u : Fin 5, Verify 49 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 49 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 49 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 49 6 181 5 5013 (by decide +kernel)
theorem checkBackLast2_50_146 : ∀ u : Fin 5, Verify 50 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 50 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 50 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 50 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_50_151 : ∀ u : Fin 5, Verify 50 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 50 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 50 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 50 6 151 5 5013 (by decide +kernel)
theorem checkBackLast2_50_156 : ∀ u : Fin 5, Verify 50 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 50 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 50 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 50 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_50_161 : ∀ u : Fin 5, Verify 50 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 50 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 50 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 50 6 161 5 5013 (by decide +kernel)
theorem checkBackLast2_50_166 : ∀ u : Fin 5, Verify 50 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 50 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 50 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 50 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_50_171 : ∀ u : Fin 5, Verify 50 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 50 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 50 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 50 6 171 5 5013 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast2_50_176 : ∀ u : Fin 5, Verify 50 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 50 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 50 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 50 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_50_181 : ∀ u : Fin 5, Verify 50 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 50 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 50 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 50 6 181 5 5013 (by decide +kernel)
theorem checkBackLast2_51_146 : ∀ u : Fin 5, Verify 51 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 51 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 51 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 51 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_51_151 : ∀ u : Fin 5, Verify 51 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 51 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 51 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 51 6 151 5 5013 (by decide +kernel)
theorem checkBackLast2_51_156 : ∀ u : Fin 5, Verify 51 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 51 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 51 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 51 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_51_161 : ∀ u : Fin 5, Verify 51 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 51 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 51 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 51 6 161 5 5013 (by decide +kernel)
theorem checkBackLast2_51_166 : ∀ u : Fin 5, Verify 51 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 51 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 51 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 51 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_51_171 : ∀ u : Fin 5, Verify 51 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 51 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 51 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 51 6 171 5 5013 (by decide +kernel)
theorem checkBackLast2_51_176 : ∀ u : Fin 5, Verify 51 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 51 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 51 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 51 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_51_181 : ∀ u : Fin 5, Verify 51 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 51 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 51 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 51 6 181 5 5013 (by decide +kernel)
theorem checkBackLast2_52_146 : ∀ u : Fin 5, Verify 52 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 52 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 52 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 52 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_52_151 : ∀ u : Fin 5, Verify 52 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 52 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 52 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 52 6 151 5 5013 (by decide +kernel)
theorem checkBackLast2_52_156 : ∀ u : Fin 5, Verify 52 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 52 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 52 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 52 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_52_161 : ∀ u : Fin 5, Verify 52 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 52 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 52 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 52 6 161 5 5013 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast2_52_166 : ∀ u : Fin 5, Verify 52 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 52 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 52 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 52 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_52_171 : ∀ u : Fin 5, Verify 52 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 52 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 52 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 52 6 171 5 5013 (by decide +kernel)
theorem checkBackLast2_52_176 : ∀ u : Fin 5, Verify 52 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 52 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 52 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 52 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_52_181 : ∀ u : Fin 5, Verify 52 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 52 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 52 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 52 6 181 5 5013 (by decide +kernel)
theorem checkBackLast2_53_146 : ∀ u : Fin 5, Verify 53 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 53 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 53 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 53 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_53_151 : ∀ u : Fin 5, Verify 53 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 53 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 53 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 53 6 151 5 5013 (by decide +kernel)
theorem checkBackLast2_53_156 : ∀ u : Fin 5, Verify 53 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 53 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 53 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 53 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_53_161 : ∀ u : Fin 5, Verify 53 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 53 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 53 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 53 6 161 5 5013 (by decide +kernel)
theorem checkBackLast2_53_166 : ∀ u : Fin 5, Verify 53 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 53 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 53 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 53 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_53_171 : ∀ u : Fin 5, Verify 53 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 53 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 53 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 53 6 171 5 5013 (by decide +kernel)
theorem checkBackLast2_53_176 : ∀ u : Fin 5, Verify 53 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 53 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 53 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 53 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_53_181 : ∀ u : Fin 5, Verify 53 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 53 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 53 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 53 6 181 5 5013 (by decide +kernel)
theorem checkBackLast2_54_146 : ∀ u : Fin 5, Verify 54 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 54 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 54 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 54 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_54_151 : ∀ u : Fin 5, Verify 54 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 54 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 54 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 54 6 151 5 5013 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast2_54_156 : ∀ u : Fin 5, Verify 54 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 54 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 54 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 54 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_54_161 : ∀ u : Fin 5, Verify 54 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 54 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 54 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 54 6 161 5 5013 (by decide +kernel)
theorem checkBackLast2_54_166 : ∀ u : Fin 5, Verify 54 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 54 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 54 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 54 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_54_171 : ∀ u : Fin 5, Verify 54 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 54 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 54 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 54 6 171 5 5013 (by decide +kernel)
theorem checkBackLast2_54_176 : ∀ u : Fin 5, Verify 54 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 54 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 54 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 54 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_54_181 : ∀ u : Fin 5, Verify 54 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 54 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 54 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 54 6 181 5 5013 (by decide +kernel)
theorem checkBackLast2_55_146 : ∀ u : Fin 5, Verify 55 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 55 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 55 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 55 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_55_151 : ∀ u : Fin 5, Verify 55 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 55 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 55 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 55 6 151 5 5013 (by decide +kernel)
theorem checkBackLast2_55_156 : ∀ u : Fin 5, Verify 55 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 55 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 55 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 55 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_55_161 : ∀ u : Fin 5, Verify 55 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 55 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 55 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 55 6 161 5 5013 (by decide +kernel)
theorem checkBackLast2_55_166 : ∀ u : Fin 5, Verify 55 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 55 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 55 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 55 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_55_171 : ∀ u : Fin 5, Verify 55 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 55 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 55 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 55 6 171 5 5013 (by decide +kernel)
theorem checkBackLast2_55_176 : ∀ u : Fin 5, Verify 55 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 55 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 55 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 55 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_55_181 : ∀ u : Fin 5, Verify 55 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 55 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 55 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 55 6 181 5 5013 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast2_56_146 : ∀ u : Fin 5, Verify 56 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 56 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 56 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 56 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_56_151 : ∀ u : Fin 5, Verify 56 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 56 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 56 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 56 6 151 5 5013 (by decide +kernel)
theorem checkBackLast2_56_156 : ∀ u : Fin 5, Verify 56 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 56 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 56 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 56 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_56_161 : ∀ u : Fin 5, Verify 56 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 56 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 56 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 56 6 161 5 5013 (by decide +kernel)
theorem checkBackLast2_56_166 : ∀ u : Fin 5, Verify 56 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 56 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 56 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 56 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_56_171 : ∀ u : Fin 5, Verify 56 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 56 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 56 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 56 6 171 5 5013 (by decide +kernel)
theorem checkBackLast2_56_176 : ∀ u : Fin 5, Verify 56 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 56 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 56 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 56 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_56_181 : ∀ u : Fin 5, Verify 56 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 56 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 56 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 56 6 181 5 5013 (by decide +kernel)
theorem checkBackLast2_57_146 : ∀ u : Fin 5, Verify 57 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 57 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 57 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 57 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_57_151 : ∀ u : Fin 5, Verify 57 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 57 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 57 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 57 6 151 5 5013 (by decide +kernel)
theorem checkBackLast2_57_156 : ∀ u : Fin 5, Verify 57 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 57 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 57 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 57 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_57_161 : ∀ u : Fin 5, Verify 57 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 57 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 57 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 57 6 161 5 5013 (by decide +kernel)
theorem checkBackLast2_57_166 : ∀ u : Fin 5, Verify 57 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 57 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 57 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 57 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_57_171 : ∀ u : Fin 5, Verify 57 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 57 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 57 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 57 6 171 5 5013 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast2_57_176 : ∀ u : Fin 5, Verify 57 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 57 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 57 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 57 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_57_181 : ∀ u : Fin 5, Verify 57 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 57 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 57 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 57 6 181 5 5013 (by decide +kernel)
theorem checkBackLast2_58_146 : ∀ u : Fin 5, Verify 58 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 58 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 58 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 58 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_58_151 : ∀ u : Fin 5, Verify 58 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 58 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 58 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 58 6 151 5 5013 (by decide +kernel)
theorem checkBackLast2_58_156 : ∀ u : Fin 5, Verify 58 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 58 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 58 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 58 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_58_161 : ∀ u : Fin 5, Verify 58 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 58 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 58 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 58 6 161 5 5013 (by decide +kernel)
theorem checkBackLast2_58_166 : ∀ u : Fin 5, Verify 58 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 58 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 58 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 58 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_58_171 : ∀ u : Fin 5, Verify 58 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 58 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 58 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 58 6 171 5 5013 (by decide +kernel)
theorem checkBackLast2_58_176 : ∀ u : Fin 5, Verify 58 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 58 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 58 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 58 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_58_181 : ∀ u : Fin 5, Verify 58 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 58 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 58 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 58 6 181 5 5013 (by decide +kernel)
theorem checkBackLast2_59_146 : ∀ u : Fin 5, Verify 59 6 (146+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 59 (146+u.val)) ((fun s j => 171+(15*s+7*j)/10) 59 (146+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 59 6 146 5 5013 (by decide +kernel)
theorem checkBackLast2_59_151 : ∀ u : Fin 5, Verify 59 6 (151+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 59 (151+u.val)) ((fun s j => 171+(15*s+7*j)/10) 59 (151+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 59 6 151 5 5013 (by decide +kernel)
theorem checkBackLast2_59_156 : ∀ u : Fin 5, Verify 59 6 (156+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 59 (156+u.val)) ((fun s j => 171+(15*s+7*j)/10) 59 (156+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 59 6 156 5 5013 (by decide +kernel)
theorem checkBackLast2_59_161 : ∀ u : Fin 5, Verify 59 6 (161+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 59 (161+u.val)) ((fun s j => 171+(15*s+7*j)/10) 59 (161+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 59 6 161 5 5013 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast2_59_166 : ∀ u : Fin 5, Verify 59 6 (166+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 59 (166+u.val)) ((fun s j => 171+(15*s+7*j)/10) 59 (166+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 59 6 166 5 5013 (by decide +kernel)
theorem checkBackLast2_59_171 : ∀ u : Fin 5, Verify 59 6 (171+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 59 (171+u.val)) ((fun s j => 171+(15*s+7*j)/10) 59 (171+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 59 6 171 5 5013 (by decide +kernel)
theorem checkBackLast2_59_176 : ∀ u : Fin 5, Verify 59 6 (176+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 59 (176+u.val)) ((fun s j => 171+(15*s+7*j)/10) 59 (176+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 59 6 176 5 5013 (by decide +kernel)
theorem checkBackLast2_59_181 : ∀ u : Fin 5, Verify 59 6 (181+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 59 (181+u.val)) ((fun s j => 171+(15*s+7*j)/10) 59 (181+u.val)) 5013 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 59 6 181 5 5013 (by decide +kernel)
theorem checkBackLast3_40_186 : ∀ u : Fin 4, Verify 40 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 40 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 40 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 40 6 186 4 4502 (by decide +kernel)
theorem checkBackLast3_41_186 : ∀ u : Fin 4, Verify 41 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 41 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 41 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 41 6 186 4 4502 (by decide +kernel)
theorem checkBackLast3_42_186 : ∀ u : Fin 4, Verify 42 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 42 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 42 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 42 6 186 4 4502 (by decide +kernel)
theorem checkBackLast3_43_186 : ∀ u : Fin 4, Verify 43 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 43 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 43 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 43 6 186 4 4502 (by decide +kernel)
theorem checkBackLast3_44_186 : ∀ u : Fin 4, Verify 44 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 44 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 44 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 44 6 186 4 4502 (by decide +kernel)
theorem checkBackLast3_45_186 : ∀ u : Fin 4, Verify 45 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 45 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 45 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 45 6 186 4 4502 (by decide +kernel)
theorem checkBackLast3_46_186 : ∀ u : Fin 4, Verify 46 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 46 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 46 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 46 6 186 4 4502 (by decide +kernel)
theorem checkBackLast3_47_186 : ∀ u : Fin 4, Verify 47 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 47 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 47 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 47 6 186 4 4502 (by decide +kernel)
theorem checkBackLast3_48_186 : ∀ u : Fin 4, Verify 48 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 48 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 48 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 48 6 186 4 4502 (by decide +kernel)
theorem checkBackLast3_49_186 : ∀ u : Fin 4, Verify 49 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 49 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 49 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 49 6 186 4 4502 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
set_option maxHeartbeats 390000000
set_option maxRecDepth 49000
set_option Elab.async false
theorem checkBackLast3_50_186 : ∀ u : Fin 4, Verify 50 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 50 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 50 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 50 6 186 4 4502 (by decide +kernel)
theorem checkBackLast3_51_186 : ∀ u : Fin 4, Verify 51 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 51 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 51 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 51 6 186 4 4502 (by decide +kernel)
theorem checkBackLast3_52_186 : ∀ u : Fin 4, Verify 52 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 52 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 52 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 52 6 186 4 4502 (by decide +kernel)
theorem checkBackLast3_53_186 : ∀ u : Fin 4, Verify 53 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 53 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 53 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 53 6 186 4 4502 (by decide +kernel)
theorem checkBackLast3_54_186 : ∀ u : Fin 4, Verify 54 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 54 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 54 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 54 6 186 4 4502 (by decide +kernel)
theorem checkBackLast3_55_186 : ∀ u : Fin 4, Verify 55 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 55 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 55 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 55 6 186 4 4502 (by decide +kernel)
theorem checkBackLast3_56_186 : ∀ u : Fin 4, Verify 56 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 56 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 56 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 56 6 186 4 4502 (by decide +kernel)
theorem checkBackLast3_57_186 : ∀ u : Fin 4, Verify 57 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 57 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 57 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 57 6 186 4 4502 (by decide +kernel)
theorem checkBackLast3_58_186 : ∀ u : Fin 4, Verify 58 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 58 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 58 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 58 6 186 4 4502 (by decide +kernel)
theorem checkBackLast3_59_186 : ∀ u : Fin 4, Verify 59 6 (186+u.val)
    ((fun s j => 171+(15*s+7*j)/10) 59 (186+u.val)) ((fun s j => 171+(15*s+7*j)/10) 59 (186+u.val)) 4502 := 
  @BW.Verify.strip_ok (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) 59 6 186 4 4502 (by decide +kernel)
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick

end

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
set_option maxHeartbeats 590000000
set_option maxRecDepth 85000
set_option Elab.async false
private theorem winBackLast0_40_101 : Window 40 40 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_40_101
private theorem winBackLast0_40_106 : Window 40 40 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_40_106
private theorem winBackLast0_40_111 : Window 40 40 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_40_111
private theorem winBackLast0_41_101 : Window 41 41 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_41_101
private theorem winBackLast0_41_106 : Window 41 41 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_41_106
private theorem winBackLast0_41_111 : Window 41 41 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_41_111
private theorem winBackLast0_42_101 : Window 42 42 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_42_101
private theorem winBackLast0_42_106 : Window 42 42 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_42_106
private theorem winBackLast0_42_111 : Window 42 42 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_42_111
private theorem winBackLast0_43_101 : Window 43 43 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_43_101
private theorem winBackLast0_43_106 : Window 43 43 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_43_106
private theorem winBackLast0_43_111 : Window 43 43 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_43_111
private theorem winBackLast0_44_101 : Window 44 44 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_44_101
private theorem winBackLast0_44_106 : Window 44 44 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_44_106
private theorem winBackLast0_44_111 : Window 44 44 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_44_111
private theorem winBackLast0_45_101 : Window 45 45 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_45_101
private theorem winBackLast0_45_106 : Window 45 45 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_45_106
private theorem winBackLast0_45_111 : Window 45 45 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_45_111
private theorem winBackLast0_46_101 : Window 46 46 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_46_101
private theorem winBackLast0_46_106 : Window 46 46 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_46_106
private theorem winBackLast0_46_111 : Window 46 46 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_46_111
private theorem winBackLast0_47_101 : Window 47 47 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_47_101
private theorem winBackLast0_47_106 : Window 47 47 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_47_106
private theorem winBackLast0_47_111 : Window 47 47 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_47_111
private theorem winBackLast0_48_101 : Window 48 48 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_48_101
private theorem winBackLast0_48_106 : Window 48 48 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_48_106
private theorem winBackLast0_48_111 : Window 48 48 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_48_111
private theorem winBackLast0_49_101 : Window 49 49 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_49_101
private theorem winBackLast0_49_106 : Window 49 49 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_49_106
private theorem winBackLast0_49_111 : Window 49 49 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_49_111
private theorem winBackLast0_50_101 : Window 50 50 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_50_101
private theorem winBackLast0_50_106 : Window 50 50 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_50_106
private theorem winBackLast0_50_111 : Window 50 50 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_50_111
private theorem winBackLast0_51_101 : Window 51 51 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_51_101
private theorem winBackLast0_51_106 : Window 51 51 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_51_106
private theorem winBackLast0_51_111 : Window 51 51 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_51_111
private theorem winBackLast0_52_101 : Window 52 52 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_52_101
private theorem winBackLast0_52_106 : Window 52 52 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_52_106
private theorem winBackLast0_52_111 : Window 52 52 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_52_111
private theorem winBackLast0_53_101 : Window 53 53 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_53_101
private theorem winBackLast0_53_106 : Window 53 53 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_53_106
private theorem winBackLast0_53_111 : Window 53 53 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_53_111
private theorem winBackLast0_54_101 : Window 54 54 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_54_101
private theorem winBackLast0_54_106 : Window 54 54 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_54_106
private theorem winBackLast0_54_111 : Window 54 54 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_54_111
private theorem winBackLast0_55_101 : Window 55 55 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_55_101
private theorem winBackLast0_55_106 : Window 55 55 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_55_106
private theorem winBackLast0_55_111 : Window 55 55 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_55_111
private theorem winBackLast0_56_101 : Window 56 56 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_56_101
private theorem winBackLast0_56_106 : Window 56 56 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_56_106
private theorem winBackLast0_56_111 : Window 56 56 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_56_111
private theorem winBackLast0_57_101 : Window 57 57 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_57_101
private theorem winBackLast0_57_106 : Window 57 57 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_57_106
private theorem winBackLast0_57_111 : Window 57 57 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_57_111
private theorem winBackLast0_58_101 : Window 58 58 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_58_101
private theorem winBackLast0_58_106 : Window 58 58 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_58_106
private theorem winBackLast0_58_111 : Window 58 58 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_58_111
private theorem winBackLast0_59_101 : Window 59 59 6 101 105 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_59_101
private theorem winBackLast0_59_106 : Window 59 59 6 106 110 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_59_106
private theorem winBackLast0_59_111 : Window 59 59 6 111 115 5513 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast0_59_111
private theorem wBackLast0 : Window 40 59 6 101 115 5513 :=
  (windowS (windowS (windowS (windowS (windowJ winBackLast0_40_101 (windowJ winBackLast0_40_106 winBackLast0_40_111)) (windowJ winBackLast0_41_101 (windowJ winBackLast0_41_106 winBackLast0_41_111))) (windowS (windowJ winBackLast0_42_101 (windowJ winBackLast0_42_106 winBackLast0_42_111)) (windowS (windowJ winBackLast0_43_101 (windowJ winBackLast0_43_106 winBackLast0_43_111)) (windowJ winBackLast0_44_101 (windowJ winBackLast0_44_106 winBackLast0_44_111))))) (windowS (windowS (windowJ winBackLast0_45_101 (windowJ winBackLast0_45_106 winBackLast0_45_111)) (windowJ winBackLast0_46_101 (windowJ winBackLast0_46_106 winBackLast0_46_111))) (windowS (windowJ winBackLast0_47_101 (windowJ winBackLast0_47_106 winBackLast0_47_111)) (windowS (windowJ winBackLast0_48_101 (windowJ winBackLast0_48_106 winBackLast0_48_111)) (windowJ winBackLast0_49_101 (windowJ winBackLast0_49_106 winBackLast0_49_111)))))) (windowS (windowS (windowS (windowJ winBackLast0_50_101 (windowJ winBackLast0_50_106 winBackLast0_50_111)) (windowJ winBackLast0_51_101 (windowJ winBackLast0_51_106 winBackLast0_51_111))) (windowS (windowJ winBackLast0_52_101 (windowJ winBackLast0_52_106 winBackLast0_52_111)) (windowS (windowJ winBackLast0_53_101 (windowJ winBackLast0_53_106 winBackLast0_53_111)) (windowJ winBackLast0_54_101 (windowJ winBackLast0_54_106 winBackLast0_54_111))))) (windowS (windowS (windowJ winBackLast0_55_101 (windowJ winBackLast0_55_106 winBackLast0_55_111)) (windowJ winBackLast0_56_101 (windowJ winBackLast0_56_106 winBackLast0_56_111))) (windowS (windowJ winBackLast0_57_101 (windowJ winBackLast0_57_106 winBackLast0_57_111)) (windowS (windowJ winBackLast0_58_101 (windowJ winBackLast0_58_106 winBackLast0_58_111)) (windowJ winBackLast0_59_101 (windowJ winBackLast0_59_106 winBackLast0_59_111)))))))
private theorem leafBackLast0_101 : Branch 40 101 6 5513 115 101 107 :=
  leaf (z:=43386) (d:=130) (g:=3992) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackLast0_108 : Branch 40 101 6 5513 115 108 115 :=
  leaf (z:=43386) (d:=60) (g:=4342) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackLast0 : Cover 40 59 6 101 115 0 := cover wBackLast0 (join leafBackLast0_101 leafBackLast0_108)
private theorem winBackLast1_40_116 : Window 40 40 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_40_116
private theorem winBackLast1_40_121 : Window 40 40 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_40_121
private theorem winBackLast1_40_126 : Window 40 40 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_40_126
private theorem winBackLast1_40_131 : Window 40 40 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_40_131
private theorem winBackLast1_40_136 : Window 40 40 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_40_136
private theorem winBackLast1_40_141 : Window 40 40 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_40_141
private theorem winBackLast1_41_116 : Window 41 41 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_41_116
private theorem winBackLast1_41_121 : Window 41 41 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_41_121
private theorem winBackLast1_41_126 : Window 41 41 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_41_126
private theorem winBackLast1_41_131 : Window 41 41 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_41_131
private theorem winBackLast1_41_136 : Window 41 41 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_41_136
private theorem winBackLast1_41_141 : Window 41 41 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_41_141
private theorem winBackLast1_42_116 : Window 42 42 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_42_116
private theorem winBackLast1_42_121 : Window 42 42 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_42_121
private theorem winBackLast1_42_126 : Window 42 42 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_42_126
private theorem winBackLast1_42_131 : Window 42 42 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_42_131
private theorem winBackLast1_42_136 : Window 42 42 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_42_136
private theorem winBackLast1_42_141 : Window 42 42 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_42_141
private theorem winBackLast1_43_116 : Window 43 43 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_43_116
private theorem winBackLast1_43_121 : Window 43 43 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_43_121
private theorem winBackLast1_43_126 : Window 43 43 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_43_126
private theorem winBackLast1_43_131 : Window 43 43 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_43_131
private theorem winBackLast1_43_136 : Window 43 43 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_43_136
private theorem winBackLast1_43_141 : Window 43 43 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_43_141
private theorem winBackLast1_44_116 : Window 44 44 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_44_116
private theorem winBackLast1_44_121 : Window 44 44 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_44_121
private theorem winBackLast1_44_126 : Window 44 44 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_44_126
private theorem winBackLast1_44_131 : Window 44 44 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_44_131
private theorem winBackLast1_44_136 : Window 44 44 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_44_136
private theorem winBackLast1_44_141 : Window 44 44 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_44_141
private theorem winBackLast1_45_116 : Window 45 45 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_45_116
private theorem winBackLast1_45_121 : Window 45 45 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_45_121
private theorem winBackLast1_45_126 : Window 45 45 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_45_126
private theorem winBackLast1_45_131 : Window 45 45 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_45_131
private theorem winBackLast1_45_136 : Window 45 45 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_45_136
private theorem winBackLast1_45_141 : Window 45 45 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_45_141
private theorem winBackLast1_46_116 : Window 46 46 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_46_116
private theorem winBackLast1_46_121 : Window 46 46 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_46_121
private theorem winBackLast1_46_126 : Window 46 46 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_46_126
private theorem winBackLast1_46_131 : Window 46 46 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_46_131
private theorem winBackLast1_46_136 : Window 46 46 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_46_136
private theorem winBackLast1_46_141 : Window 46 46 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_46_141
private theorem winBackLast1_47_116 : Window 47 47 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_47_116
private theorem winBackLast1_47_121 : Window 47 47 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_47_121
private theorem winBackLast1_47_126 : Window 47 47 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_47_126
private theorem winBackLast1_47_131 : Window 47 47 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_47_131
private theorem winBackLast1_47_136 : Window 47 47 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_47_136
private theorem winBackLast1_47_141 : Window 47 47 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_47_141
private theorem winBackLast1_48_116 : Window 48 48 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_48_116
private theorem winBackLast1_48_121 : Window 48 48 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_48_121
private theorem winBackLast1_48_126 : Window 48 48 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_48_126
private theorem winBackLast1_48_131 : Window 48 48 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_48_131
private theorem winBackLast1_48_136 : Window 48 48 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_48_136
private theorem winBackLast1_48_141 : Window 48 48 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_48_141
private theorem winBackLast1_49_116 : Window 49 49 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_49_116
private theorem winBackLast1_49_121 : Window 49 49 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_49_121
private theorem winBackLast1_49_126 : Window 49 49 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_49_126
private theorem winBackLast1_49_131 : Window 49 49 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_49_131
private theorem winBackLast1_49_136 : Window 49 49 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_49_136
private theorem winBackLast1_49_141 : Window 49 49 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_49_141
private theorem winBackLast1_50_116 : Window 50 50 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_50_116
private theorem winBackLast1_50_121 : Window 50 50 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_50_121
private theorem winBackLast1_50_126 : Window 50 50 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_50_126
private theorem winBackLast1_50_131 : Window 50 50 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_50_131
private theorem winBackLast1_50_136 : Window 50 50 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_50_136
private theorem winBackLast1_50_141 : Window 50 50 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_50_141
private theorem winBackLast1_51_116 : Window 51 51 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_51_116
private theorem winBackLast1_51_121 : Window 51 51 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_51_121
private theorem winBackLast1_51_126 : Window 51 51 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_51_126
private theorem winBackLast1_51_131 : Window 51 51 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_51_131
private theorem winBackLast1_51_136 : Window 51 51 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_51_136
private theorem winBackLast1_51_141 : Window 51 51 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_51_141
private theorem winBackLast1_52_116 : Window 52 52 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_52_116
private theorem winBackLast1_52_121 : Window 52 52 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_52_121
private theorem winBackLast1_52_126 : Window 52 52 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_52_126
private theorem winBackLast1_52_131 : Window 52 52 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_52_131
private theorem winBackLast1_52_136 : Window 52 52 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_52_136
private theorem winBackLast1_52_141 : Window 52 52 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_52_141
private theorem winBackLast1_53_116 : Window 53 53 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_53_116
private theorem winBackLast1_53_121 : Window 53 53 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_53_121
private theorem winBackLast1_53_126 : Window 53 53 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_53_126
private theorem winBackLast1_53_131 : Window 53 53 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_53_131
private theorem winBackLast1_53_136 : Window 53 53 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_53_136
private theorem winBackLast1_53_141 : Window 53 53 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_53_141
private theorem winBackLast1_54_116 : Window 54 54 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_54_116
private theorem winBackLast1_54_121 : Window 54 54 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_54_121
private theorem winBackLast1_54_126 : Window 54 54 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_54_126
private theorem winBackLast1_54_131 : Window 54 54 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_54_131
private theorem winBackLast1_54_136 : Window 54 54 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_54_136
private theorem winBackLast1_54_141 : Window 54 54 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_54_141
private theorem winBackLast1_55_116 : Window 55 55 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_55_116
private theorem winBackLast1_55_121 : Window 55 55 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_55_121
private theorem winBackLast1_55_126 : Window 55 55 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_55_126
private theorem winBackLast1_55_131 : Window 55 55 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_55_131
private theorem winBackLast1_55_136 : Window 55 55 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_55_136
private theorem winBackLast1_55_141 : Window 55 55 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_55_141
private theorem winBackLast1_56_116 : Window 56 56 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_56_116
private theorem winBackLast1_56_121 : Window 56 56 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_56_121
private theorem winBackLast1_56_126 : Window 56 56 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_56_126
private theorem winBackLast1_56_131 : Window 56 56 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_56_131
private theorem winBackLast1_56_136 : Window 56 56 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_56_136
private theorem winBackLast1_56_141 : Window 56 56 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_56_141
private theorem winBackLast1_57_116 : Window 57 57 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_57_116
private theorem winBackLast1_57_121 : Window 57 57 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_57_121
private theorem winBackLast1_57_126 : Window 57 57 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_57_126
private theorem winBackLast1_57_131 : Window 57 57 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_57_131
private theorem winBackLast1_57_136 : Window 57 57 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_57_136
private theorem winBackLast1_57_141 : Window 57 57 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_57_141
private theorem winBackLast1_58_116 : Window 58 58 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_58_116
private theorem winBackLast1_58_121 : Window 58 58 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_58_121
private theorem winBackLast1_58_126 : Window 58 58 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_58_126
private theorem winBackLast1_58_131 : Window 58 58 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_58_131
private theorem winBackLast1_58_136 : Window 58 58 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_58_136
private theorem winBackLast1_58_141 : Window 58 58 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_58_141
private theorem winBackLast1_59_116 : Window 59 59 6 116 120 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_59_116
private theorem winBackLast1_59_121 : Window 59 59 6 121 125 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_59_121
private theorem winBackLast1_59_126 : Window 59 59 6 126 130 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_59_126
private theorem winBackLast1_59_131 : Window 59 59 6 131 135 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_59_131
private theorem winBackLast1_59_136 : Window 59 59 6 136 140 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_59_136
private theorem winBackLast1_59_141 : Window 59 59 6 141 145 5340 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast1_59_141
private theorem wBackLast1 : Window 40 59 6 116 145 5340 :=
  (windowS (windowS (windowS (windowS (windowJ (windowJ winBackLast1_40_116 (windowJ winBackLast1_40_121 winBackLast1_40_126)) (windowJ winBackLast1_40_131 (windowJ winBackLast1_40_136 winBackLast1_40_141))) (windowJ (windowJ winBackLast1_41_116 (windowJ winBackLast1_41_121 winBackLast1_41_126)) (windowJ winBackLast1_41_131 (windowJ winBackLast1_41_136 winBackLast1_41_141)))) (windowS (windowJ (windowJ winBackLast1_42_116 (windowJ winBackLast1_42_121 winBackLast1_42_126)) (windowJ winBackLast1_42_131 (windowJ winBackLast1_42_136 winBackLast1_42_141))) (windowS (windowJ (windowJ winBackLast1_43_116 (windowJ winBackLast1_43_121 winBackLast1_43_126)) (windowJ winBackLast1_43_131 (windowJ winBackLast1_43_136 winBackLast1_43_141))) (windowJ (windowJ winBackLast1_44_116 (windowJ winBackLast1_44_121 winBackLast1_44_126)) (windowJ winBackLast1_44_131 (windowJ winBackLast1_44_136 winBackLast1_44_141)))))) (windowS (windowS (windowJ (windowJ winBackLast1_45_116 (windowJ winBackLast1_45_121 winBackLast1_45_126)) (windowJ winBackLast1_45_131 (windowJ winBackLast1_45_136 winBackLast1_45_141))) (windowJ (windowJ winBackLast1_46_116 (windowJ winBackLast1_46_121 winBackLast1_46_126)) (windowJ winBackLast1_46_131 (windowJ winBackLast1_46_136 winBackLast1_46_141)))) (windowS (windowJ (windowJ winBackLast1_47_116 (windowJ winBackLast1_47_121 winBackLast1_47_126)) (windowJ winBackLast1_47_131 (windowJ winBackLast1_47_136 winBackLast1_47_141))) (windowS (windowJ (windowJ winBackLast1_48_116 (windowJ winBackLast1_48_121 winBackLast1_48_126)) (windowJ winBackLast1_48_131 (windowJ winBackLast1_48_136 winBackLast1_48_141))) (windowJ (windowJ winBackLast1_49_116 (windowJ winBackLast1_49_121 winBackLast1_49_126)) (windowJ winBackLast1_49_131 (windowJ winBackLast1_49_136 winBackLast1_49_141))))))) (windowS (windowS (windowS (windowJ (windowJ winBackLast1_50_116 (windowJ winBackLast1_50_121 winBackLast1_50_126)) (windowJ winBackLast1_50_131 (windowJ winBackLast1_50_136 winBackLast1_50_141))) (windowJ (windowJ winBackLast1_51_116 (windowJ winBackLast1_51_121 winBackLast1_51_126)) (windowJ winBackLast1_51_131 (windowJ winBackLast1_51_136 winBackLast1_51_141)))) (windowS (windowJ (windowJ winBackLast1_52_116 (windowJ winBackLast1_52_121 winBackLast1_52_126)) (windowJ winBackLast1_52_131 (windowJ winBackLast1_52_136 winBackLast1_52_141))) (windowS (windowJ (windowJ winBackLast1_53_116 (windowJ winBackLast1_53_121 winBackLast1_53_126)) (windowJ winBackLast1_53_131 (windowJ winBackLast1_53_136 winBackLast1_53_141))) (windowJ (windowJ winBackLast1_54_116 (windowJ winBackLast1_54_121 winBackLast1_54_126)) (windowJ winBackLast1_54_131 (windowJ winBackLast1_54_136 winBackLast1_54_141)))))) (windowS (windowS (windowJ (windowJ winBackLast1_55_116 (windowJ winBackLast1_55_121 winBackLast1_55_126)) (windowJ winBackLast1_55_131 (windowJ winBackLast1_55_136 winBackLast1_55_141))) (windowJ (windowJ winBackLast1_56_116 (windowJ winBackLast1_56_121 winBackLast1_56_126)) (windowJ winBackLast1_56_131 (windowJ winBackLast1_56_136 winBackLast1_56_141)))) (windowS (windowJ (windowJ winBackLast1_57_116 (windowJ winBackLast1_57_121 winBackLast1_57_126)) (windowJ winBackLast1_57_131 (windowJ winBackLast1_57_136 winBackLast1_57_141))) (windowS (windowJ (windowJ winBackLast1_58_116 (windowJ winBackLast1_58_121 winBackLast1_58_126)) (windowJ winBackLast1_58_131 (windowJ winBackLast1_58_136 winBackLast1_58_141))) (windowJ (windowJ winBackLast1_59_116 (windowJ winBackLast1_59_121 winBackLast1_59_126)) (windowJ winBackLast1_59_131 (windowJ winBackLast1_59_136 winBackLast1_59_141))))))))
private theorem leafBackLast1_101 : Branch 40 116 6 5340 145 101 104 :=
  leaf (z:=62358) (d:=430) (g:=3590) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackLast1_105 : Branch 40 116 6 5340 145 105 115 :=
  leaf (z:=62358) (d:=390) (g:=3790) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackLast1_116 : Branch 40 116 6 5340 145 116 134 :=
  leaf (z:=62358) (d:=280) (g:=4340) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackLast1_135 : Branch 40 116 6 5340 145 135 145 :=
  leaf (z:=62358) (d:=90) (g:=5290) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackLast1 : Cover 40 59 6 116 145 0 := cover wBackLast1 (join (join leafBackLast1_101 leafBackLast1_105) (join leafBackLast1_116 leafBackLast1_135))
private theorem winBackLast2_40_146 : Window 40 40 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_40_146
private theorem winBackLast2_40_151 : Window 40 40 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_40_151
private theorem winBackLast2_40_156 : Window 40 40 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_40_156
private theorem winBackLast2_40_161 : Window 40 40 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_40_161
private theorem winBackLast2_40_166 : Window 40 40 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_40_166
private theorem winBackLast2_40_171 : Window 40 40 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_40_171
private theorem winBackLast2_40_176 : Window 40 40 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_40_176
private theorem winBackLast2_40_181 : Window 40 40 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_40_181
private theorem winBackLast2_41_146 : Window 41 41 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_41_146
private theorem winBackLast2_41_151 : Window 41 41 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_41_151
private theorem winBackLast2_41_156 : Window 41 41 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_41_156
private theorem winBackLast2_41_161 : Window 41 41 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_41_161
private theorem winBackLast2_41_166 : Window 41 41 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_41_166
private theorem winBackLast2_41_171 : Window 41 41 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_41_171
private theorem winBackLast2_41_176 : Window 41 41 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_41_176
private theorem winBackLast2_41_181 : Window 41 41 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_41_181
private theorem winBackLast2_42_146 : Window 42 42 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_42_146
private theorem winBackLast2_42_151 : Window 42 42 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_42_151
private theorem winBackLast2_42_156 : Window 42 42 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_42_156
private theorem winBackLast2_42_161 : Window 42 42 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_42_161
private theorem winBackLast2_42_166 : Window 42 42 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_42_166
private theorem winBackLast2_42_171 : Window 42 42 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_42_171
private theorem winBackLast2_42_176 : Window 42 42 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_42_176
private theorem winBackLast2_42_181 : Window 42 42 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_42_181
private theorem winBackLast2_43_146 : Window 43 43 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_43_146
private theorem winBackLast2_43_151 : Window 43 43 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_43_151
private theorem winBackLast2_43_156 : Window 43 43 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_43_156
private theorem winBackLast2_43_161 : Window 43 43 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_43_161
private theorem winBackLast2_43_166 : Window 43 43 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_43_166
private theorem winBackLast2_43_171 : Window 43 43 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_43_171
private theorem winBackLast2_43_176 : Window 43 43 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_43_176
private theorem winBackLast2_43_181 : Window 43 43 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_43_181
private theorem winBackLast2_44_146 : Window 44 44 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_44_146
private theorem winBackLast2_44_151 : Window 44 44 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_44_151
private theorem winBackLast2_44_156 : Window 44 44 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_44_156
private theorem winBackLast2_44_161 : Window 44 44 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_44_161
private theorem winBackLast2_44_166 : Window 44 44 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_44_166
private theorem winBackLast2_44_171 : Window 44 44 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_44_171
private theorem winBackLast2_44_176 : Window 44 44 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_44_176
private theorem winBackLast2_44_181 : Window 44 44 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_44_181
private theorem winBackLast2_45_146 : Window 45 45 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_45_146
private theorem winBackLast2_45_151 : Window 45 45 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_45_151
private theorem winBackLast2_45_156 : Window 45 45 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_45_156
private theorem winBackLast2_45_161 : Window 45 45 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_45_161
private theorem winBackLast2_45_166 : Window 45 45 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_45_166
private theorem winBackLast2_45_171 : Window 45 45 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_45_171
private theorem winBackLast2_45_176 : Window 45 45 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_45_176
private theorem winBackLast2_45_181 : Window 45 45 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_45_181
private theorem winBackLast2_46_146 : Window 46 46 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_46_146
private theorem winBackLast2_46_151 : Window 46 46 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_46_151
private theorem winBackLast2_46_156 : Window 46 46 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_46_156
private theorem winBackLast2_46_161 : Window 46 46 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_46_161
private theorem winBackLast2_46_166 : Window 46 46 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_46_166
private theorem winBackLast2_46_171 : Window 46 46 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_46_171
private theorem winBackLast2_46_176 : Window 46 46 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_46_176
private theorem winBackLast2_46_181 : Window 46 46 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_46_181
private theorem winBackLast2_47_146 : Window 47 47 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_47_146
private theorem winBackLast2_47_151 : Window 47 47 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_47_151
private theorem winBackLast2_47_156 : Window 47 47 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_47_156
private theorem winBackLast2_47_161 : Window 47 47 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_47_161
private theorem winBackLast2_47_166 : Window 47 47 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_47_166
private theorem winBackLast2_47_171 : Window 47 47 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_47_171
private theorem winBackLast2_47_176 : Window 47 47 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_47_176
private theorem winBackLast2_47_181 : Window 47 47 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_47_181
private theorem winBackLast2_48_146 : Window 48 48 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_48_146
private theorem winBackLast2_48_151 : Window 48 48 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_48_151
private theorem winBackLast2_48_156 : Window 48 48 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_48_156
private theorem winBackLast2_48_161 : Window 48 48 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_48_161
private theorem winBackLast2_48_166 : Window 48 48 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_48_166
private theorem winBackLast2_48_171 : Window 48 48 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_48_171
private theorem winBackLast2_48_176 : Window 48 48 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_48_176
private theorem winBackLast2_48_181 : Window 48 48 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_48_181
private theorem winBackLast2_49_146 : Window 49 49 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_49_146
private theorem winBackLast2_49_151 : Window 49 49 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_49_151
private theorem winBackLast2_49_156 : Window 49 49 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_49_156
private theorem winBackLast2_49_161 : Window 49 49 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_49_161
private theorem winBackLast2_49_166 : Window 49 49 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_49_166
private theorem winBackLast2_49_171 : Window 49 49 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_49_171
private theorem winBackLast2_49_176 : Window 49 49 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_49_176
private theorem winBackLast2_49_181 : Window 49 49 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_49_181
private theorem winBackLast2_50_146 : Window 50 50 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_50_146
private theorem winBackLast2_50_151 : Window 50 50 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_50_151
private theorem winBackLast2_50_156 : Window 50 50 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_50_156
private theorem winBackLast2_50_161 : Window 50 50 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_50_161
private theorem winBackLast2_50_166 : Window 50 50 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_50_166
private theorem winBackLast2_50_171 : Window 50 50 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_50_171
private theorem winBackLast2_50_176 : Window 50 50 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_50_176
private theorem winBackLast2_50_181 : Window 50 50 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_50_181
private theorem winBackLast2_51_146 : Window 51 51 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_51_146
private theorem winBackLast2_51_151 : Window 51 51 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_51_151
private theorem winBackLast2_51_156 : Window 51 51 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_51_156
private theorem winBackLast2_51_161 : Window 51 51 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_51_161
private theorem winBackLast2_51_166 : Window 51 51 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_51_166
private theorem winBackLast2_51_171 : Window 51 51 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_51_171
private theorem winBackLast2_51_176 : Window 51 51 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_51_176
private theorem winBackLast2_51_181 : Window 51 51 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_51_181
private theorem winBackLast2_52_146 : Window 52 52 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_52_146
private theorem winBackLast2_52_151 : Window 52 52 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_52_151
private theorem winBackLast2_52_156 : Window 52 52 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_52_156
private theorem winBackLast2_52_161 : Window 52 52 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_52_161
private theorem winBackLast2_52_166 : Window 52 52 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_52_166
private theorem winBackLast2_52_171 : Window 52 52 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_52_171
private theorem winBackLast2_52_176 : Window 52 52 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_52_176
private theorem winBackLast2_52_181 : Window 52 52 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_52_181
private theorem winBackLast2_53_146 : Window 53 53 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_53_146
private theorem winBackLast2_53_151 : Window 53 53 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_53_151
private theorem winBackLast2_53_156 : Window 53 53 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_53_156
private theorem winBackLast2_53_161 : Window 53 53 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_53_161
private theorem winBackLast2_53_166 : Window 53 53 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_53_166
private theorem winBackLast2_53_171 : Window 53 53 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_53_171
private theorem winBackLast2_53_176 : Window 53 53 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_53_176
private theorem winBackLast2_53_181 : Window 53 53 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_53_181
private theorem winBackLast2_54_146 : Window 54 54 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_54_146
private theorem winBackLast2_54_151 : Window 54 54 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_54_151
private theorem winBackLast2_54_156 : Window 54 54 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_54_156
private theorem winBackLast2_54_161 : Window 54 54 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_54_161
private theorem winBackLast2_54_166 : Window 54 54 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_54_166
private theorem winBackLast2_54_171 : Window 54 54 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_54_171
private theorem winBackLast2_54_176 : Window 54 54 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_54_176
private theorem winBackLast2_54_181 : Window 54 54 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_54_181
private theorem winBackLast2_55_146 : Window 55 55 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_55_146
private theorem winBackLast2_55_151 : Window 55 55 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_55_151
private theorem winBackLast2_55_156 : Window 55 55 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_55_156
private theorem winBackLast2_55_161 : Window 55 55 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_55_161
private theorem winBackLast2_55_166 : Window 55 55 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_55_166
private theorem winBackLast2_55_171 : Window 55 55 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_55_171
private theorem winBackLast2_55_176 : Window 55 55 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_55_176
private theorem winBackLast2_55_181 : Window 55 55 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_55_181
private theorem winBackLast2_56_146 : Window 56 56 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_56_146
private theorem winBackLast2_56_151 : Window 56 56 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_56_151
private theorem winBackLast2_56_156 : Window 56 56 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_56_156
private theorem winBackLast2_56_161 : Window 56 56 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_56_161
private theorem winBackLast2_56_166 : Window 56 56 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_56_166
private theorem winBackLast2_56_171 : Window 56 56 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_56_171
private theorem winBackLast2_56_176 : Window 56 56 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_56_176
private theorem winBackLast2_56_181 : Window 56 56 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_56_181
private theorem winBackLast2_57_146 : Window 57 57 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_57_146
private theorem winBackLast2_57_151 : Window 57 57 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_57_151
private theorem winBackLast2_57_156 : Window 57 57 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_57_156
private theorem winBackLast2_57_161 : Window 57 57 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_57_161
private theorem winBackLast2_57_166 : Window 57 57 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_57_166
private theorem winBackLast2_57_171 : Window 57 57 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_57_171
private theorem winBackLast2_57_176 : Window 57 57 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_57_176
private theorem winBackLast2_57_181 : Window 57 57 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_57_181
private theorem winBackLast2_58_146 : Window 58 58 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_58_146
private theorem winBackLast2_58_151 : Window 58 58 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_58_151
private theorem winBackLast2_58_156 : Window 58 58 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_58_156
private theorem winBackLast2_58_161 : Window 58 58 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_58_161
private theorem winBackLast2_58_166 : Window 58 58 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_58_166
private theorem winBackLast2_58_171 : Window 58 58 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_58_171
private theorem winBackLast2_58_176 : Window 58 58 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_58_176
private theorem winBackLast2_58_181 : Window 58 58 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_58_181
private theorem winBackLast2_59_146 : Window 59 59 6 146 150 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_59_146
private theorem winBackLast2_59_151 : Window 59 59 6 151 155 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_59_151
private theorem winBackLast2_59_156 : Window 59 59 6 156 160 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_59_156
private theorem winBackLast2_59_161 : Window 59 59 6 161 165 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_59_161
private theorem winBackLast2_59_166 : Window 59 59 6 166 170 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_59_166
private theorem winBackLast2_59_171 : Window 59 59 6 171 175 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_59_171
private theorem winBackLast2_59_176 : Window 59 59 6 176 180 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_59_176
private theorem winBackLast2_59_181 : Window 59 59 6 181 185 5013 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast2_59_181
private theorem wBackLast2 : Window 40 59 6 146 185 5013 :=
  (windowS (windowS (windowS (windowS (windowJ (windowJ (windowJ winBackLast2_40_146 winBackLast2_40_151) (windowJ winBackLast2_40_156 winBackLast2_40_161)) (windowJ (windowJ winBackLast2_40_166 winBackLast2_40_171) (windowJ winBackLast2_40_176 winBackLast2_40_181))) (windowJ (windowJ (windowJ winBackLast2_41_146 winBackLast2_41_151) (windowJ winBackLast2_41_156 winBackLast2_41_161)) (windowJ (windowJ winBackLast2_41_166 winBackLast2_41_171) (windowJ winBackLast2_41_176 winBackLast2_41_181)))) (windowS (windowJ (windowJ (windowJ winBackLast2_42_146 winBackLast2_42_151) (windowJ winBackLast2_42_156 winBackLast2_42_161)) (windowJ (windowJ winBackLast2_42_166 winBackLast2_42_171) (windowJ winBackLast2_42_176 winBackLast2_42_181))) (windowS (windowJ (windowJ (windowJ winBackLast2_43_146 winBackLast2_43_151) (windowJ winBackLast2_43_156 winBackLast2_43_161)) (windowJ (windowJ winBackLast2_43_166 winBackLast2_43_171) (windowJ winBackLast2_43_176 winBackLast2_43_181))) (windowJ (windowJ (windowJ winBackLast2_44_146 winBackLast2_44_151) (windowJ winBackLast2_44_156 winBackLast2_44_161)) (windowJ (windowJ winBackLast2_44_166 winBackLast2_44_171) (windowJ winBackLast2_44_176 winBackLast2_44_181)))))) (windowS (windowS (windowJ (windowJ (windowJ winBackLast2_45_146 winBackLast2_45_151) (windowJ winBackLast2_45_156 winBackLast2_45_161)) (windowJ (windowJ winBackLast2_45_166 winBackLast2_45_171) (windowJ winBackLast2_45_176 winBackLast2_45_181))) (windowJ (windowJ (windowJ winBackLast2_46_146 winBackLast2_46_151) (windowJ winBackLast2_46_156 winBackLast2_46_161)) (windowJ (windowJ winBackLast2_46_166 winBackLast2_46_171) (windowJ winBackLast2_46_176 winBackLast2_46_181)))) (windowS (windowJ (windowJ (windowJ winBackLast2_47_146 winBackLast2_47_151) (windowJ winBackLast2_47_156 winBackLast2_47_161)) (windowJ (windowJ winBackLast2_47_166 winBackLast2_47_171) (windowJ winBackLast2_47_176 winBackLast2_47_181))) (windowS (windowJ (windowJ (windowJ winBackLast2_48_146 winBackLast2_48_151) (windowJ winBackLast2_48_156 winBackLast2_48_161)) (windowJ (windowJ winBackLast2_48_166 winBackLast2_48_171) (windowJ winBackLast2_48_176 winBackLast2_48_181))) (windowJ (windowJ (windowJ winBackLast2_49_146 winBackLast2_49_151) (windowJ winBackLast2_49_156 winBackLast2_49_161)) (windowJ (windowJ winBackLast2_49_166 winBackLast2_49_171) (windowJ winBackLast2_49_176 winBackLast2_49_181))))))) (windowS (windowS (windowS (windowJ (windowJ (windowJ winBackLast2_50_146 winBackLast2_50_151) (windowJ winBackLast2_50_156 winBackLast2_50_161)) (windowJ (windowJ winBackLast2_50_166 winBackLast2_50_171) (windowJ winBackLast2_50_176 winBackLast2_50_181))) (windowJ (windowJ (windowJ winBackLast2_51_146 winBackLast2_51_151) (windowJ winBackLast2_51_156 winBackLast2_51_161)) (windowJ (windowJ winBackLast2_51_166 winBackLast2_51_171) (windowJ winBackLast2_51_176 winBackLast2_51_181)))) (windowS (windowJ (windowJ (windowJ winBackLast2_52_146 winBackLast2_52_151) (windowJ winBackLast2_52_156 winBackLast2_52_161)) (windowJ (windowJ winBackLast2_52_166 winBackLast2_52_171) (windowJ winBackLast2_52_176 winBackLast2_52_181))) (windowS (windowJ (windowJ (windowJ winBackLast2_53_146 winBackLast2_53_151) (windowJ winBackLast2_53_156 winBackLast2_53_161)) (windowJ (windowJ winBackLast2_53_166 winBackLast2_53_171) (windowJ winBackLast2_53_176 winBackLast2_53_181))) (windowJ (windowJ (windowJ winBackLast2_54_146 winBackLast2_54_151) (windowJ winBackLast2_54_156 winBackLast2_54_161)) (windowJ (windowJ winBackLast2_54_166 winBackLast2_54_171) (windowJ winBackLast2_54_176 winBackLast2_54_181)))))) (windowS (windowS (windowJ (windowJ (windowJ winBackLast2_55_146 winBackLast2_55_151) (windowJ winBackLast2_55_156 winBackLast2_55_161)) (windowJ (windowJ winBackLast2_55_166 winBackLast2_55_171) (windowJ winBackLast2_55_176 winBackLast2_55_181))) (windowJ (windowJ (windowJ winBackLast2_56_146 winBackLast2_56_151) (windowJ winBackLast2_56_156 winBackLast2_56_161)) (windowJ (windowJ winBackLast2_56_166 winBackLast2_56_171) (windowJ winBackLast2_56_176 winBackLast2_56_181)))) (windowS (windowJ (windowJ (windowJ winBackLast2_57_146 winBackLast2_57_151) (windowJ winBackLast2_57_156 winBackLast2_57_161)) (windowJ (windowJ winBackLast2_57_166 winBackLast2_57_171) (windowJ winBackLast2_57_176 winBackLast2_57_181))) (windowS (windowJ (windowJ (windowJ winBackLast2_58_146 winBackLast2_58_151) (windowJ winBackLast2_58_156 winBackLast2_58_161)) (windowJ (windowJ winBackLast2_58_166 winBackLast2_58_171) (windowJ winBackLast2_58_176 winBackLast2_58_181))) (windowJ (windowJ (windowJ winBackLast2_59_146 winBackLast2_59_151) (windowJ winBackLast2_59_156 winBackLast2_59_161)) (windowJ (windowJ winBackLast2_59_166 winBackLast2_59_171) (windowJ winBackLast2_59_176 winBackLast2_59_181))))))))
private theorem leafBackLast2_101 : Branch 40 146 6 5013 185 101 118 :=
  leaf (z:=130214) (d:=830) (g:=3190) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackLast2_119 : Branch 40 146 6 5013 185 119 148 :=
  leaf (z:=130214) (d:=650) (g:=4090) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackLast2_149 : Branch 40 146 6 5013 185 149 173 :=
  leaf (z:=130214) (d:=350) (g:=5590) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackLast2_174 : Branch 40 146 6 5013 185 174 185 :=
  leaf (z:=130214) (d:=100) (g:=6840) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackLast2 : Cover 40 59 6 146 185 0 := cover wBackLast2 (join (join leafBackLast2_101 leafBackLast2_119) (join leafBackLast2_149 leafBackLast2_174))
private theorem winBackLast3_40_186 : Window 40 40 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_40_186
private theorem winBackLast3_41_186 : Window 41 41 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_41_186
private theorem winBackLast3_42_186 : Window 42 42 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_42_186
private theorem winBackLast3_43_186 : Window 43 43 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_43_186
private theorem winBackLast3_44_186 : Window 44 44 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_44_186
private theorem winBackLast3_45_186 : Window 45 45 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_45_186
private theorem winBackLast3_46_186 : Window 46 46 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_46_186
private theorem winBackLast3_47_186 : Window 47 47 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_47_186
private theorem winBackLast3_48_186 : Window 48 48 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_48_186
private theorem winBackLast3_49_186 : Window 49 49 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_49_186
private theorem winBackLast3_50_186 : Window 50 50 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_50_186
private theorem winBackLast3_51_186 : Window 51 51 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_51_186
private theorem winBackLast3_52_186 : Window 52 52 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_52_186
private theorem winBackLast3_53_186 : Window 53 53 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_53_186
private theorem winBackLast3_54_186 : Window 54 54 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_54_186
private theorem winBackLast3_55_186 : Window 55 55 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_55_186
private theorem winBackLast3_56_186 : Window 56 56 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_56_186
private theorem winBackLast3_57_186 : Window 57 57 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_57_186
private theorem winBackLast3_58_186 : Window 58 58 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_58_186
private theorem winBackLast3_59_186 : Window 59 59 6 186 189 4502 :=
  stripe (fun s j => 171+(15*s+7*j)/10) (fun s j => 171+(15*s+7*j)/10) Calc.Quick.checkBackLast3_59_186
private theorem wBackLast3 : Window 40 59 6 186 189 4502 :=
  (windowS (windowS (windowS (windowS winBackLast3_40_186 winBackLast3_41_186) (windowS winBackLast3_42_186 (windowS winBackLast3_43_186 winBackLast3_44_186))) (windowS (windowS winBackLast3_45_186 winBackLast3_46_186) (windowS winBackLast3_47_186 (windowS winBackLast3_48_186 winBackLast3_49_186)))) (windowS (windowS (windowS winBackLast3_50_186 winBackLast3_51_186) (windowS winBackLast3_52_186 (windowS winBackLast3_53_186 winBackLast3_54_186))) (windowS (windowS winBackLast3_55_186 winBackLast3_56_186) (windowS winBackLast3_57_186 (windowS winBackLast3_58_186 winBackLast3_59_186)))))
private theorem leafBackLast3_101 : Branch 40 186 6 4502 189 101 146 :=
  leaf (z:=357268) (d:=870) (g:=3150) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem leafBackLast3_147 : Branch 40 186 6 4502 189 147 189 :=
  leaf (z:=357268) (d:=410) (g:=5450) (by decide) (BW.Fee.section_of' (by decide +kernel))
private theorem cBackLast3 : Cover 40 59 6 186 189 0 := cover wBackLast3 (join leafBackLast3_101 leafBackLast3_147)
theorem certifiedBackLast : Cover 40 59 6 101 189 0 := (merge (merge cBackLast0 cBackLast1) (merge cBackLast2 cBackLast3))
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.BackProof
