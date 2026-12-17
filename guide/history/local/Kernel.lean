import Std
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Local
inductive D where | none | fwd | rev deriving DecidableEq
open D
def hit (a b c : D) : Bool :=
  !((a == .none && b == .none) || (a == .none && c == .none) ||
    (b == .none && c == .none) || (a == fwd && b == fwd) ||
    (a == rev && c == fwd) || (b == rev && c == rev))
def has (n : Nat) (a : D) : Prop :=
  match a with
  | .none => n % 2 = 1
  | fwd => n / 2 % 2 = 1
  | rev => n / 4 % 2 = 1
instance (n : Nat) (a : D) : Decidable (has n a) := by cases a <;> unfold has <;> infer_instance
theorem full (x : D) : has 7 x := by cases x <;> decide

theorem split3 {x : D} (h : has 3 x) : has 1 x ∨ has 2 x := by cases x <;> revert h <;> decide
theorem split5 {x : D} (h : has 5 x) : has 1 x ∨ has 4 x := by cases x <;> revert h <;> decide
theorem split6 {x : D} (h : has 6 x) : has 2 x ∨ has 4 x := by cases x <;> revert h <;> decide
theorem split7 {x : D} (h : has 7 x) : has 1 x ∨ has 6 x := by cases x <;> revert h <;> decide
theorem step0 {x y z : D} : hit x y z → has 1 x → has 7 y → has 7 z → has 6 y := by cases x <;> cases y <;> cases z <;> decide
theorem step1 {x y z : D} : hit x y z → has 1 x → has 6 y → has 7 z → has 6 z := by cases x <;> cases y <;> cases z <;> decide
theorem step2 {x y z : D} : hit x y z → has 7 x → has 2 y → has 7 z → has 5 x := by cases x <;> cases y <;> cases z <;> decide
theorem step3 {x y z : D} : hit x y z → has 2 x → has 6 y → has 7 z → has 4 y := by cases x <;> cases y <;> cases z <;> decide
theorem step4 {x y z : D} : hit x y z → has 4 x → has 4 y → has 7 z → has 1 z := by cases x <;> cases y <;> cases z <;> decide
theorem step5 {x y z : D} : hit x y z → has 4 x → has 6 y → has 7 z → has 5 z := by cases x <;> cases y <;> cases z <;> decide
theorem step6 {x y z : D} : hit x y z → has 1 x → has 6 y → has 4 z → has 2 y := by cases x <;> cases y <;> cases z <;> decide
theorem step7 {x y z : D} : hit x y z → has 2 x → has 2 y → has 7 z → False := by cases x <;> cases y <;> cases z <;> decide
theorem step8 {x y z : D} : hit x y z → has 7 x → has 4 y → has 7 z → has 3 z := by cases x <;> cases y <;> cases z <;> decide
theorem step9 {x y z : D} : hit x y z → has 1 x → has 4 y → has 6 z → has 2 z := by cases x <;> cases y <;> cases z <;> decide
theorem step10 {x y z : D} : hit x y z → has 2 x → has 4 y → has 7 z → has 3 z := by cases x <;> cases y <;> cases z <;> decide
theorem step11 {x y z : D} : hit x y z → has 6 x → has 2 y → has 7 z → has 4 x := by cases x <;> cases y <;> cases z <;> decide
theorem step12 {x y z : D} : hit x y z → has 2 x → has 7 y → has 7 z → has 5 y := by cases x <;> cases y <;> cases z <;> decide
theorem step13 {x y z : D} : hit x y z → has 2 x → has 5 y → has 1 z → has 4 y := by cases x <;> cases y <;> cases z <;> decide
theorem step14 {x y z : D} : hit x y z → has 4 x → has 5 y → has 7 z → has 5 z := by cases x <;> cases y <;> cases z <;> decide
theorem step15 {x y z : D} : hit x y z → has 7 x → has 1 y → has 3 z → has 2 x := by cases x <;> cases y <;> cases z <;> decide
theorem step16 {x y z : D} : hit x y z → has 2 x → has 1 y → has 3 z → has 2 z := by cases x <;> cases y <;> cases z <;> decide
theorem step17 {x y z : D} : hit x y z → has 2 x → has 7 y → has 6 z → has 5 y := by cases x <;> cases y <;> cases z <;> decide
theorem step18 {x y z : D} : hit x y z → has 7 x → has 4 y → has 2 z → has 3 x := by cases x <;> cases y <;> cases z <;> decide
theorem step19 {x y z : D} : hit x y z → has 6 x → has 4 y → has 7 z → has 3 z := by cases x <;> cases y <;> cases z <;> decide
theorem step20 {x y z : D} : hit x y z → has 2 x → has 5 y → has 4 z → has 1 y := by cases x <;> cases y <;> cases z <;> decide
theorem step21 {x y z : D} : hit x y z → has 1 x → has 1 y → has 7 z → False := by cases x <;> cases y <;> cases z <;> decide
theorem step22 {x y z : D} : hit x y z → has 3 x → has 1 y → has 7 z → has 2 x := by cases x <;> cases y <;> cases z <;> decide
theorem step23 {x y z : D} : hit x y z → has 1 x → has 5 y → has 7 z → has 4 y := by cases x <;> cases y <;> cases z <;> decide
theorem step24 {x y z : D} : hit x y z → has 4 x → has 7 y → has 7 z → has 5 z := by cases x <;> cases y <;> cases z <;> decide
theorem step25 {x y z : D} : hit x y z → has 2 x → has 4 y → has 6 z → has 2 z := by cases x <;> cases y <;> cases z <;> decide
theorem step26 {x y z : D} : hit x y z → has 2 x → has 1 y → has 7 z → has 6 z := by cases x <;> cases y <;> cases z <;> decide
theorem step27 {x y z : D} : hit x y z → has 1 x → has 4 y → has 7 z → has 2 z := by cases x <;> cases y <;> cases z <;> decide
theorem step28 {x y z : D} : hit x y z → has 5 x → has 4 y → has 7 z → has 3 z := by cases x <;> cases y <;> cases z <;> decide
theorem step29 {x y z : D} : hit x y z → has 7 x → has 1 y → has 7 z → has 6 x := by cases x <;> cases y <;> cases z <;> decide
theorem step30 {x y z : D} : hit x y z → has 2 x → has 4 y → has 5 z → has 1 z := by cases x <;> cases y <;> cases z <;> decide
theorem step31 {x y z : D} : hit x y z → has 6 x → has 1 y → has 7 z → has 6 z := by cases x <;> cases y <;> cases z <;> decide
theorem step32 {x y z : D} : hit x y z → has 6 x → has 1 y → has 3 z → has 2 x := by cases x <;> cases y <;> cases z <;> decide
theorem step33 {x y z : D} : hit x y z → has 2 x → has 7 y → has 5 z → has 5 y := by cases x <;> cases y <;> cases z <;> decide
theorem step34 {x y z : D} : hit x y z → has 4 x → has 1 y → has 5 z → has 4 z := by cases x <;> cases y <;> cases z <;> decide
theorem step35 {x y z : D} : hit x y z → has 1 x → has 3 y → has 7 z → has 2 y := by cases x <;> cases y <;> cases z <;> decide
theorem step36 {x y z : D} : hit x y z → has 4 x → has 2 y → has 7 z → has 5 z := by cases x <;> cases y <;> cases z <;> decide
theorem step37 {x y z : D} : hit x y z → has 2 x → has 3 y → has 7 z → has 1 y := by cases x <;> cases y <;> cases z <;> decide
theorem step38 {x y z : D} : hit x y z → has 5 x → has 1 y → has 7 z → has 4 x := by cases x <;> cases y <;> cases z <;> decide
theorem step39 {x y z : D} : hit x y z → has 4 x → has 4 y → has 5 z → has 1 z := by cases x <;> cases y <;> cases z <;> decide
theorem step40 {x y z : D} : hit x y z → has 4 x → has 3 y → has 7 z → has 5 z := by cases x <;> cases y <;> cases z <;> decide
theorem step41 {x y z : D} : hit x y z → has 1 x → has 2 y → has 5 z → has 4 z := by cases x <;> cases y <;> cases z <;> decide
theorem step42 {x y z : D} : hit x y z → has 3 x → has 3 y → has 7 z → has 6 z := by cases x <;> cases y <;> cases z <;> decide
theorem step43 {x y z : D} : hit x y z → has 1 x → has 3 y → has 6 z → has 2 y := by cases x <;> cases y <;> cases z <;> decide
theorem step44 {x y z : D} : hit x y z → has 2 x → has 3 y → has 6 z → has 1 y := by cases x <;> cases y <;> cases z <;> decide
theorem step45 {x y z : D} : hit x y z → has 4 x → has 7 y → has 1 z → has 6 y := by cases x <;> cases y <;> cases z <;> decide
theorem step46 {x y z : D} : hit x y z → has 4 x → has 7 y → has 4 z → has 3 y := by cases x <;> cases y <;> cases z <;> decide
theorem step47 {x y z : D} : hit x y z → has 6 x → has 7 y → has 2 z → has 2 x := by cases x <;> cases y <;> cases z <;> decide
theorem step48 {x y z : D} : hit x y z → has 7 x → has 6 y → has 2 z → has 3 x := by cases x <;> cases y <;> cases z <;> decide
theorem step49 {x y z : D} : hit x y z → has 6 x → has 1 y → has 2 z → has 2 x := by cases x <;> cases y <;> cases z <;> decide
theorem step50 {x y z : D} : hit x y z → has 2 x → has 7 y → has 2 z → has 5 y := by cases x <;> cases y <;> cases z <;> decide
theorem step51 {x y z : D} : hit x y z → has 3 x → has 2 y → has 2 z → has 1 x := by cases x <;> cases y <;> cases z <;> decide
theorem step52 {x y z : D} : hit x y z → has 2 x → has 6 y → has 1 z → has 4 y := by cases x <;> cases y <;> cases z <;> decide
theorem step53 {x y z : D} : hit x y z → has 2 x → has 2 y → has 6 z → False := by cases x <;> cases y <;> cases z <;> decide
theorem step54 {x y z : D} : hit x y z → has 3 x → has 1 y → has 6 z → has 2 x := by cases x <;> cases y <;> cases z <;> decide
theorem step55 {x y z : D} : hit x y z → has 1 x → has 1 y → has 6 z → False := by cases x <;> cases y <;> cases z <;> decide
theorem step56 {x y z : D} : hit x y z → has 3 x → has 2 y → has 6 z → has 1 x := by cases x <;> cases y <;> cases z <;> decide
theorem step57 {x y z : D} : hit x y z → has 2 x → has 3 y → has 4 z → has 1 y := by cases x <;> cases y <;> cases z <;> decide
theorem step58 {x y z : D} : hit x y z → has 1 x → has 4 y → has 5 z → False := by cases x <;> cases y <;> cases z <;> decide
theorem step59 {x y z : D} : hit x y z → has 1 x → has 7 y → has 5 z → has 2 y := by cases x <;> cases y <;> cases z <;> decide
theorem step60 {x y z : D} : hit x y z → has 4 x → has 5 y → has 4 z → has 1 y := by cases x <;> cases y <;> cases z <;> decide
theorem step61 {x y z : D} : hit x y z → has 4 x → has 1 y → has 7 z → has 4 z := by cases x <;> cases y <;> cases z <;> decide
theorem step62 {x y z : D} : hit x y z → has 3 x → has 7 y → has 1 z → has 2 x := by cases x <;> cases y <;> cases z <;> decide
theorem step63 {x y z : D} : hit x y z → has 7 x → has 3 y → has 2 z → has 3 x := by cases x <;> cases y <;> cases z <;> decide
theorem step64 {x y z : D} : hit x y z → has 2 x → has 7 y → has 1 z → has 4 y := by cases x <;> cases y <;> cases z <;> decide
theorem step65 {x y z : D} : hit x y z → has 3 x → has 1 y → has 2 z → has 2 x := by cases x <;> cases y <;> cases z <;> decide
theorem step66 {x y z : D} : hit x y z → has 2 x → has 6 y → has 2 z → has 4 y := by cases x <;> cases y <;> cases z <;> decide
theorem local0 (pab paB pac pa3 pa4 pa5 pa6 pa7 pbB pbc pb3 pb4 pb5 pb6 pb7 pBc pB3 pB4 pB6 pc3 pc4 pc5 pc6 pc7 p34 p35 p36 p37 p45 p46 p47 p56 p57 p67 : D)
    (tabc : hit pab pac pbc)
    (tab3 : hit pab pa3 pb3)
    (tab4 : hit pab pa4 pb4)
    (tab5 : hit pab pa5 pb5)
    (tab6 : hit pab pa6 pb6)
    (tab7 : hit pab pa7 pb7)
    (taBc : hit paB pac pBc)
    (taB3 : hit paB pa3 pB3)
    (taB4 : hit paB pa4 pB4)
    (tac7 : hit pac pa7 pc7)
    (ta34 : hit pa3 pa4 p34)
    (ta56 : hit pa5 pa6 p56)
    (tbBc : hit pbB pbc pBc)
    (tbc3 : hit pbc pb3 pc3)
    (tbc4 : hit pbc pb4 pc4)
    (tbc5 : hit pbc pb5 pc5)
    (tbc6 : hit pbc pb6 pc6)
    (tb35 : hit pb3 pb5 p35)
    (tb36 : hit pb3 pb6 p36)
    (tb37 : hit pb3 pb7 p37)
    (tb45 : hit pb4 pb5 p45)
    (tb46 : hit pb4 pb6 p46)
    (tb47 : hit pb4 pb7 p47)
    (tb57 : hit pb5 pb7 p57)
    (tb67 : hit pb6 pb7 p67)
    (tBc6 : hit pBc pB6 pc6)
    (tc37 : hit pc3 pc7 p37)
    : False := by
  rcases split7 (full pab) with spab7|spab7
  · have hpac6 := step0 tabc spab7 (full pac) (full pbc)
    have hpa36 := step0 tab3 spab7 (full pa3) (full pb3)
    have hpa46 := step0 tab4 spab7 (full pa4) (full pb4)
    have hpa56 := step0 tab5 spab7 (full pa5) (full pb5)
    have hpa66 := step0 tab6 spab7 (full pa6) (full pb6)
    have hpa76 := step0 tab7 spab7 (full pa7) (full pb7)
    have hpbc6 := step1 tabc spab7 hpac6 (full pbc)
    have hpb36 := step1 tab3 spab7 hpa36 (full pb3)
    have hpb46 := step1 tab4 spab7 hpa46 (full pb4)
    have hpb56 := step1 tab5 spab7 hpa56 (full pb5)
    have hpb66 := step1 tab6 spab7 hpa66 (full pb6)
    have hpb76 := step1 tab7 spab7 hpa76 (full pb7)
    rcases split6 hpbc6 with spbc6|spbc6
    · have hpbB5 := step2 tbBc (full pbB) spbc6 (full pBc)
      have hpb34 := step3 tbc3 spbc6 hpb36 (full pc3)
      have hpb44 := step3 tbc4 spbc6 hpb46 (full pc4)
      have hpb54 := step3 tbc5 spbc6 hpb56 (full pc5)
      have hpb64 := step3 tbc6 spbc6 hpb66 (full pc6)
      have hp351 := step4 tb35 hpb34 hpb54 (full p35)
      have hp361 := step4 tb36 hpb34 hpb64 (full p36)
      have hp375 := step5 tb37 hpb34 hpb76 (full p37)
      have hp451 := step4 tb45 hpb44 hpb54 (full p45)
      have hp461 := step4 tb46 hpb44 hpb64 (full p46)
      have hp475 := step5 tb47 hpb44 hpb76 (full p47)
      have hp575 := step5 tb57 hpb54 hpb76 (full p57)
      have hp675 := step5 tb67 hpb64 hpb76 (full p67)
      have hpa32 := step6 tab3 spab7 hpa36 hpb34
      have hpa42 := step6 tab4 spab7 hpa46 hpb44
      have hpa52 := step6 tab5 spab7 hpa56 hpb54
      have hpa62 := step6 tab6 spab7 hpa66 hpb64
      have hpaB5 := step2 taB3 (full paB) hpa32 (full pB3)
      exact step7 ta34 hpa32 hpa42 (full p34)
    · have hpac2 := step6 tabc spab7 hpac6 spbc6
      have hpaB5 := step2 taBc (full paB) hpac2 (full pBc)
      have hpa74 := step3 tac7 hpac2 hpa76 (full pc7)
      have hpBc3 := step8 tbBc (full pbB) spbc6 (full pBc)
      have hpc35 := step5 tbc3 spbc6 hpb36 (full pc3)
      have hpc45 := step5 tbc4 spbc6 hpb46 (full pc4)
      have hpc55 := step5 tbc5 spbc6 hpb56 (full pc5)
      have hpc65 := step5 tbc6 spbc6 hpb66 (full pc6)
      have hpb72 := step9 tab7 spab7 hpa74 hpb76
      have hpc73 := step10 tac7 hpac2 hpa74 (full pc7)
      have hpb34 := step11 tb37 hpb36 hpb72 (full p37)
      have hpb44 := step11 tb47 hpb46 hpb72 (full p47)
      have hpb54 := step11 tb57 hpb56 hpb72 (full p57)
      have hpb64 := step11 tb67 hpb66 hpb72 (full p67)
      have hpa32 := step6 tab3 spab7 hpa36 hpb34
      have hpa42 := step6 tab4 spab7 hpa46 hpb44
      have hpa52 := step6 tab5 spab7 hpa56 hpb54
      have hpa62 := step6 tab6 spab7 hpa66 hpb64
      exact step7 ta34 hpa32 hpa42 (full p34)
  · rcases split6 spab7 with spab6|spab6
    · have hpac5 := step12 tabc spab6 (full pac) (full pbc)
      have hpa35 := step12 tab3 spab6 (full pa3) (full pb3)
      have hpa45 := step12 tab4 spab6 (full pa4) (full pb4)
      have hpa55 := step12 tab5 spab6 (full pa5) (full pb5)
      have hpa65 := step12 tab6 spab6 (full pa6) (full pb6)
      have hpa75 := step12 tab7 spab6 (full pa7) (full pb7)
      rcases split7 (full pbc) with spbc7|spbc7
      · have hpac4 := step13 tabc spab6 hpac5 spbc7
        have hpBc3 := step8 taBc (full paB) hpac4 (full pBc)
        have hpc75 := step14 tac7 hpac4 hpa75 (full pc7)
        have hpbB2 := step15 tbBc (full pbB) spbc7 hpBc3
        have hpb36 := step0 tbc3 spbc7 (full pb3) (full pc3)
        have hpb46 := step0 tbc4 spbc7 (full pb4) (full pc4)
        have hpb56 := step0 tbc5 spbc7 (full pb5) (full pc5)
        have hpb66 := step0 tbc6 spbc7 (full pb6) (full pc6)
        have hpBc2 := step16 tbBc hpbB2 spbc7 hpBc3
        have hpc36 := step1 tbc3 spbc7 hpb36 (full pc3)
        have hpc46 := step1 tbc4 spbc7 hpb46 (full pc4)
        have hpc56 := step1 tbc5 spbc7 hpb56 (full pc5)
        have hpc66 := step1 tbc6 spbc7 hpb66 (full pc6)
        have hpB65 := step17 tBc6 hpBc2 (full pB6) hpc66
        have hpaB3 := step18 taBc (full paB) hpac4 hpBc2
        rcases split6 hpb36 with spb36|spb36
        · have hpb54 := step3 tb35 spb36 hpb56 (full p35)
          have hpb64 := step3 tb36 spb36 hpb66 (full p36)
          have hpb75 := step12 tb37 spb36 (full pb7) (full p37)
          have hp453 := step19 tb45 hpb46 hpb54 (full p45)
          have hp463 := step19 tb46 hpb46 hpb64 (full p46)
          have hp575 := step14 tb57 hpb54 hpb75 (full p57)
          have hp675 := step14 tb67 hpb64 hpb75 (full p67)
          have hpa51 := step20 tab5 spab6 hpa55 hpb54
          have hpa61 := step20 tab6 spab6 hpa65 hpb64
          exact step21 ta56 hpa51 hpa61 (full p56)
        · have hpa31 := step20 tab3 spab6 hpa35 spb36
          have hpaB2 := step22 taB3 hpaB3 hpa31 (full pB3)
          have hpa44 := step23 ta34 hpa31 hpa45 (full p34)
          have hpc32 := step9 tbc3 spbc7 spb36 hpc36
          have hp355 := step5 tb35 spb36 hpb56 (full p35)
          have hp365 := step5 tb36 spb36 hpb66 (full p36)
          have hp375 := step24 tb37 spb36 (full pb7) (full p37)
          have hpb42 := step25 tab4 spab6 hpa44 hpb46
          have hpB36 := step26 taB3 hpaB2 hpa31 (full pB3)
          have hpB43 := step10 taB4 hpaB2 hpa44 (full pB4)
          have hp342 := step27 ta34 hpa31 hpa44 (full p34)
          have hpb54 := step3 tb45 hpb42 hpb56 (full p45)
          have hpb64 := step3 tb46 hpb42 hpb66 (full p46)
          have hpb75 := step12 tb47 hpb42 (full pb7) (full p47)
          have hp575 := step14 tb57 hpb54 hpb75 (full p57)
          have hp675 := step14 tb67 hpb64 hpb75 (full p67)
          have hpa51 := step20 tab5 spab6 hpa55 hpb54
          have hpa61 := step20 tab6 spab6 hpa65 hpb64
          exact step21 ta56 hpa51 hpa61 (full p56)
      · rcases split6 spbc7 with spbc6|spbc6
        · have hpbB5 := step2 tbBc (full pbB) spbc6 (full pBc)
          have hpb35 := step12 tbc3 spbc6 (full pb3) (full pc3)
          have hpb45 := step12 tbc4 spbc6 (full pb4) (full pc4)
          have hpb55 := step12 tbc5 spbc6 (full pb5) (full pc5)
          have hpb65 := step12 tbc6 spbc6 (full pb6) (full pc6)
          rcases split5 hpb35 with spb35|spb35
          · have hpa34 := step13 tab3 spab6 hpa35 spb35
            have hpB33 := step8 taB3 (full paB) hpa34 (full pB3)
            have hp345 := step14 ta34 hpa34 hpa45 (full p34)
            have hpc36 := step26 tbc3 spbc6 spb35 (full pc3)
            have hpb54 := step23 tb35 spb35 hpb55 (full p35)
            have hpb64 := step23 tb36 spb35 hpb65 (full p36)
            have hpb76 := step0 tb37 spb35 (full pb7) (full p37)
            have hp453 := step28 tb45 hpb45 hpb54 (full p45)
            have hp463 := step28 tb46 hpb45 hpb64 (full p46)
            have hp575 := step5 tb57 hpb54 hpb76 (full p57)
            have hp675 := step5 tb67 hpb64 hpb76 (full p67)
            have hpa51 := step20 tab5 spab6 hpa55 hpb54
            have hpa61 := step20 tab6 spab6 hpa65 hpb64
            exact step21 ta56 hpa51 hpa61 (full p56)
          · have hpa31 := step20 tab3 spab6 hpa35 spb35
            have hpaB6 := step29 taB3 (full paB) hpa31 (full pB3)
            have hpa44 := step23 ta34 hpa31 hpa45 (full p34)
            have hpc33 := step10 tbc3 spbc6 spb35 (full pc3)
            have hp355 := step14 tb35 spb35 hpb55 (full p35)
            have hp365 := step14 tb36 spb35 hpb65 (full p36)
            have hp375 := step24 tb37 spb35 (full pb7) (full p37)
            have hpb41 := step30 tab4 spab6 hpa44 hpb45
            have hpB36 := step31 taB3 hpaB6 hpa31 (full pB3)
            have hpB43 := step19 taB4 hpaB6 hpa44 (full pB4)
            have hp342 := step27 ta34 hpa31 hpa44 (full p34)
            have hpc46 := step26 tbc4 spbc6 hpb41 (full pc4)
            have hpb54 := step23 tb45 hpb41 hpb55 (full p45)
            have hpb64 := step23 tb46 hpb41 hpb65 (full p46)
            have hpb76 := step0 tb47 hpb41 (full pb7) (full p47)
            have hp575 := step5 tb57 hpb54 hpb76 (full p57)
            have hp675 := step5 tb67 hpb64 hpb76 (full p67)
            have hpa51 := step20 tab5 spab6 hpa55 hpb54
            have hpa61 := step20 tab6 spab6 hpa65 hpb64
            exact step21 ta56 hpa51 hpa61 (full p56)
        · have hpac1 := step20 tabc spab6 hpac5 spbc6
          have hpaB6 := step29 taBc (full paB) hpac1 (full pBc)
          have hpa74 := step23 tac7 hpac1 hpa75 (full pc7)
          have hpBc3 := step8 tbBc (full pbB) spbc6 (full pBc)
          have hpc35 := step24 tbc3 spbc6 (full pb3) (full pc3)
          have hpc45 := step24 tbc4 spbc6 (full pb4) (full pc4)
          have hpc55 := step24 tbc5 spbc6 (full pb5) (full pc5)
          have hpc65 := step24 tbc6 spbc6 (full pb6) (full pc6)
          have hpb73 := step10 tab7 spab6 hpa74 (full pb7)
          have hpaB2 := step32 taBc hpaB6 hpac1 hpBc3
          have hpc72 := step27 tac7 hpac1 hpa74 (full pc7)
          have hpBc2 := step16 taBc hpaB2 hpac1 hpBc3
          have hpbB3 := step18 tbBc (full pbB) spbc6 hpBc2
          have hpB65 := step33 tBc6 hpBc2 (full pB6) hpc65
          rcases split7 (full pb3) with spb37|spb37
          · have hpa34 := step13 tab3 spab6 hpa35 spb37
            have hpB33 := step10 taB3 hpaB2 hpa34 (full pB3)
            have hp345 := step14 ta34 hpa34 hpa45 (full p34)
            have hpc34 := step34 tbc3 spbc6 spb37 hpc35
            have hpb56 := step0 tb35 spb37 (full pb5) (full p35)
            have hpb66 := step0 tb36 spb37 (full pb6) (full p36)
            have hpb72 := step35 tb37 spb37 hpb73 (full p37)
            have hpb45 := step2 tb47 (full pb4) hpb72 (full p47)
            have hpb54 := step11 tb57 hpb56 hpb72 (full p57)
            have hpb64 := step11 tb67 hpb66 hpb72 (full p67)
            have hp375 := step36 tc37 hpc34 hpc72 (full p37)
            have hpa51 := step20 tab5 spab6 hpa55 hpb54
            have hpa61 := step20 tab6 spab6 hpa65 hpb64
            exact step21 ta56 hpa51 hpa61 (full p56)
          · rcases split6 spb37 with spb36|spb36
            · have hpb55 := step12 tb35 spb36 (full pb5) (full p35)
              have hpb65 := step12 tb36 spb36 (full pb6) (full p36)
              have hpb71 := step37 tb37 spb36 hpb73 (full p37)
              have hpb46 := step29 tb47 (full pb4) hpb71 (full p47)
              have hpb54 := step38 tb57 hpb55 hpb71 (full p57)
              have hpb64 := step38 tb67 hpb65 hpb71 (full p67)
              have hpa51 := step20 tab5 spab6 hpa55 hpb54
              have hpa61 := step20 tab6 spab6 hpa65 hpb64
              exact step21 ta56 hpa51 hpa61 (full p56)
            · have hpa31 := step20 tab3 spab6 hpa35 spb36
              have hpB36 := step26 taB3 hpaB2 hpa31 (full pB3)
              have hpa44 := step23 ta34 hpa31 hpa45 (full p34)
              have hpc31 := step39 tbc3 spbc6 spb36 hpc35
              have hp355 := step24 tb35 spb36 (full pb5) (full p35)
              have hp365 := step24 tb36 spb36 (full pb6) (full p36)
              have hp375 := step40 tb37 spb36 hpb73 (full p37)
              have hp374 := step41 tc37 hpc31 hpc72 hp375
              have hpb43 := step10 tab4 spab6 hpa44 (full pb4)
              have hpB43 := step10 taB4 hpaB2 hpa44 (full pB4)
              have hp342 := step27 ta34 hpa31 hpa44 (full p34)
              have hp476 := step42 tb47 hpb43 hpb73 (full p47)
              rcases split3 hpb43 with spb43|spb43
              · have hpc44 := step34 tbc4 spbc6 spb43 hpc45
                have hpb56 := step0 tb45 spb43 (full pb5) (full p45)
                have hpb66 := step0 tb46 spb43 (full pb6) (full p46)
                have hpb72 := step43 tb47 spb43 hpb73 hp476
                have hpb54 := step11 tb57 hpb56 hpb72 (full p57)
                have hpb64 := step11 tb67 hpb66 hpb72 (full p67)
                have hpa51 := step20 tab5 spab6 hpa55 hpb54
                have hpa61 := step20 tab6 spab6 hpa65 hpb64
                exact step21 ta56 hpa51 hpa61 (full p56)
              · have hpb55 := step12 tb45 spb43 (full pb5) (full p45)
                have hpb65 := step12 tb46 spb43 (full pb6) (full p46)
                have hpb71 := step44 tb47 spb43 hpb73 hp476
                have hpb54 := step38 tb57 hpb55 hpb71 (full p57)
                have hpb64 := step38 tb67 hpb65 hpb71 (full p67)
                have hpa51 := step20 tab5 spab6 hpa55 hpb54
                have hpa61 := step20 tab6 spab6 hpa65 hpb64
                exact step21 ta56 hpa51 hpa61 (full p56)
    · have hpbc5 := step24 tabc spab6 (full pac) (full pbc)
      have hpb35 := step24 tab3 spab6 (full pa3) (full pb3)
      have hpb45 := step24 tab4 spab6 (full pa4) (full pb4)
      have hpb55 := step24 tab5 spab6 (full pa5) (full pb5)
      have hpb65 := step24 tab6 spab6 (full pa6) (full pb6)
      have hpb75 := step24 tab7 spab6 (full pa7) (full pb7)
      rcases split5 hpbc5 with spbc5|spbc5
      · have hpac6 := step45 tabc spab6 (full pac) spbc5
        have hpbB6 := step29 tbBc (full pbB) spbc5 (full pBc)
        have hpb34 := step23 tbc3 spbc5 hpb35 (full pc3)
        have hpb44 := step23 tbc4 spbc5 hpb45 (full pc4)
        have hpb54 := step23 tbc5 spbc5 hpb55 (full pc5)
        have hpb64 := step23 tbc6 spbc5 hpb65 (full pc6)
        have hp351 := step4 tb35 hpb34 hpb54 (full p35)
        have hp361 := step4 tb36 hpb34 hpb64 (full p36)
        have hp375 := step14 tb37 hpb34 hpb75 (full p37)
        have hp451 := step4 tb45 hpb44 hpb54 (full p45)
        have hp461 := step4 tb46 hpb44 hpb64 (full p46)
        have hp475 := step14 tb47 hpb44 hpb75 (full p47)
        have hp575 := step14 tb57 hpb54 hpb75 (full p57)
        have hp675 := step14 tb67 hpb64 hpb75 (full p67)
        have hpa33 := step46 tab3 spab6 (full pa3) hpb34
        have hpa43 := step46 tab4 spab6 (full pa4) hpb44
        have hpa53 := step46 tab5 spab6 (full pa5) hpb54
        have hpa63 := step46 tab6 spab6 (full pa6) hpb64
        have hp346 := step42 ta34 hpa33 hpa43 (full p34)
        have hp566 := step42 ta56 hpa53 hpa63 (full p56)
        have hpBc6 := step31 tbBc hpbB6 spbc5 (full pBc)
        have hpc32 := step27 tbc3 spbc5 hpb34 (full pc3)
        have hpc42 := step27 tbc4 spbc5 hpb44 (full pc4)
        have hpc52 := step27 tbc5 spbc5 hpb54 (full pc5)
        have hpc62 := step27 tbc6 spbc5 hpb64 (full pc6)
        have hpBc2 := step47 tBc6 hpBc6 (full pB6) hpc62
        have hpc75 := step33 tc37 hpc32 (full pc7) hp375
        have hpaB3 := step48 taBc (full paB) hpac6 hpBc2
        have hpB36 := step42 taB3 hpaB3 hpa33 (full pB3)
        have hpB46 := step42 taB4 hpaB3 hpa43 (full pB4)
        have hpbB2 := step49 tbBc hpbB6 spbc5 hpBc2
        have hpB65 := step50 tBc6 hpBc2 (full pB6) hpc62
        rcases split5 hpb75 with spb75|spb75
        · have hpa76 := step45 tab7 spab6 (full pa7) spb75
          have hp374 := step34 tb37 hpb34 spb75 hp375
          have hp474 := step34 tb47 hpb44 spb75 hp475
          have hp574 := step34 tb57 hpb54 spb75 hp575
          have hp674 := step34 tb67 hpb64 spb75 hp675
          have hpc71 := step20 tc37 hpc32 hpc75 hp374
          rcases split6 hpac6 with spac6|spac6
          · have hpaB1 := step51 taBc hpaB3 spac6 hpBc2
            have hpa32 := step43 taB3 hpaB1 hpa33 hpB36
            have hpa42 := step43 taB4 hpaB1 hpa43 hpB46
            have hpa74 := step52 tac7 spac6 hpa76 hpc71
            exact step53 ta34 hpa32 hpa42 hp346
          · rcases split3 hpa33 with spa33|spa33
            · have hpaB2 := step54 taB3 hpaB3 spa33 hpB36
              have hpa41 := step44 taB4 hpaB2 hpa43 hpB46
              exact step55 ta34 spa33 hpa41 hp346
            · have hpaB1 := step56 taB3 hpaB3 spa33 hpB36
              have hpa42 := step43 taB4 hpaB1 hpa43 hpB46
              exact step53 ta34 spa33 hpa42 hp346
        · have hpa73 := step46 tab7 spab6 (full pa7) spb75
          have hp371 := step39 tb37 hpb34 spb75 hp375
          have hp471 := step39 tb47 hpb44 spb75 hp475
          have hp571 := step39 tb57 hpb54 spb75 hp575
          have hp671 := step39 tb67 hpb64 spb75 hp675
          have hpc74 := step13 tc37 hpc32 hpc75 hp371
          rcases split6 hpac6 with spac6|spac6
          · have hpaB1 := step51 taBc hpaB3 spac6 hpBc2
            have hpa32 := step43 taB3 hpaB1 hpa33 hpB36
            have hpa42 := step43 taB4 hpaB1 hpa43 hpB46
            have hpa71 := step57 tac7 spac6 hpa73 hpc74
            exact step53 ta34 hpa32 hpa42 hp346
          · rcases split3 hpa33 with spa33|spa33
            · have hpaB2 := step54 taB3 hpaB3 spa33 hpB36
              have hpa41 := step44 taB4 hpaB2 hpa43 hpB46
              exact step55 ta34 spa33 hpa41 hp346
            · have hpaB1 := step56 taB3 hpaB3 spa33 hpB36
              have hpa42 := step43 taB4 hpaB1 hpa43 hpB46
              exact step53 ta34 spa33 hpa42 hp346
      · have hpac3 := step46 tabc spab6 (full pac) spbc5
        have hpBc3 := step8 tbBc (full pbB) spbc5 (full pBc)
        have hpc35 := step14 tbc3 spbc5 hpb35 (full pc3)
        have hpc45 := step14 tbc4 spbc5 hpb45 (full pc4)
        have hpc55 := step14 tbc5 spbc5 hpb55 (full pc5)
        have hpc65 := step14 tbc6 spbc5 hpb65 (full pc6)
        rcases split5 hpb35 with spb35|spb35
        · have hpa36 := step45 tab3 spab6 (full pa3) spb35
          have hpc34 := step34 tbc3 spbc5 spb35 hpc35
          have hpb54 := step23 tb35 spb35 hpb55 (full p35)
          have hpb64 := step23 tb36 spb35 hpb65 (full p36)
          have hpb74 := step23 tb37 spb35 hpb75 (full p37)
          have hp453 := step28 tb45 hpb45 hpb54 (full p45)
          have hp463 := step28 tb46 hpb45 hpb64 (full p46)
          have hp473 := step28 tb47 hpb45 hpb74 (full p47)
          have hp571 := step4 tb57 hpb54 hpb74 (full p57)
          have hp671 := step4 tb67 hpb64 hpb74 (full p67)
          have hp375 := step24 tc37 hpc34 (full pc7) (full p37)
          have hpa53 := step46 tab5 spab6 (full pa5) hpb54
          have hpa63 := step46 tab6 spab6 (full pa6) hpb64
          have hpa73 := step46 tab7 spab6 (full pa7) hpb74
          have hpc76 := step42 tac7 hpac3 hpa73 (full pc7)
          have hp566 := step42 ta56 hpa53 hpa63 (full p56)
          have hpc51 := step39 tbc5 spbc5 hpb54 hpc55
          have hpc61 := step39 tbc6 spbc5 hpb64 hpc65
          have hp352 := step27 tb35 spb35 hpb54 (full p35)
          have hp362 := step27 tb36 spb35 hpb64 (full p36)
          exact step58 tb37 spb35 hpb74 hp375
        · have hpa33 := step46 tab3 spab6 (full pa3) spb35
          have hpc31 := step39 tbc3 spbc5 spb35 hpc35
          have hp355 := step14 tb35 spb35 hpb55 (full p35)
          have hp365 := step14 tb36 spb35 hpb65 (full p36)
          have hp375 := step14 tb37 spb35 hpb75 (full p37)
          have hpc72 := step59 tc37 hpc31 (full pc7) hp375
          have hp374 := step41 tc37 hpc31 hpc72 hp375
          have hpb71 := step60 tb37 spb35 hpb75 hp374
          have hpb44 := step38 tb47 hpb45 hpb71 (full p47)
          have hpb54 := step38 tb57 hpb55 hpb71 (full p57)
          have hpb64 := step38 tb67 hpb65 hpb71 (full p67)
          have hpa43 := step46 tab4 spab6 (full pa4) hpb44
          have hpa53 := step46 tab5 spab6 (full pa5) hpb54
          have hpa63 := step46 tab6 spab6 (full pa6) hpb64
          have hpa76 := step45 tab7 spab6 (full pa7) hpb71
          have hp346 := step42 ta34 hpa33 hpa43 (full p34)
          have hp566 := step42 ta56 hpa53 hpa63 (full p56)
          have hpc41 := step39 tbc4 spbc5 hpb44 hpc45
          have hpc51 := step39 tbc5 spbc5 hpb54 hpc55
          have hpc61 := step39 tbc6 spbc5 hpb64 hpc65
          have hp351 := step39 tb35 spb35 hpb54 hp355
          have hp361 := step39 tb36 spb35 hpb64 hp365
          have hp451 := step4 tb45 hpb44 hpb54 (full p45)
          have hp461 := step4 tb46 hpb44 hpb64 (full p46)
          have hp474 := step61 tb47 hpb44 hpb71 (full p47)
          have hp574 := step61 tb57 hpb54 hpb71 (full p57)
          have hp674 := step61 tb67 hpb64 hpb71 (full p67)
          have hpBc2 := step62 tBc6 hpBc3 (full pB6) hpc61
          have hpaB3 := step63 taBc (full paB) hpac3 hpBc2
          have hpB36 := step42 taB3 hpaB3 hpa33 (full pB3)
          have hpB46 := step42 taB4 hpaB3 hpa43 (full pB4)
          have hpbB3 := step18 tbBc (full pbB) spbc5 hpBc2
          have hpB64 := step64 tBc6 hpBc2 (full pB6) hpc61
          rcases split3 hpac3 with spac3|spac3
          · have hpaB2 := step65 taBc hpaB3 spac3 hpBc2
            have hpa31 := step44 taB3 hpaB2 hpa33 hpB36
            have hpa41 := step44 taB4 hpaB2 hpa43 hpB46
            exact step55 ta34 hpa31 hpa41 hp346
          · have hpaB1 := step51 taBc hpaB3 spac3 hpBc2
            have hpa32 := step43 taB3 hpaB1 hpa33 hpB36
            have hpa42 := step43 taB4 hpaB1 hpa43 hpB46
            have hpa74 := step66 tac7 spac3 hpa76 hpc72
            exact step53 ta34 hpa32 hpa42 hp346
#print axioms local0
theorem step67 {x y z : D} : hit x y z → has 7 x → has 5 y → has 5 z → has 6 x := by cases x <;> cases y <;> cases z <;> decide
theorem step68 {x y z : D} : hit x y z → has 6 x → has 4 y → has 4 z → False := by cases x <;> cases y <;> cases z <;> decide
theorem step69 {x y z : D} : hit x y z → has 6 x → has 1 y → has 1 z → False := by cases x <;> cases y <;> cases z <;> decide
theorem step70 {x y z : D} : hit x y z → has 4 x → has 4 y → has 3 z → has 1 z := by cases x <;> cases y <;> cases z <;> decide
theorem step71 {x y z : D} : hit x y z → has 7 x → has 3 y → has 1 z → has 4 x := by cases x <;> cases y <;> cases z <;> decide
theorem step72 {x y z : D} : hit x y z → has 4 x → has 3 y → has 1 z → has 2 y := by cases x <;> cases y <;> cases z <;> decide
theorem step73 {x y z : D} : hit x y z → has 4 x → has 6 y → has 4 z → has 2 y := by cases x <;> cases y <;> cases z <;> decide
theorem step74 {x y z : D} : hit x y z → has 7 x → has 2 y → has 3 z → has 5 x := by cases x <;> cases y <;> cases z <;> decide
theorem step75 {x y z : D} : hit x y z → has 1 x → has 4 y → has 3 z → has 2 z := by cases x <;> cases y <;> cases z <;> decide
theorem step76 {x y z : D} : hit x y z → has 5 x → has 2 y → has 2 z → has 1 x := by cases x <;> cases y <;> cases z <;> decide
theorem step77 {x y z : D} : hit x y z → has 3 x → has 5 y → has 5 z → has 2 x := by cases x <;> cases y <;> cases z <;> decide
theorem step78 {x y z : D} : hit x y z → has 2 x → has 1 y → has 5 z → has 4 z := by cases x <;> cases y <;> cases z <;> decide
theorem step79 {x y z : D} : hit x y z → has 6 x → has 7 y → has 4 z → has 3 y := by cases x <;> cases y <;> cases z <;> decide
theorem step80 {x y z : D} : hit x y z → has 3 x → has 3 y → has 5 z → has 4 z := by cases x <;> cases y <;> cases z <;> decide
theorem step81 {x y z : D} : hit x y z → has 5 x → has 2 y → has 1 z → has 4 x := by cases x <;> cases y <;> cases z <;> decide
theorem step82 {x y z : D} : hit x y z → has 7 x → has 1 y → has 2 z → has 2 x := by cases x <;> cases y <;> cases z <;> decide
theorem step83 {x y z : D} : hit x y z → has 3 x → has 4 y → has 5 z → has 2 x := by cases x <;> cases y <;> cases z <;> decide
theorem step84 {x y z : D} : hit x y z → has 3 x → has 7 y → has 4 z → has 3 y := by cases x <;> cases y <;> cases z <;> decide
theorem step85 {x y z : D} : hit x y z → has 1 x → has 6 y → has 5 z → has 2 y := by cases x <;> cases y <;> cases z <;> decide
theorem step86 {x y z : D} : hit x y z → has 1 x → has 3 y → has 5 z → has 2 y := by cases x <;> cases y <;> cases z <;> decide
theorem step87 {x y z : D} : hit x y z → has 7 x → has 5 y → has 4 z → has 6 x := by cases x <;> cases y <;> cases z <;> decide
theorem step88 {x y z : D} : hit x y z → has 5 x → has 7 y → has 1 z → has 4 x := by cases x <;> cases y <;> cases z <;> decide
theorem step89 {x y z : D} : hit x y z → has 7 x → has 1 y → has 1 z → False := by cases x <;> cases y <;> cases z <;> decide
theorem step90 {x y z : D} : hit x y z → has 5 x → has 7 y → has 3 z → has 6 y := by cases x <;> cases y <;> cases z <;> decide
theorem step91 {x y z : D} : hit x y z → has 5 x → has 1 y → has 3 z → False := by cases x <;> cases y <;> cases z <;> decide
theorem step92 {x y z : D} : hit x y z → has 1 x → has 3 y → has 3 z → has 2 y := by cases x <;> cases y <;> cases z <;> decide
theorem step93 {x y z : D} : hit x y z → has 1 x → has 2 y → has 3 z → has 2 z := by cases x <;> cases y <;> cases z <;> decide
theorem step94 {x y z : D} : hit x y z → has 7 x → has 4 y → has 4 z → False := by cases x <;> cases y <;> cases z <;> decide
theorem step95 {x y z : D} : hit x y z → has 2 x → has 3 y → has 3 z → has 1 y := by cases x <;> cases y <;> cases z <;> decide
theorem step96 {x y z : D} : hit x y z → has 4 x → has 3 y → has 3 z → has 2 y := by cases x <;> cases y <;> cases z <;> decide
theorem step97 {x y z : D} : hit x y z → has 4 x → has 2 y → has 3 z → has 1 z := by cases x <;> cases y <;> cases z <;> decide
theorem step98 {x y z : D} : hit x y z → has 1 x → has 2 y → has 7 z → has 6 z := by cases x <;> cases y <;> cases z <;> decide
theorem step99 {x y z : D} : hit x y z → has 4 x → has 2 y → has 6 z → has 4 z := by cases x <;> cases y <;> cases z <;> decide
theorem step100 {x y z : D} : hit x y z → has 4 x → has 2 y → has 2 z → False := by cases x <;> cases y <;> cases z <;> decide
theorem step101 {x y z : D} : hit x y z → has 1 x → has 2 y → has 1 z → False := by cases x <;> cases y <;> cases z <;> decide
theorem local1 (pbc pb3 pb4 pb5 pb6 pb7 pc3 pc4 pc5 pc6 pc7 p34 p35 p36 p37 p45 p46 p47 p56 p57 p67 : D)
    (tbc3 : hit pbc pb3 pc3)
    (tbc4 : hit pbc pb4 pc4)
    (tbc5 : hit pbc pb5 pc5)
    (tbc6 : hit pbc pb6 pc6)
    (tb35 : hit pb3 pb5 p35)
    (tb36 : hit pb3 pb6 p36)
    (tb37 : hit pb3 pb7 p37)
    (tb45 : hit pb4 pb5 p45)
    (tb46 : hit pb4 pb6 p46)
    (tb47 : hit pb4 pb7 p47)
    (tb57 : hit pb5 pb7 p57)
    (tb67 : hit pb6 pb7 p67)
    (tc37 : hit pc3 pc7 p37)
    (tc57 : hit pc5 pc7 p57)
    (tc67 : hit pc6 pc7 p67)
    (t346 : hit p34 p36 p46)
    (t347 : hit p34 p37 p47)
    (t567 : hit p56 p57 p67)
    : False := by
  rcases split7 (full pbc) with spbc7|spbc7
  · have hpb36 := step0 tbc3 spbc7 (full pb3) (full pc3)
    have hpb46 := step0 tbc4 spbc7 (full pb4) (full pc4)
    have hpb56 := step0 tbc5 spbc7 (full pb5) (full pc5)
    have hpb66 := step0 tbc6 spbc7 (full pb6) (full pc6)
    have hpc36 := step1 tbc3 spbc7 hpb36 (full pc3)
    have hpc46 := step1 tbc4 spbc7 hpb46 (full pc4)
    have hpc56 := step1 tbc5 spbc7 hpb56 (full pc5)
    have hpc66 := step1 tbc6 spbc7 hpb66 (full pc6)
    rcases split6 hpb36 with spb36|spb36
    · have hpb54 := step3 tb35 spb36 hpb56 (full p35)
      have hpb64 := step3 tb36 spb36 hpb66 (full p36)
      have hpb75 := step12 tb37 spb36 (full pb7) (full p37)
      have hp453 := step19 tb45 hpb46 hpb54 (full p45)
      have hp463 := step19 tb46 hpb46 hpb64 (full p46)
      have hp575 := step14 tb57 hpb54 hpb75 (full p57)
      have hp675 := step14 tb67 hpb64 hpb75 (full p67)
      have hp566 := step67 t567 (full p56) hp575 hp675
      have hpc52 := step9 tbc5 spbc7 hpb54 hpc56
      have hpc62 := step9 tbc6 spbc7 hpb64 hpc66
      have hp353 := step10 tb35 spb36 hpb54 (full p35)
      have hp363 := step10 tb36 spb36 hpb64 (full p36)
      have hpc75 := step33 tc57 hpc52 (full pc7) hp575
      rcases split6 hpb46 with spb46|spb46
      · rcases split5 hpb75 with spb75|spb75
        · have hp376 := step26 tb37 spb36 spb75 (full p37)
          have hp476 := step26 tb47 spb46 spb75 (full p47)
          have hp574 := step34 tb57 hpb54 spb75 hp575
          have hp674 := step34 tb67 hpb64 spb75 hp675
          have hpc71 := step20 tc57 hpc52 hpc75 hp574
          exact step68 t567 hp566 hp574 hp674
        · have hp373 := step10 tb37 spb36 spb75 (full p37)
          have hp473 := step10 tb47 spb46 spb75 (full p47)
          have hp571 := step39 tb57 hpb54 spb75 hp575
          have hp671 := step39 tb67 hpb64 spb75 hp675
          have hpc74 := step13 tc57 hpc52 hpc75 hp571
          exact step69 t567 hp566 hp571 hp671
      · have hpc42 := step9 tbc4 spbc7 spb46 hpc46
        have hp451 := step70 tb45 spb46 hpb54 hp453
        have hp461 := step70 tb46 spb46 hpb64 hp463
        have hp475 := step14 tb47 spb46 hpb75 (full p47)
        have hp344 := step71 t346 (full p34) hp363 hp461
        have hp362 := step72 t346 hp344 hp363 hp461
        rcases split5 hpb75 with spb75|spb75
        · have hp376 := step26 tb37 spb36 spb75 (full p37)
          have hp474 := step34 tb47 spb46 spb75 hp475
          have hp574 := step34 tb57 hpb54 spb75 hp575
          have hp674 := step34 tb67 hpb64 spb75 hp675
          have hpc71 := step20 tc57 hpc52 hpc75 hp574
          have hp372 := step73 t347 hp344 hp376 hp474
          exact step68 t567 hp566 hp574 hp674
        · have hp373 := step10 tb37 spb36 spb75 (full p37)
          have hp471 := step39 tb47 spb46 spb75 hp475
          have hp571 := step39 tb57 hpb54 spb75 hp575
          have hp671 := step39 tb67 hpb64 spb75 hp675
          have hpc74 := step13 tc57 hpc52 hpc75 hp571
          have hp372 := step72 t347 hp344 hp373 hp471
          exact step69 t567 hp566 hp571 hp671
    · have hpc32 := step9 tbc3 spbc7 spb36 hpc36
      have hp355 := step5 tb35 spb36 hpb56 (full p35)
      have hp365 := step5 tb36 spb36 hpb66 (full p36)
      have hp375 := step24 tb37 spb36 (full pb7) (full p37)
      have hpc75 := step33 tc37 hpc32 (full pc7) hp375
      rcases split6 hpb46 with spb46|spb46
      · have hpb54 := step3 tb45 spb46 hpb56 (full p45)
        have hpb64 := step3 tb46 spb46 hpb66 (full p46)
        have hpb75 := step12 tb47 spb46 (full pb7) (full p47)
        have hp575 := step14 tb57 hpb54 hpb75 (full p57)
        have hp675 := step14 tb67 hpb64 hpb75 (full p67)
        have hp566 := step67 t567 (full p56) hp575 hp675
        have hpc52 := step9 tbc5 spbc7 hpb54 hpc56
        have hpc62 := step9 tbc6 spbc7 hpb64 hpc66
        have hp351 := step39 tb35 spb36 hpb54 hp355
        have hp361 := step39 tb36 spb36 hpb64 hp365
        have hp453 := step10 tb45 spb46 hpb54 (full p45)
        have hp463 := step10 tb46 spb46 hpb64 (full p46)
        have hp342 := step15 t346 (full p34) hp361 hp463
        have hp462 := step16 t346 hp342 hp361 hp463
        rcases split5 hpb75 with spb75|spb75
        · have hp374 := step34 tb37 spb36 spb75 hp375
          have hp476 := step26 tb47 spb46 spb75 (full p47)
          have hp574 := step34 tb57 hpb54 spb75 hp575
          have hp674 := step34 tb67 hpb64 spb75 hp675
          have hpc71 := step20 tc37 hpc32 hpc75 hp374
          have hp472 := step25 t347 hp342 hp374 hp476
          exact step68 t567 hp566 hp574 hp674
        · have hp371 := step39 tb37 spb36 spb75 hp375
          have hp473 := step10 tb47 spb46 spb75 (full p47)
          have hp571 := step39 tb57 hpb54 spb75 hp575
          have hp671 := step39 tb67 hpb64 spb75 hp675
          have hpc74 := step13 tc37 hpc32 hpc75 hp371
          have hp472 := step16 t347 hp342 hp371 hp473
          exact step69 t567 hp566 hp571 hp671
      · have hpc42 := step9 tbc4 spbc7 spb46 hpc46
        have hp455 := step5 tb45 spb46 hpb56 (full p45)
        have hp465 := step5 tb46 spb46 hpb66 (full p46)
        have hp475 := step24 tb47 spb46 (full pb7) (full p47)
        have hp346 := step67 t346 (full p34) hp365 hp465
        rcases split6 hpb56 with spb56|spb56
        · have hpb75 := step12 tb57 spb56 (full pb7) (full p57)
          rcases split6 hpb66 with spb66|spb66
          · rcases split5 hpb75 with spb75|spb75
            · have hp374 := step34 tb37 spb36 spb75 hp375
              have hp474 := step34 tb47 spb46 spb75 hp475
              have hp576 := step26 tb57 spb56 spb75 (full p57)
              have hp676 := step26 tb67 spb66 spb75 (full p67)
              have hpc71 := step20 tc37 hpc32 hpc75 hp374
              exact step68 t347 hp346 hp374 hp474
            · have hp371 := step39 tb37 spb36 spb75 hp375
              have hp471 := step39 tb47 spb46 spb75 hp475
              have hp573 := step10 tb57 spb56 spb75 (full p57)
              have hp673 := step10 tb67 spb66 spb75 (full p67)
              have hpc74 := step13 tc37 hpc32 hpc75 hp371
              exact step69 t347 hp346 hp371 hp471
          · have hpc62 := step9 tbc6 spbc7 spb66 hpc66
            have hp361 := step39 tb36 spb36 spb66 hp365
            have hp461 := step39 tb46 spb46 spb66 hp465
            have hp675 := step14 tb67 spb66 hpb75 (full p67)
            exact step69 t346 hp346 hp361 hp461
        · have hpc52 := step9 tbc5 spbc7 spb56 hpc56
          have hp351 := step39 tb35 spb36 spb56 hp355
          have hp451 := step39 tb45 spb46 spb56 hp455
          have hp575 := step24 tb57 spb56 (full pb7) (full p57)
          rcases split6 hpb66 with spb66|spb66
          · have hpb75 := step12 tb67 spb66 (full pb7) (full p67)
            rcases split5 hpb75 with spb75|spb75
            · have hp374 := step34 tb37 spb36 spb75 hp375
              have hp474 := step34 tb47 spb46 spb75 hp475
              have hp574 := step34 tb57 spb56 spb75 hp575
              have hp676 := step26 tb67 spb66 spb75 (full p67)
              have hpc71 := step20 tc37 hpc32 hpc75 hp374
              exact step68 t347 hp346 hp374 hp474
            · have hp371 := step39 tb37 spb36 spb75 hp375
              have hp471 := step39 tb47 spb46 spb75 hp475
              have hp571 := step39 tb57 spb56 spb75 hp575
              have hp673 := step10 tb67 spb66 spb75 (full p67)
              have hpc74 := step13 tc37 hpc32 hpc75 hp371
              exact step69 t347 hp346 hp371 hp471
          · have hpc62 := step9 tbc6 spbc7 spb66 hpc66
            have hp361 := step39 tb36 spb36 spb66 hp365
            have hp461 := step39 tb46 spb46 spb66 hp465
            have hp675 := step24 tb67 spb66 (full pb7) (full p67)
            exact step69 t346 hp346 hp361 hp461
  · rcases split6 spbc7 with spbc6|spbc6
    · have hpb35 := step12 tbc3 spbc6 (full pb3) (full pc3)
      have hpb45 := step12 tbc4 spbc6 (full pb4) (full pc4)
      have hpb55 := step12 tbc5 spbc6 (full pb5) (full pc5)
      have hpb65 := step12 tbc6 spbc6 (full pb6) (full pc6)
      rcases split5 hpb35 with spb35|spb35
      · have hpc36 := step26 tbc3 spbc6 spb35 (full pc3)
        have hpb54 := step23 tb35 spb35 hpb55 (full p35)
        have hpb64 := step23 tb36 spb35 hpb65 (full p36)
        have hpb76 := step0 tb37 spb35 (full pb7) (full p37)
        have hp453 := step28 tb45 hpb45 hpb54 (full p45)
        have hp463 := step28 tb46 hpb45 hpb64 (full p46)
        have hp575 := step5 tb57 hpb54 hpb76 (full p57)
        have hp675 := step5 tb67 hpb64 hpb76 (full p67)
        have hp566 := step67 t567 (full p56) hp575 hp675
        have hpc53 := step10 tbc5 spbc6 hpb54 (full pc5)
        have hpc63 := step10 tbc6 spbc6 hpb64 (full pc6)
        have hp352 := step27 tb35 spb35 hpb54 (full p35)
        have hp362 := step27 tb36 spb35 hpb64 (full p36)
        have hp376 := step1 tb37 spb35 hpb76 (full p37)
        have hp345 := step74 t346 (full p34) hp362 hp463
        rcases split5 hpb45 with spb45|spb45
        · have hpc46 := step26 tbc4 spbc6 spb45 (full pc4)
          have hp452 := step75 tb45 spb45 hpb54 hp453
          have hp462 := step75 tb46 spb45 hpb64 hp463
          have hp476 := step1 tb47 spb45 hpb76 (full p47)
          have hp341 := step76 t346 hp345 hp362 hp462
          rcases split6 hpb76 with spb76|spb76
          · rcases split6 hp376 with sp376|sp376
            · have hpc32 := step47 tc37 hpc36 (full pc7) sp376
              have hpc75 := step50 tc37 hpc32 (full pc7) sp376
              have hpc52 := step77 tc57 hpc53 hpc75 hp575
              have hpc62 := step77 tc67 hpc63 hpc75 hp675
              rcases split5 hp575 with sp575|sp575
              · have hpc74 := step13 tc57 hpc52 hpc75 sp575
                have hp671 := step30 tc67 hpc62 hpc74 hp675
                exact step69 t567 hp566 sp575 hp671
              · have hpc71 := step20 tc57 hpc52 hpc75 sp575
                have hp674 := step78 tc67 hpc62 hpc71 hp675
                exact step68 t567 hp566 sp575 hp674
            · have hpc73 := step79 tc37 hpc36 (full pc7) sp376
              have hp574 := step80 tc57 hpc53 hpc73 hp575
              have hp674 := step80 tc67 hpc63 hpc73 hp675
              have hp472 := step9 t347 hp341 sp376 hp476
              exact step68 t567 hp566 hp574 hp674
          · have hp372 := step9 tb37 spb35 spb76 hp376
            have hp472 := step9 tb47 spb45 spb76 hp476
            have hp571 := step39 tb57 hpb54 spb76 hp575
            have hp671 := step39 tb67 hpb64 spb76 hp675
            have hpc32 := step47 tc37 hpc36 (full pc7) hp372
            have hpc52 := step62 tc57 hpc53 (full pc7) hp571
            have hpc62 := step62 tc67 hpc63 (full pc7) hp671
            exact step69 t567 hp566 hp571 hp671
        · have hpc43 := step10 tbc4 spbc6 spb45 (full pc4)
          have hp451 := step70 tb45 spb45 hpb54 hp453
          have hp461 := step70 tb46 spb45 hpb64 hp463
          have hp475 := step5 tb47 spb45 hpb76 (full p47)
          have hp344 := step81 t346 hp345 hp362 hp461
          rcases split6 hpb76 with spb76|spb76
          · rcases split6 hp376 with sp376|sp376
            · have hpc32 := step47 tc37 hpc36 (full pc7) sp376
              have hpc75 := step50 tc37 hpc32 (full pc7) sp376
              have hpc52 := step77 tc57 hpc53 hpc75 hp575
              have hpc62 := step77 tc67 hpc63 hpc75 hp675
              rcases split5 hp575 with sp575|sp575
              · have hpc74 := step13 tc57 hpc52 hpc75 sp575
                have hp671 := step30 tc67 hpc62 hpc74 hp675
                exact step69 t567 hp566 sp575 hp671
              · have hpc71 := step20 tc57 hpc52 hpc75 sp575
                have hp674 := step78 tc67 hpc62 hpc71 hp675
                exact step68 t567 hp566 sp575 hp674
            · have hpc73 := step79 tc37 hpc36 (full pc7) sp376
              have hp574 := step80 tc57 hpc53 hpc73 hp575
              have hp674 := step80 tc67 hpc63 hpc73 hp675
              have hp471 := step39 t347 hp344 sp376 hp475
              exact step68 t567 hp566 hp574 hp674
          · have hp372 := step9 tb37 spb35 spb76 hp376
            have hp471 := step39 tb47 spb45 spb76 hp475
            have hp571 := step39 tb57 hpb54 spb76 hp575
            have hp671 := step39 tb67 hpb64 spb76 hp675
            have hpc32 := step47 tc37 hpc36 (full pc7) hp372
            have hpc52 := step62 tc57 hpc53 (full pc7) hp571
            have hpc62 := step62 tc67 hpc63 (full pc7) hp671
            exact step69 t567 hp566 hp571 hp671
      · have hpc33 := step10 tbc3 spbc6 spb35 (full pc3)
        have hp355 := step14 tb35 spb35 hpb55 (full p35)
        have hp365 := step14 tb36 spb35 hpb65 (full p36)
        have hp375 := step24 tb37 spb35 (full pb7) (full p37)
        rcases split5 hpb45 with spb45|spb45
        · have hpc46 := step26 tbc4 spbc6 spb45 (full pc4)
          have hpb54 := step23 tb45 spb45 hpb55 (full p45)
          have hpb64 := step23 tb46 spb45 hpb65 (full p46)
          have hpb76 := step0 tb47 spb45 (full pb7) (full p47)
          have hp575 := step5 tb57 hpb54 hpb76 (full p57)
          have hp675 := step5 tb67 hpb64 hpb76 (full p67)
          have hp566 := step67 t567 (full p56) hp575 hp675
          have hpc53 := step10 tbc5 spbc6 hpb54 (full pc5)
          have hpc63 := step10 tbc6 spbc6 hpb64 (full pc6)
          have hp351 := step39 tb35 spb35 hpb54 hp355
          have hp361 := step39 tb36 spb35 hpb64 hp365
          have hp452 := step27 tb45 spb45 hpb54 (full p45)
          have hp462 := step27 tb46 spb45 hpb64 (full p46)
          have hp476 := step1 tb47 spb45 hpb76 (full p47)
          have hp342 := step82 t346 (full p34) hp361 hp462
          rcases split6 hpb76 with spb76|spb76
          · rcases split5 hp375 with sp375|sp375
            · have hpc32 := step62 tc37 hpc33 (full pc7) sp375
              have hpc74 := step64 tc37 hpc32 (full pc7) sp375
              have hpc52 := step83 tc57 hpc53 hpc74 hp575
              have hpc62 := step83 tc67 hpc63 hpc74 hp675
              have hp571 := step30 tc57 hpc52 hpc74 hp575
              have hp671 := step30 tc67 hpc62 hpc74 hp675
              exact step69 t567 hp566 hp571 hp671
            · have hpc73 := step84 tc37 hpc33 (full pc7) sp375
              have hp574 := step80 tc57 hpc53 hpc73 hp575
              have hp674 := step80 tc67 hpc63 hpc73 hp675
              have hp472 := step25 t347 hp342 sp375 hp476
              exact step68 t567 hp566 hp574 hp674
          · have hp371 := step39 tb37 spb35 spb76 hp375
            have hp472 := step9 tb47 spb45 spb76 hp476
            have hp571 := step39 tb57 hpb54 spb76 hp575
            have hp671 := step39 tb67 hpb64 spb76 hp675
            have hpc32 := step62 tc37 hpc33 (full pc7) hp371
            have hpc52 := step62 tc57 hpc53 (full pc7) hp571
            have hpc62 := step62 tc67 hpc63 (full pc7) hp671
            exact step69 t567 hp566 hp571 hp671
        · have hpc43 := step10 tbc4 spbc6 spb45 (full pc4)
          have hp455 := step14 tb45 spb45 hpb55 (full p45)
          have hp465 := step14 tb46 spb45 hpb65 (full p46)
          have hp475 := step24 tb47 spb45 (full pb7) (full p47)
          have hp346 := step67 t346 (full p34) hp365 hp465
          rcases split5 hpb55 with spb55|spb55
          · have hpc56 := step26 tbc5 spbc6 spb55 (full pc5)
            have hp354 := step34 tb35 spb35 spb55 hp355
            have hp454 := step34 tb45 spb45 spb55 hp455
            have hpb76 := step0 tb57 spb55 (full pb7) (full p57)
            have hp576 := step1 tb57 spb55 hpb76 (full p57)
            rcases split5 hpb65 with spb65|spb65
            · have hpc66 := step26 tbc6 spbc6 spb65 (full pc6)
              have hp364 := step34 tb36 spb35 spb65 hp365
              have hp464 := step34 tb46 spb45 spb65 hp465
              have hp676 := step1 tb67 spb65 hpb76 (full p67)
              exact step68 t346 hp346 hp364 hp464
            · have hpc63 := step10 tbc6 spbc6 spb65 (full pc6)
              have hp361 := step39 tb36 spb35 spb65 hp365
              have hp461 := step39 tb46 spb45 spb65 hp465
              have hp675 := step5 tb67 spb65 hpb76 (full p67)
              exact step69 t346 hp346 hp361 hp461
          · have hpc53 := step10 tbc5 spbc6 spb55 (full pc5)
            have hp351 := step39 tb35 spb35 spb55 hp355
            have hp451 := step39 tb45 spb45 spb55 hp455
            have hp575 := step24 tb57 spb55 (full pb7) (full p57)
            rcases split5 hpb65 with spb65|spb65
            · have hpc66 := step26 tbc6 spbc6 spb65 (full pc6)
              have hp364 := step34 tb36 spb35 spb65 hp365
              have hp464 := step34 tb46 spb45 spb65 hp465
              have hpb76 := step0 tb67 spb65 (full pb7) (full p67)
              exact step68 t346 hp346 hp364 hp464
            · have hpc63 := step10 tbc6 spbc6 spb65 (full pc6)
              have hp361 := step39 tb36 spb35 spb65 hp365
              have hp461 := step39 tb46 spb45 spb65 hp465
              have hp675 := step24 tb67 spb65 (full pb7) (full p67)
              exact step69 t346 hp346 hp361 hp461
    · have hpc35 := step24 tbc3 spbc6 (full pb3) (full pc3)
      have hpc45 := step24 tbc4 spbc6 (full pb4) (full pc4)
      have hpc55 := step24 tbc5 spbc6 (full pb5) (full pc5)
      have hpc65 := step24 tbc6 spbc6 (full pb6) (full pc6)
      rcases split7 (full pb3) with spb37|spb37
      · have hpc34 := step34 tbc3 spbc6 spb37 hpc35
        have hpb56 := step0 tb35 spb37 (full pb5) (full p35)
        have hpb66 := step0 tb36 spb37 (full pb6) (full p36)
        have hpb76 := step0 tb37 spb37 (full pb7) (full p37)
        have hp375 := step24 tc37 hpc34 (full pc7) (full p37)
        have hp356 := step1 tb35 spb37 hpb56 (full p35)
        have hp366 := step1 tb36 spb37 hpb66 (full p36)
        have hpb72 := step85 tb37 spb37 hpb76 hp375
        have hpb45 := step2 tb47 (full pb4) hpb72 (full p47)
        have hpb54 := step11 tb57 hpb56 hpb72 (full p57)
        have hpb64 := step11 tb67 hpb66 hpb72 (full p67)
        have hpc51 := step39 tbc5 spbc6 hpb54 hpc55
        have hpc61 := step39 tbc6 spbc6 hpb64 hpc65
        have hp352 := step9 tb35 spb37 hpb54 hp356
        have hp362 := step9 tb36 spb37 hpb64 hp366
        have hp374 := step41 tb37 spb37 hpb72 hp375
        have hp453 := step28 tb45 hpb45 hpb54 (full p45)
        have hp463 := step28 tb46 hpb45 hpb64 (full p46)
        have hp575 := step36 tb57 hpb54 hpb72 (full p57)
        have hp675 := step36 tb67 hpb64 hpb72 (full p67)
        have hpc73 := step46 tc37 hpc34 (full pc7) hp374
        have hpc72 := step86 tc57 hpc51 hpc73 hp575
        have hp674 := step41 tc67 hpc61 hpc72 hp675
        have hp345 := step74 t346 (full p34) hp362 hp463
        have hp473 := step28 t347 hp345 hp374 (full p47)
        have hp566 := step87 t567 (full p56) hp575 hp674
        have hp574 := step41 tc57 hpc51 hpc72 hp575
        exact step68 t567 hp566 hp574 hp674
      · rcases split6 spb37 with spb36|spb36
        · have hpb55 := step12 tb35 spb36 (full pb5) (full p35)
          have hpb65 := step12 tb36 spb36 (full pb6) (full p36)
          have hpb75 := step12 tb37 spb36 (full pb7) (full p37)
          rcases split7 (full pb4) with spb47|spb47
          · have hpc44 := step34 tbc4 spbc6 spb47 hpc45
            have hpb54 := step23 tb45 spb47 hpb55 (full p45)
            have hpb64 := step23 tb46 spb47 hpb65 (full p46)
            have hpb74 := step23 tb47 spb47 hpb75 (full p47)
            have hp571 := step4 tb57 hpb54 hpb74 (full p57)
            have hp671 := step4 tb67 hpb64 hpb74 (full p67)
            have hpc54 := step88 tc57 hpc55 (full pc7) hp571
            have hpc64 := step88 tc67 hpc65 (full pc7) hp671
            exact step89 t567 (full p56) hp571 hp671
          · rcases split6 spb47 with spb46|spb46
            · rcases split5 hpb55 with spb55|spb55
              · have hpc54 := step34 tbc5 spbc6 spb55 hpc55
                have hp356 := step26 tb35 spb36 spb55 (full p35)
                have hp456 := step26 tb45 spb46 spb55 (full p45)
                have hpb74 := step23 tb57 spb55 hpb75 (full p57)
                have hp673 := step28 tb67 hpb65 hpb74 (full p67)
                have hp575 := step24 tc57 hpc54 (full pc7) (full p57)
                have hpc76 := step90 tc67 hpc65 (full pc7) hp673
                have hp373 := step10 tb37 spb36 hpb74 (full p37)
                have hp473 := step10 tb47 spb46 hpb74 (full p47)
                exact step58 tb57 spb55 hpb74 hp575
              · have hpc51 := step39 tbc5 spbc6 spb55 hpc55
                have hp353 := step10 tb35 spb36 spb55 (full p35)
                have hp453 := step10 tb45 spb46 spb55 (full p45)
                have hp575 := step14 tb57 spb55 hpb75 (full p57)
                have hpc72 := step59 tc57 hpc51 (full pc7) hp575
                have hp574 := step41 tc57 hpc51 hpc72 hp575
                have hp673 := step8 t567 (full p56) hp574 (full p67)
                have hpb71 := step60 tb57 spb55 hpb75 hp574
                exact step91 tb67 hpb65 hpb71 hp673
            · have hpc41 := step39 tbc4 spbc6 spb46 hpc45
              have hp455 := step14 tb45 spb46 hpb55 (full p45)
              have hp465 := step14 tb46 spb46 hpb65 (full p46)
              have hp475 := step14 tb47 spb46 hpb75 (full p47)
              rcases split5 hpb55 with spb55|spb55
              · have hpc54 := step34 tbc5 spbc6 spb55 hpc55
                have hp356 := step26 tb35 spb36 spb55 (full p35)
                have hp454 := step34 tb45 spb46 spb55 hp455
                have hpb74 := step23 tb57 spb55 hpb75 (full p57)
                have hp673 := step28 tb67 hpb65 hpb74 (full p67)
                have hp575 := step24 tc57 hpc54 (full pc7) (full p57)
                have hpc76 := step90 tc67 hpc65 (full pc7) hp673
                have hp373 := step10 tb37 spb36 hpb74 (full p37)
                have hp471 := step39 tb47 spb46 hpb74 hp475
                exact step58 tb57 spb55 hpb74 hp575
              · have hpc51 := step39 tbc5 spbc6 spb55 hpc55
                have hp353 := step10 tb35 spb36 spb55 (full p35)
                have hp451 := step39 tb45 spb46 spb55 hp455
                have hp575 := step14 tb57 spb55 hpb75 (full p57)
                have hpc72 := step59 tc57 hpc51 (full pc7) hp575
                have hp574 := step41 tc57 hpc51 hpc72 hp575
                have hp673 := step8 t567 (full p56) hp574 (full p67)
                have hpb71 := step60 tb57 spb55 hpb75 hp574
                exact step91 tb67 hpb65 hpb71 hp673
        · have hpc31 := step39 tbc3 spbc6 spb36 hpc35
          have hp355 := step24 tb35 spb36 (full pb5) (full p35)
          have hp365 := step24 tb36 spb36 (full pb6) (full p36)
          have hp375 := step24 tb37 spb36 (full pb7) (full p37)
          have hpc72 := step59 tc37 hpc31 (full pc7) hp375
          have hp374 := step41 tc37 hpc31 hpc72 hp375
          have hp473 := step8 t347 (full p34) hp374 (full p47)
          have hpb73 := step46 tb37 spb36 (full pb7) hp374
          rcases split7 (full pb4) with spb47|spb47
          · have hpc44 := step34 tbc4 spbc6 spb47 hpc45
            have hpb56 := step0 tb45 spb47 (full pb5) (full p45)
            have hpb66 := step0 tb46 spb47 (full pb6) (full p46)
            have hpb72 := step92 tb47 spb47 hpb73 hp473
            have hpb54 := step11 tb57 hpb56 hpb72 (full p57)
            have hpb64 := step11 tb67 hpb66 hpb72 (full p67)
            have hpc51 := step39 tbc5 spbc6 hpb54 hpc55
            have hpc61 := step39 tbc6 spbc6 hpb64 hpc65
            have hp351 := step39 tb35 spb36 hpb54 hp355
            have hp361 := step39 tb36 spb36 hpb64 hp365
            have hp452 := step27 tb45 spb47 hpb54 (full p45)
            have hp462 := step27 tb46 spb47 hpb64 (full p46)
            have hp472 := step93 tb47 spb47 hpb72 hp473
            have hp575 := step36 tb57 hpb54 hpb72 (full p57)
            have hp675 := step36 tb67 hpb64 hpb72 (full p67)
            have hp574 := step41 tc57 hpc51 hpc72 hp575
            have hp674 := step41 tc67 hpc61 hpc72 hp675
            have hp342 := step82 t346 (full p34) hp361 hp462
            exact step94 t567 (full p56) hp574 hp674
          · rcases split6 spb47 with spb46|spb46
            · have hpb55 := step12 tb45 spb46 (full pb5) (full p45)
              have hpb65 := step12 tb46 spb46 (full pb6) (full p46)
              have hpb71 := step95 tb47 spb46 hpb73 hp473
              have hpb54 := step38 tb57 hpb55 hpb71 (full p57)
              have hpb64 := step38 tb67 hpb65 hpb71 (full p67)
              have hpc51 := step39 tbc5 spbc6 hpb54 hpc55
              have hpc61 := step39 tbc6 spbc6 hpb64 hpc65
              have hp351 := step39 tb35 spb36 hpb54 hp355
              have hp361 := step39 tb36 spb36 hpb64 hp365
              have hp453 := step10 tb45 spb46 hpb54 (full p45)
              have hp463 := step10 tb46 spb46 hpb64 (full p46)
              have hp472 := step16 tb47 spb46 hpb71 hp473
              have hp574 := step61 tb57 hpb54 hpb71 (full p57)
              have hp674 := step61 tb67 hpb64 hpb71 (full p67)
              have hp342 := step15 t346 (full p34) hp361 hp463
              exact step94 t567 (full p56) hp574 hp674
            · have hpc41 := step39 tbc4 spbc6 spb46 hpc45
              have hp455 := step24 tb45 spb46 (full pb5) (full p45)
              have hp465 := step24 tb46 spb46 (full pb6) (full p46)
              have hpb72 := step96 tb47 spb46 hpb73 hp473
              have hpb55 := step2 tb57 (full pb5) hpb72 (full p57)
              have hpb65 := step2 tb67 (full pb6) hpb72 (full p67)
              have hp346 := step67 t346 (full p34) hp365 hp465
              have hp471 := step97 tb47 spb46 hpb72 hp473
              rcases split5 hpb55 with spb55|spb55
              · have hpc54 := step34 tbc5 spbc6 spb55 hpc55
                have hp354 := step34 tb35 spb36 spb55 hp355
                have hp454 := step34 tb45 spb46 spb55 hp455
                have hp576 := step98 tb57 spb55 hpb72 (full p57)
                have hp574 := step99 tc57 hpc54 hpc72 hp576
                have hp673 := step8 t567 (full p56) hp574 (full p67)
                rcases split5 hpb65 with spb65|spb65
                · have hpc64 := step34 tbc6 spbc6 spb65 hpc65
                  have hp364 := step34 tb36 spb36 spb65 hp365
                  have hp464 := step34 tb46 spb46 spb65 hp465
                  have hp672 := step93 tb67 spb65 hpb72 hp673
                  exact step100 tc67 hpc64 hpc72 hp672
                · have hpc61 := step39 tbc6 spbc6 spb65 hpc65
                  have hp361 := step39 tb36 spb36 spb65 hp365
                  have hp461 := step39 tb46 spb46 spb65 hp465
                  have hp671 := step97 tb67 spb65 hpb72 hp673
                  exact step101 tc67 hpc61 hpc72 hp671
              · have hpc51 := step39 tbc5 spbc6 spb55 hpc55
                have hp351 := step39 tb35 spb36 spb55 hp355
                have hp451 := step39 tb45 spb46 spb55 hp455
                have hp575 := step36 tb57 spb55 hpb72 (full p57)
                have hp574 := step41 tc57 hpc51 hpc72 hp575
                have hp673 := step8 t567 (full p56) hp574 (full p67)
                rcases split5 hpb65 with spb65|spb65
                · have hpc64 := step34 tbc6 spbc6 spb65 hpc65
                  have hp364 := step34 tb36 spb36 spb65 hp365
                  have hp464 := step34 tb46 spb46 spb65 hp465
                  have hp672 := step93 tb67 spb65 hpb72 hp673
                  exact step100 tc67 hpc64 hpc72 hp672
                · have hpc61 := step39 tbc6 spbc6 spb65 hpc65
                  have hp361 := step39 tb36 spb36 spb65 hp365
                  have hp461 := step39 tb46 spb46 spb65 hp465
                  have hp671 := step97 tb67 spb65 hpb72 hp673
                  exact step101 tc67 hpc61 hpc72 hp671
#print axioms local1
theorem step102 {x y z : D} : hit x y z → has 7 x → has 6 y → has 4 z → has 5 x := by cases x <;> cases y <;> cases z <;> decide
theorem local2 (pBc pB3 pB4 pB5 pB6 pB7 pc3 pc4 pc5 pc6 pc7 p34 p35 p36 p37 p45 p46 p47 p56 p57 p67 : D)
    (tBc3 : hit pBc pB3 pc3)
    (tBc4 : hit pBc pB4 pc4)
    (tBc5 : hit pBc pB5 pc5)
    (tBc6 : hit pBc pB6 pc6)
    (tB35 : hit pB3 pB5 p35)
    (tB36 : hit pB3 pB6 p36)
    (tB37 : hit pB3 pB7 p37)
    (tB45 : hit pB4 pB5 p45)
    (tB46 : hit pB4 pB6 p46)
    (tB47 : hit pB4 pB7 p47)
    (tB57 : hit pB5 pB7 p57)
    (tB67 : hit pB6 pB7 p67)
    (tc37 : hit pc3 pc7 p37)
    (tc57 : hit pc5 pc7 p57)
    (tc67 : hit pc6 pc7 p67)
    (t345 : hit p34 p35 p45)
    (t347 : hit p34 p37 p47)
    (t567 : hit p56 p57 p67)
    : False := by
  rcases split7 (full pBc) with spBc7|spBc7
  · have hpB36 := step0 tBc3 spBc7 (full pB3) (full pc3)
    have hpB46 := step0 tBc4 spBc7 (full pB4) (full pc4)
    have hpB56 := step0 tBc5 spBc7 (full pB5) (full pc5)
    have hpB66 := step0 tBc6 spBc7 (full pB6) (full pc6)
    have hpc36 := step1 tBc3 spBc7 hpB36 (full pc3)
    have hpc46 := step1 tBc4 spBc7 hpB46 (full pc4)
    have hpc56 := step1 tBc5 spBc7 hpB56 (full pc5)
    have hpc66 := step1 tBc6 spBc7 hpB66 (full pc6)
    rcases split6 hpB36 with spB36|spB36
    · have hpB54 := step3 tB35 spB36 hpB56 (full p35)
      have hpB64 := step3 tB36 spB36 hpB66 (full p36)
      have hpB75 := step12 tB37 spB36 (full pB7) (full p37)
      have hp453 := step19 tB45 hpB46 hpB54 (full p45)
      have hp463 := step19 tB46 hpB46 hpB64 (full p46)
      have hp575 := step14 tB57 hpB54 hpB75 (full p57)
      have hp675 := step14 tB67 hpB64 hpB75 (full p67)
      have hp566 := step67 t567 (full p56) hp575 hp675
      have hpc52 := step9 tBc5 spBc7 hpB54 hpc56
      have hpc62 := step9 tBc6 spBc7 hpB64 hpc66
      have hp353 := step10 tB35 spB36 hpB54 (full p35)
      have hp363 := step10 tB36 spB36 hpB64 (full p36)
      have hpc75 := step33 tc57 hpc52 (full pc7) hp575
      rcases split6 hpB46 with spB46|spB46
      · rcases split5 hpB75 with spB75|spB75
        · have hp376 := step26 tB37 spB36 spB75 (full p37)
          have hp476 := step26 tB47 spB46 spB75 (full p47)
          have hp574 := step34 tB57 hpB54 spB75 hp575
          have hp674 := step34 tB67 hpB64 spB75 hp675
          have hpc71 := step20 tc57 hpc52 hpc75 hp574
          exact step68 t567 hp566 hp574 hp674
        · have hp373 := step10 tB37 spB36 spB75 (full p37)
          have hp473 := step10 tB47 spB46 spB75 (full p47)
          have hp571 := step39 tB57 hpB54 spB75 hp575
          have hp671 := step39 tB67 hpB64 spB75 hp675
          have hpc74 := step13 tc57 hpc52 hpc75 hp571
          exact step69 t567 hp566 hp571 hp671
      · have hpc42 := step9 tBc4 spBc7 spB46 hpc46
        have hp451 := step70 tB45 spB46 hpB54 hp453
        have hp461 := step70 tB46 spB46 hpB64 hp463
        have hp475 := step14 tB47 spB46 hpB75 (full p47)
        have hp344 := step71 t345 (full p34) hp353 hp451
        have hp352 := step72 t345 hp344 hp353 hp451
        rcases split5 hpB75 with spB75|spB75
        · have hp376 := step26 tB37 spB36 spB75 (full p37)
          have hp474 := step34 tB47 spB46 spB75 hp475
          have hp574 := step34 tB57 hpB54 spB75 hp575
          have hp674 := step34 tB67 hpB64 spB75 hp675
          have hpc71 := step20 tc57 hpc52 hpc75 hp574
          have hp372 := step73 t347 hp344 hp376 hp474
          exact step68 t567 hp566 hp574 hp674
        · have hp373 := step10 tB37 spB36 spB75 (full p37)
          have hp471 := step39 tB47 spB46 spB75 hp475
          have hp571 := step39 tB57 hpB54 spB75 hp575
          have hp671 := step39 tB67 hpB64 spB75 hp675
          have hpc74 := step13 tc57 hpc52 hpc75 hp571
          have hp372 := step72 t347 hp344 hp373 hp471
          exact step69 t567 hp566 hp571 hp671
    · have hpc32 := step9 tBc3 spBc7 spB36 hpc36
      have hp355 := step5 tB35 spB36 hpB56 (full p35)
      have hp365 := step5 tB36 spB36 hpB66 (full p36)
      have hp375 := step24 tB37 spB36 (full pB7) (full p37)
      have hpc75 := step33 tc37 hpc32 (full pc7) hp375
      rcases split6 hpB46 with spB46|spB46
      · have hpB54 := step3 tB45 spB46 hpB56 (full p45)
        have hpB64 := step3 tB46 spB46 hpB66 (full p46)
        have hpB75 := step12 tB47 spB46 (full pB7) (full p47)
        have hp575 := step14 tB57 hpB54 hpB75 (full p57)
        have hp675 := step14 tB67 hpB64 hpB75 (full p67)
        have hp566 := step67 t567 (full p56) hp575 hp675
        have hpc52 := step9 tBc5 spBc7 hpB54 hpc56
        have hpc62 := step9 tBc6 spBc7 hpB64 hpc66
        have hp351 := step39 tB35 spB36 hpB54 hp355
        have hp361 := step39 tB36 spB36 hpB64 hp365
        have hp453 := step10 tB45 spB46 hpB54 (full p45)
        have hp463 := step10 tB46 spB46 hpB64 (full p46)
        have hp342 := step15 t345 (full p34) hp351 hp453
        have hp452 := step16 t345 hp342 hp351 hp453
        rcases split5 hpB75 with spB75|spB75
        · have hp374 := step34 tB37 spB36 spB75 hp375
          have hp476 := step26 tB47 spB46 spB75 (full p47)
          have hp574 := step34 tB57 hpB54 spB75 hp575
          have hp674 := step34 tB67 hpB64 spB75 hp675
          have hpc71 := step20 tc37 hpc32 hpc75 hp374
          have hp472 := step25 t347 hp342 hp374 hp476
          exact step68 t567 hp566 hp574 hp674
        · have hp371 := step39 tB37 spB36 spB75 hp375
          have hp473 := step10 tB47 spB46 spB75 (full p47)
          have hp571 := step39 tB57 hpB54 spB75 hp575
          have hp671 := step39 tB67 hpB64 spB75 hp675
          have hpc74 := step13 tc37 hpc32 hpc75 hp371
          have hp472 := step16 t347 hp342 hp371 hp473
          exact step69 t567 hp566 hp571 hp671
      · have hpc42 := step9 tBc4 spBc7 spB46 hpc46
        have hp455 := step5 tB45 spB46 hpB56 (full p45)
        have hp465 := step5 tB46 spB46 hpB66 (full p46)
        have hp475 := step24 tB47 spB46 (full pB7) (full p47)
        have hp346 := step67 t345 (full p34) hp355 hp455
        rcases split6 hpB56 with spB56|spB56
        · have hpB75 := step12 tB57 spB56 (full pB7) (full p57)
          rcases split6 hpB66 with spB66|spB66
          · rcases split5 hpB75 with spB75|spB75
            · have hp374 := step34 tB37 spB36 spB75 hp375
              have hp474 := step34 tB47 spB46 spB75 hp475
              have hp576 := step26 tB57 spB56 spB75 (full p57)
              have hp676 := step26 tB67 spB66 spB75 (full p67)
              have hpc71 := step20 tc37 hpc32 hpc75 hp374
              exact step68 t347 hp346 hp374 hp474
            · have hp371 := step39 tB37 spB36 spB75 hp375
              have hp471 := step39 tB47 spB46 spB75 hp475
              have hp573 := step10 tB57 spB56 spB75 (full p57)
              have hp673 := step10 tB67 spB66 spB75 (full p67)
              have hpc74 := step13 tc37 hpc32 hpc75 hp371
              exact step69 t347 hp346 hp371 hp471
          · have hpc62 := step9 tBc6 spBc7 spB66 hpc66
            have hp361 := step39 tB36 spB36 spB66 hp365
            have hp461 := step39 tB46 spB46 spB66 hp465
            have hp675 := step14 tB67 spB66 hpB75 (full p67)
            rcases split5 hpB75 with spB75|spB75
            · have hp374 := step34 tB37 spB36 spB75 hp375
              have hp474 := step34 tB47 spB46 spB75 hp475
              have hp576 := step26 tB57 spB56 spB75 (full p57)
              have hp674 := step34 tB67 spB66 spB75 hp675
              have hpc71 := step20 tc37 hpc32 hpc75 hp374
              exact step68 t347 hp346 hp374 hp474
            · have hp371 := step39 tB37 spB36 spB75 hp375
              have hp471 := step39 tB47 spB46 spB75 hp475
              have hp573 := step10 tB57 spB56 spB75 (full p57)
              have hp671 := step39 tB67 spB66 spB75 hp675
              have hpc74 := step13 tc37 hpc32 hpc75 hp371
              exact step69 t347 hp346 hp371 hp471
        · have hpc52 := step9 tBc5 spBc7 spB56 hpc56
          have hp351 := step39 tB35 spB36 spB56 hp355
          have hp451 := step39 tB45 spB46 spB56 hp455
          have hp575 := step24 tB57 spB56 (full pB7) (full p57)
          exact step69 t345 hp346 hp351 hp451
  · rcases split6 spBc7 with spBc6|spBc6
    · have hpB35 := step12 tBc3 spBc6 (full pB3) (full pc3)
      have hpB45 := step12 tBc4 spBc6 (full pB4) (full pc4)
      have hpB55 := step12 tBc5 spBc6 (full pB5) (full pc5)
      have hpB65 := step12 tBc6 spBc6 (full pB6) (full pc6)
      rcases split5 hpB35 with spB35|spB35
      · have hpc36 := step26 tBc3 spBc6 spB35 (full pc3)
        have hpB54 := step23 tB35 spB35 hpB55 (full p35)
        have hpB64 := step23 tB36 spB35 hpB65 (full p36)
        have hpB76 := step0 tB37 spB35 (full pB7) (full p37)
        have hp453 := step28 tB45 hpB45 hpB54 (full p45)
        have hp463 := step28 tB46 hpB45 hpB64 (full p46)
        have hp575 := step5 tB57 hpB54 hpB76 (full p57)
        have hp675 := step5 tB67 hpB64 hpB76 (full p67)
        have hp566 := step67 t567 (full p56) hp575 hp675
        have hpc53 := step10 tBc5 spBc6 hpB54 (full pc5)
        have hpc63 := step10 tBc6 spBc6 hpB64 (full pc6)
        have hp352 := step27 tB35 spB35 hpB54 (full p35)
        have hp362 := step27 tB36 spB35 hpB64 (full p36)
        have hp376 := step1 tB37 spB35 hpB76 (full p37)
        have hp345 := step74 t345 (full p34) hp352 hp453
        rcases split5 hpB45 with spB45|spB45
        · have hpc46 := step26 tBc4 spBc6 spB45 (full pc4)
          have hp452 := step75 tB45 spB45 hpB54 hp453
          have hp462 := step75 tB46 spB45 hpB64 hp463
          have hp476 := step1 tB47 spB45 hpB76 (full p47)
          have hp341 := step76 t345 hp345 hp352 hp452
          rcases split6 hpB76 with spB76|spB76
          · rcases split6 hp376 with sp376|sp376
            · have hpc32 := step47 tc37 hpc36 (full pc7) sp376
              have hpc75 := step50 tc37 hpc32 (full pc7) sp376
              have hpc52 := step77 tc57 hpc53 hpc75 hp575
              have hpc62 := step77 tc67 hpc63 hpc75 hp675
              rcases split5 hp575 with sp575|sp575
              · have hpc74 := step13 tc57 hpc52 hpc75 sp575
                have hp671 := step30 tc67 hpc62 hpc74 hp675
                exact step69 t567 hp566 sp575 hp671
              · have hpc71 := step20 tc57 hpc52 hpc75 sp575
                have hp674 := step78 tc67 hpc62 hpc71 hp675
                exact step68 t567 hp566 sp575 hp674
            · have hpc73 := step79 tc37 hpc36 (full pc7) sp376
              have hp574 := step80 tc57 hpc53 hpc73 hp575
              have hp674 := step80 tc67 hpc63 hpc73 hp675
              have hp472 := step9 t347 hp341 sp376 hp476
              exact step68 t567 hp566 hp574 hp674
          · have hp372 := step9 tB37 spB35 spB76 hp376
            have hp472 := step9 tB47 spB45 spB76 hp476
            have hp571 := step39 tB57 hpB54 spB76 hp575
            have hp671 := step39 tB67 hpB64 spB76 hp675
            have hpc32 := step47 tc37 hpc36 (full pc7) hp372
            have hpc52 := step62 tc57 hpc53 (full pc7) hp571
            have hpc62 := step62 tc67 hpc63 (full pc7) hp671
            exact step69 t567 hp566 hp571 hp671
        · have hpc43 := step10 tBc4 spBc6 spB45 (full pc4)
          have hp451 := step70 tB45 spB45 hpB54 hp453
          have hp461 := step70 tB46 spB45 hpB64 hp463
          have hp475 := step5 tB47 spB45 hpB76 (full p47)
          have hp344 := step81 t345 hp345 hp352 hp451
          rcases split6 hpB76 with spB76|spB76
          · rcases split6 hp376 with sp376|sp376
            · have hpc32 := step47 tc37 hpc36 (full pc7) sp376
              have hpc75 := step50 tc37 hpc32 (full pc7) sp376
              have hpc52 := step77 tc57 hpc53 hpc75 hp575
              have hpc62 := step77 tc67 hpc63 hpc75 hp675
              rcases split5 hp575 with sp575|sp575
              · have hpc74 := step13 tc57 hpc52 hpc75 sp575
                have hp671 := step30 tc67 hpc62 hpc74 hp675
                exact step69 t567 hp566 sp575 hp671
              · have hpc71 := step20 tc57 hpc52 hpc75 sp575
                have hp674 := step78 tc67 hpc62 hpc71 hp675
                exact step68 t567 hp566 sp575 hp674
            · have hpc73 := step79 tc37 hpc36 (full pc7) sp376
              have hp574 := step80 tc57 hpc53 hpc73 hp575
              have hp674 := step80 tc67 hpc63 hpc73 hp675
              have hp471 := step39 t347 hp344 sp376 hp475
              exact step68 t567 hp566 hp574 hp674
          · have hp372 := step9 tB37 spB35 spB76 hp376
            have hp471 := step39 tB47 spB45 spB76 hp475
            have hp571 := step39 tB57 hpB54 spB76 hp575
            have hp671 := step39 tB67 hpB64 spB76 hp675
            have hpc32 := step47 tc37 hpc36 (full pc7) hp372
            have hpc52 := step62 tc57 hpc53 (full pc7) hp571
            have hpc62 := step62 tc67 hpc63 (full pc7) hp671
            exact step69 t567 hp566 hp571 hp671
      · have hpc33 := step10 tBc3 spBc6 spB35 (full pc3)
        have hp355 := step14 tB35 spB35 hpB55 (full p35)
        have hp365 := step14 tB36 spB35 hpB65 (full p36)
        have hp375 := step24 tB37 spB35 (full pB7) (full p37)
        rcases split5 hpB45 with spB45|spB45
        · have hpc46 := step26 tBc4 spBc6 spB45 (full pc4)
          have hpB54 := step23 tB45 spB45 hpB55 (full p45)
          have hpB64 := step23 tB46 spB45 hpB65 (full p46)
          have hpB76 := step0 tB47 spB45 (full pB7) (full p47)
          have hp575 := step5 tB57 hpB54 hpB76 (full p57)
          have hp675 := step5 tB67 hpB64 hpB76 (full p67)
          have hp566 := step67 t567 (full p56) hp575 hp675
          have hpc53 := step10 tBc5 spBc6 hpB54 (full pc5)
          have hpc63 := step10 tBc6 spBc6 hpB64 (full pc6)
          have hp351 := step39 tB35 spB35 hpB54 hp355
          have hp361 := step39 tB36 spB35 hpB64 hp365
          have hp452 := step27 tB45 spB45 hpB54 (full p45)
          have hp462 := step27 tB46 spB45 hpB64 (full p46)
          have hp476 := step1 tB47 spB45 hpB76 (full p47)
          have hp342 := step82 t345 (full p34) hp351 hp452
          rcases split6 hpB76 with spB76|spB76
          · rcases split5 hp375 with sp375|sp375
            · have hpc32 := step62 tc37 hpc33 (full pc7) sp375
              have hpc74 := step64 tc37 hpc32 (full pc7) sp375
              have hpc52 := step83 tc57 hpc53 hpc74 hp575
              have hpc62 := step83 tc67 hpc63 hpc74 hp675
              have hp571 := step30 tc57 hpc52 hpc74 hp575
              have hp671 := step30 tc67 hpc62 hpc74 hp675
              exact step69 t567 hp566 hp571 hp671
            · have hpc73 := step84 tc37 hpc33 (full pc7) sp375
              have hp574 := step80 tc57 hpc53 hpc73 hp575
              have hp674 := step80 tc67 hpc63 hpc73 hp675
              have hp472 := step25 t347 hp342 sp375 hp476
              exact step68 t567 hp566 hp574 hp674
          · have hp371 := step39 tB37 spB35 spB76 hp375
            have hp472 := step9 tB47 spB45 spB76 hp476
            have hp571 := step39 tB57 hpB54 spB76 hp575
            have hp671 := step39 tB67 hpB64 spB76 hp675
            have hpc32 := step62 tc37 hpc33 (full pc7) hp371
            have hpc52 := step62 tc57 hpc53 (full pc7) hp571
            have hpc62 := step62 tc67 hpc63 (full pc7) hp671
            exact step69 t567 hp566 hp571 hp671
        · have hpc43 := step10 tBc4 spBc6 spB45 (full pc4)
          have hp455 := step14 tB45 spB45 hpB55 (full p45)
          have hp465 := step14 tB46 spB45 hpB65 (full p46)
          have hp475 := step24 tB47 spB45 (full pB7) (full p47)
          have hp346 := step67 t345 (full p34) hp355 hp455
          rcases split5 hpB55 with spB55|spB55
          · have hpc56 := step26 tBc5 spBc6 spB55 (full pc5)
            have hp354 := step34 tB35 spB35 spB55 hp355
            have hp454 := step34 tB45 spB45 spB55 hp455
            have hpB76 := step0 tB57 spB55 (full pB7) (full p57)
            exact step68 t345 hp346 hp354 hp454
          · have hpc53 := step10 tBc5 spBc6 spB55 (full pc5)
            have hp351 := step39 tB35 spB35 spB55 hp355
            have hp451 := step39 tB45 spB45 spB55 hp455
            have hp575 := step24 tB57 spB55 (full pB7) (full p57)
            exact step69 t345 hp346 hp351 hp451
    · have hpc35 := step24 tBc3 spBc6 (full pB3) (full pc3)
      have hpc45 := step24 tBc4 spBc6 (full pB4) (full pc4)
      have hpc55 := step24 tBc5 spBc6 (full pB5) (full pc5)
      have hpc65 := step24 tBc6 spBc6 (full pB6) (full pc6)
      rcases split7 (full pB3) with spB37|spB37
      · have hpc34 := step34 tBc3 spBc6 spB37 hpc35
        have hpB56 := step0 tB35 spB37 (full pB5) (full p35)
        have hpB66 := step0 tB36 spB37 (full pB6) (full p36)
        have hpB76 := step0 tB37 spB37 (full pB7) (full p37)
        have hp375 := step24 tc37 hpc34 (full pc7) (full p37)
        have hp356 := step1 tB35 spB37 hpB56 (full p35)
        have hp366 := step1 tB36 spB37 hpB66 (full p36)
        have hpB72 := step85 tB37 spB37 hpB76 hp375
        have hpB45 := step2 tB47 (full pB4) hpB72 (full p47)
        have hpB54 := step11 tB57 hpB56 hpB72 (full p57)
        have hpB64 := step11 tB67 hpB66 hpB72 (full p67)
        have hpc51 := step39 tBc5 spBc6 hpB54 hpc55
        have hpc61 := step39 tBc6 spBc6 hpB64 hpc65
        have hp352 := step9 tB35 spB37 hpB54 hp356
        have hp362 := step9 tB36 spB37 hpB64 hp366
        have hp374 := step41 tB37 spB37 hpB72 hp375
        have hp453 := step28 tB45 hpB45 hpB54 (full p45)
        have hp463 := step28 tB46 hpB45 hpB64 (full p46)
        have hp575 := step36 tB57 hpB54 hpB72 (full p57)
        have hp675 := step36 tB67 hpB64 hpB72 (full p67)
        have hpc73 := step46 tc37 hpc34 (full pc7) hp374
        have hpc72 := step86 tc57 hpc51 hpc73 hp575
        have hp674 := step41 tc67 hpc61 hpc72 hp675
        have hp345 := step74 t345 (full p34) hp352 hp453
        have hp473 := step28 t347 hp345 hp374 (full p47)
        have hp566 := step87 t567 (full p56) hp575 hp674
        have hp574 := step41 tc57 hpc51 hpc72 hp575
        exact step68 t567 hp566 hp574 hp674
      · rcases split6 spB37 with spB36|spB36
        · have hpB55 := step12 tB35 spB36 (full pB5) (full p35)
          have hpB65 := step12 tB36 spB36 (full pB6) (full p36)
          have hpB75 := step12 tB37 spB36 (full pB7) (full p37)
          rcases split7 (full pB4) with spB47|spB47
          · have hpc44 := step34 tBc4 spBc6 spB47 hpc45
            have hpB54 := step23 tB45 spB47 hpB55 (full p45)
            have hpB64 := step23 tB46 spB47 hpB65 (full p46)
            have hpB74 := step23 tB47 spB47 hpB75 (full p47)
            have hp571 := step4 tB57 hpB54 hpB74 (full p57)
            have hp671 := step4 tB67 hpB64 hpB74 (full p67)
            have hpc54 := step88 tc57 hpc55 (full pc7) hp571
            have hpc64 := step88 tc67 hpc65 (full pc7) hp671
            exact step89 t567 (full p56) hp571 hp671
          · rcases split6 spB47 with spB46|spB46
            · rcases split5 hpB55 with spB55|spB55
              · have hpc54 := step34 tBc5 spBc6 spB55 hpc55
                have hp356 := step26 tB35 spB36 spB55 (full p35)
                have hp456 := step26 tB45 spB46 spB55 (full p45)
                have hpB74 := step23 tB57 spB55 hpB75 (full p57)
                have hp673 := step28 tB67 hpB65 hpB74 (full p67)
                have hp575 := step24 tc57 hpc54 (full pc7) (full p57)
                have hpc76 := step90 tc67 hpc65 (full pc7) hp673
                have hp373 := step10 tB37 spB36 hpB74 (full p37)
                have hp473 := step10 tB47 spB46 hpB74 (full p47)
                exact step58 tB57 spB55 hpB74 hp575
              · have hpc51 := step39 tBc5 spBc6 spB55 hpc55
                have hp353 := step10 tB35 spB36 spB55 (full p35)
                have hp453 := step10 tB45 spB46 spB55 (full p45)
                have hp575 := step14 tB57 spB55 hpB75 (full p57)
                have hpc72 := step59 tc57 hpc51 (full pc7) hp575
                have hp574 := step41 tc57 hpc51 hpc72 hp575
                have hp673 := step8 t567 (full p56) hp574 (full p67)
                have hpB71 := step60 tB57 spB55 hpB75 hp574
                exact step91 tB67 hpB65 hpB71 hp673
            · have hpc41 := step39 tBc4 spBc6 spB46 hpc45
              have hp455 := step14 tB45 spB46 hpB55 (full p45)
              have hp465 := step14 tB46 spB46 hpB65 (full p46)
              have hp475 := step14 tB47 spB46 hpB75 (full p47)
              rcases split5 hpB55 with spB55|spB55
              · have hpc54 := step34 tBc5 spBc6 spB55 hpc55
                have hp356 := step26 tB35 spB36 spB55 (full p35)
                have hp454 := step34 tB45 spB46 spB55 hp455
                have hpB74 := step23 tB57 spB55 hpB75 (full p57)
                have hp673 := step28 tB67 hpB65 hpB74 (full p67)
                have hp575 := step24 tc57 hpc54 (full pc7) (full p57)
                have hpc76 := step90 tc67 hpc65 (full pc7) hp673
                have hp345 := step102 t345 (full p34) hp356 hp454
                have hp373 := step10 tB37 spB36 hpB74 (full p37)
                have hp471 := step39 tB47 spB46 hpB74 hp475
                exact step58 tB57 spB55 hpB74 hp575
              · have hpc51 := step39 tBc5 spBc6 spB55 hpc55
                have hp353 := step10 tB35 spB36 spB55 (full p35)
                have hp451 := step39 tB45 spB46 spB55 hp455
                have hp575 := step14 tB57 spB55 hpB75 (full p57)
                have hpc72 := step59 tc57 hpc51 (full pc7) hp575
                have hp344 := step71 t345 (full p34) hp353 hp451
                have hp574 := step41 tc57 hpc51 hpc72 hp575
                have hp352 := step72 t345 hp344 hp353 hp451
                have hp673 := step8 t567 (full p56) hp574 (full p67)
                have hpB71 := step60 tB57 spB55 hpB75 hp574
                exact step91 tB67 hpB65 hpB71 hp673
        · have hpc31 := step39 tBc3 spBc6 spB36 hpc35
          have hp355 := step24 tB35 spB36 (full pB5) (full p35)
          have hp365 := step24 tB36 spB36 (full pB6) (full p36)
          have hp375 := step24 tB37 spB36 (full pB7) (full p37)
          have hpc72 := step59 tc37 hpc31 (full pc7) hp375
          have hp374 := step41 tc37 hpc31 hpc72 hp375
          have hp473 := step8 t347 (full p34) hp374 (full p47)
          have hpB73 := step46 tB37 spB36 (full pB7) hp374
          rcases split7 (full pB4) with spB47|spB47
          · have hpc44 := step34 tBc4 spBc6 spB47 hpc45
            have hpB56 := step0 tB45 spB47 (full pB5) (full p45)
            have hpB66 := step0 tB46 spB47 (full pB6) (full p46)
            have hpB72 := step92 tB47 spB47 hpB73 hp473
            have hpB54 := step11 tB57 hpB56 hpB72 (full p57)
            have hpB64 := step11 tB67 hpB66 hpB72 (full p67)
            have hpc51 := step39 tBc5 spBc6 hpB54 hpc55
            have hpc61 := step39 tBc6 spBc6 hpB64 hpc65
            have hp351 := step39 tB35 spB36 hpB54 hp355
            have hp361 := step39 tB36 spB36 hpB64 hp365
            have hp452 := step27 tB45 spB47 hpB54 (full p45)
            have hp462 := step27 tB46 spB47 hpB64 (full p46)
            have hp472 := step93 tB47 spB47 hpB72 hp473
            have hp575 := step36 tB57 hpB54 hpB72 (full p57)
            have hp675 := step36 tB67 hpB64 hpB72 (full p67)
            have hp574 := step41 tc57 hpc51 hpc72 hp575
            have hp674 := step41 tc67 hpc61 hpc72 hp675
            have hp342 := step82 t345 (full p34) hp351 hp452
            exact step94 t567 (full p56) hp574 hp674
          · rcases split6 spB47 with spB46|spB46
            · have hpB55 := step12 tB45 spB46 (full pB5) (full p45)
              have hpB65 := step12 tB46 spB46 (full pB6) (full p46)
              have hpB71 := step95 tB47 spB46 hpB73 hp473
              have hpB54 := step38 tB57 hpB55 hpB71 (full p57)
              have hpB64 := step38 tB67 hpB65 hpB71 (full p67)
              have hpc51 := step39 tBc5 spBc6 hpB54 hpc55
              have hpc61 := step39 tBc6 spBc6 hpB64 hpc65
              have hp351 := step39 tB35 spB36 hpB54 hp355
              have hp361 := step39 tB36 spB36 hpB64 hp365
              have hp453 := step10 tB45 spB46 hpB54 (full p45)
              have hp463 := step10 tB46 spB46 hpB64 (full p46)
              have hp472 := step16 tB47 spB46 hpB71 hp473
              have hp574 := step61 tB57 hpB54 hpB71 (full p57)
              have hp674 := step61 tB67 hpB64 hpB71 (full p67)
              have hp342 := step15 t345 (full p34) hp351 hp453
              exact step94 t567 (full p56) hp574 hp674
            · have hpc41 := step39 tBc4 spBc6 spB46 hpc45
              have hp455 := step24 tB45 spB46 (full pB5) (full p45)
              have hp465 := step24 tB46 spB46 (full pB6) (full p46)
              have hpB72 := step96 tB47 spB46 hpB73 hp473
              have hpB55 := step2 tB57 (full pB5) hpB72 (full p57)
              have hpB65 := step2 tB67 (full pB6) hpB72 (full p67)
              have hp346 := step67 t345 (full p34) hp355 hp455
              have hp471 := step97 tB47 spB46 hpB72 hp473
              rcases split5 hpB55 with spB55|spB55
              · have hpc54 := step34 tBc5 spBc6 spB55 hpc55
                have hp354 := step34 tB35 spB36 spB55 hp355
                have hp454 := step34 tB45 spB46 spB55 hp455
                have hp576 := step98 tB57 spB55 hpB72 (full p57)
                have hp574 := step99 tc57 hpc54 hpc72 hp576
                exact step68 t345 hp346 hp354 hp454
              · have hpc51 := step39 tBc5 spBc6 spB55 hpc55
                have hp351 := step39 tB35 spB36 spB55 hp355
                have hp451 := step39 tB45 spB46 spB55 hp455
                have hp575 := step36 tB57 spB55 hpB72 (full p57)
                have hp574 := step41 tc57 hpc51 hpc72 hp575
                exact step69 t345 hp346 hp351 hp451
#print axioms local2
theorem step103 {x y z : D} : hit x y z → has 7 x → has 7 y → has 1 z → has 6 x := by cases x <;> cases y <;> cases z <;> decide
theorem step104 {x y z : D} : hit x y z → has 6 x → has 7 y → has 1 z → has 6 y := by cases x <;> cases y <;> cases z <;> decide
theorem step105 {x y z : D} : hit x y z → has 6 x → has 2 y → has 1 z → has 4 x := by cases x <;> cases y <;> cases z <;> decide
theorem step106 {x y z : D} : hit x y z → has 7 x → has 2 y → has 6 z → has 5 x := by cases x <;> cases y <;> cases z <;> decide
theorem step107 {x y z : D} : hit x y z → has 4 x → has 5 y → has 1 z → has 4 y := by cases x <;> cases y <;> cases z <;> decide
theorem step108 {x y z : D} : hit x y z → has 7 x → has 4 y → has 6 z → has 3 x := by cases x <;> cases y <;> cases z <;> decide
theorem step109 {x y z : D} : hit x y z → has 3 x → has 4 y → has 6 z → has 2 z := by cases x <;> cases y <;> cases z <;> decide
theorem step110 {x y z : D} : hit x y z → has 4 x → has 1 y → has 6 z → has 4 z := by cases x <;> cases y <;> cases z <;> decide
theorem step111 {x y z : D} : hit x y z → has 6 x → has 2 y → has 4 z → has 4 x := by cases x <;> cases y <;> cases z <;> decide
theorem step112 {x y z : D} : hit x y z → has 4 x → has 6 y → has 6 z → has 2 y := by cases x <;> cases y <;> cases z <;> decide
theorem step113 {x y z : D} : hit x y z → has 6 x → has 6 y → has 4 z → has 4 x := by cases x <;> cases y <;> cases z <;> decide
theorem step114 {x y z : D} : hit x y z → has 7 x → has 7 y → has 4 z → has 3 y := by cases x <;> cases y <;> cases z <;> decide
theorem step115 {x y z : D} : hit x y z → has 6 x → has 2 y → has 3 z → has 4 x := by cases x <;> cases y <;> cases z <;> decide
theorem step116 {x y z : D} : hit x y z → has 6 x → has 4 y → has 5 z → has 1 z := by cases x <;> cases y <;> cases z <;> decide
theorem step117 {x y z : D} : hit x y z → has 2 x → has 6 y → has 6 z → has 4 y := by cases x <;> cases y <;> cases z <;> decide
theorem step118 {x y z : D} : hit x y z → has 2 x → has 4 y → has 4 z → False := by cases x <;> cases y <;> cases z <;> decide
theorem step119 {x y z : D} : hit x y z → has 7 x → has 2 y → has 2 z → has 1 x := by cases x <;> cases y <;> cases z <;> decide
theorem step120 {x y z : D} : hit x y z → has 7 x → has 7 y → has 2 z → has 3 x := by cases x <;> cases y <;> cases z <;> decide
theorem step121 {x y z : D} : hit x y z → has 5 x → has 5 y → has 5 z → has 4 x := by cases x <;> cases y <;> cases z <;> decide
theorem step122 {x y z : D} : hit x y z → has 6 x → has 3 y → has 1 z → has 4 x := by cases x <;> cases y <;> cases z <;> decide
theorem step123 {x y z : D} : hit x y z → has 2 x → has 7 y → has 3 z → has 5 y := by cases x <;> cases y <;> cases z <;> decide
theorem step124 {x y z : D} : hit x y z → has 5 x → has 4 y → has 2 z → has 1 x := by cases x <;> cases y <;> cases z <;> decide
theorem step125 {x y z : D} : hit x y z → has 1 x → has 1 y → has 5 z → False := by cases x <;> cases y <;> cases z <;> decide
theorem step126 {x y z : D} : hit x y z → has 5 x → has 5 y → has 2 z → has 1 x := by cases x <;> cases y <;> cases z <;> decide
theorem step127 {x y z : D} : hit x y z → has 1 x → has 5 y → has 2 z → has 4 y := by cases x <;> cases y <;> cases z <;> decide
theorem step128 {x y z : D} : hit x y z → has 6 x → has 1 y → has 5 z → has 4 z := by cases x <;> cases y <;> cases z <;> decide
theorem step129 {x y z : D} : hit x y z → has 1 x → has 5 y → has 5 z → False := by cases x <;> cases y <;> cases z <;> decide
theorem step130 {x y z : D} : hit x y z → has 1 x → has 5 y → has 6 z → has 4 y := by cases x <;> cases y <;> cases z <;> decide
theorem step131 {x y z : D} : hit x y z → has 5 x → has 5 y → has 1 z → has 4 x := by cases x <;> cases y <;> cases z <;> decide
theorem step132 {x y z : D} : hit x y z → has 5 x → has 4 y → has 1 z → has 4 x := by cases x <;> cases y <;> cases z <;> decide
theorem step133 {x y z : D} : hit x y z → has 4 x → has 1 y → has 1 z → False := by cases x <;> cases y <;> cases z <;> decide
theorem step134 {x y z : D} : hit x y z → has 5 x → has 5 y → has 4 z → has 4 x := by cases x <;> cases y <;> cases z <;> decide
theorem step135 {x y z : D} : hit x y z → has 7 x → has 1 y → has 4 z → has 6 x := by cases x <;> cases y <;> cases z <;> decide
theorem step136 {x y z : D} : hit x y z → has 7 x → has 2 y → has 4 z → has 5 x := by cases x <;> cases y <;> cases z <;> decide
theorem step137 {x y z : D} : hit x y z → has 7 x → has 4 y → has 1 z → has 6 x := by cases x <;> cases y <;> cases z <;> decide
theorem step138 {x y z : D} : hit x y z → has 4 x → has 4 y → has 4 z → False := by cases x <;> cases y <;> cases z <;> decide
theorem step139 {x y z : D} : hit x y z → has 3 x → has 6 y → has 4 z → has 1 x := by cases x <;> cases y <;> cases z <;> decide
theorem local3 (pbB pb4 pb5 pb6 pb7 pB3 pB4 pB5 pB6 pB7 p34 p35 p36 p37 p45 p46 p47 p56 p57 p67 : D)
    (tbB7 : hit pbB pb7 pB7)
    (tb45 : hit pb4 pb5 p45)
    (tb46 : hit pb4 pb6 p46)
    (tb47 : hit pb4 pb7 p47)
    (tb57 : hit pb5 pb7 p57)
    (tb67 : hit pb6 pb7 p67)
    (tB35 : hit pB3 pB5 p35)
    (tB36 : hit pB3 pB6 p36)
    (tB37 : hit pB3 pB7 p37)
    (tB45 : hit pB4 pB5 p45)
    (tB46 : hit pB4 pB6 p46)
    (tB47 : hit pB4 pB7 p47)
    (tB57 : hit pB5 pB7 p57)
    (tB67 : hit pB6 pB7 p67)
    (t345 : hit p34 p35 p45)
    (t346 : hit p34 p36 p46)
    (t356 : hit p35 p36 p56)
    (t567 : hit p56 p57 p67)
    : False := by
  rcases split7 (full pB7) with spB77|spB77
  · have hpbB6 := step103 tbB7 (full pbB) (full pb7) spB77
    have hpB36 := step29 tB37 (full pB3) spB77 (full p37)
    have hpB46 := step29 tB47 (full pB4) spB77 (full p47)
    have hpB56 := step29 tB57 (full pB5) spB77 (full p57)
    have hpB66 := step29 tB67 (full pB6) spB77 (full p67)
    have hpb76 := step104 tbB7 hpbB6 (full pb7) spB77
    have hp376 := step31 tB37 hpB36 spB77 (full p37)
    have hp476 := step31 tB47 hpB46 spB77 (full p47)
    have hp576 := step31 tB57 hpB56 spB77 (full p57)
    have hp676 := step31 tB67 hpB66 spB77 (full p67)
    rcases split6 hpb76 with spb76|spb76
    · have hpbB4 := step105 tbB7 hpbB6 spb76 spB77
      have hpb45 := step106 tb47 (full pb4) spb76 hp476
      have hpb55 := step106 tb57 (full pb5) spb76 hp576
      have hpb65 := step106 tb67 (full pb6) spb76 hp676
      rcases split5 hpb45 with spb45|spb45
      · have hpb54 := step23 tb45 spb45 hpb55 (full p45)
        have hpb64 := step23 tb46 spb45 hpb65 (full p46)
        have hp574 := step99 tb57 hpb54 spb76 hp576
        have hp674 := step99 tb67 hpb64 spb76 hp676
        exact step94 t567 (full p56) hp574 hp674
      · have hp455 := step14 tb45 spb45 hpb55 (full p45)
        have hp465 := step14 tb46 spb45 hpb65 (full p46)
        have hp474 := step99 tb47 spb45 spb76 hp476
        rcases split5 hp455 with sp455|sp455
        · have hpb54 := step107 tb45 spb45 hpb55 sp455
          have hp574 := step99 tb57 hpb54 spb76 hp576
          have hp346 := step103 t345 (full p34) (full p35) sp455
          have hp563 := step108 t567 (full p56) hp574 hp676
          have hp356 := step104 t345 hp346 (full p35) sp455
          have hp672 := step109 t567 hp563 hp574 hp676
          have hpb61 := step76 tb67 hpb65 spb76 hp672
          have hpB62 := step49 tB67 hpB66 spB77 hp672
          have hp464 := step34 tb46 spb45 hpb61 hp465
          have hpB34 := step11 tB36 hpB36 hpB62 (full p36)
          have hp374 := step110 tB37 hpB34 spB77 hp376
          have hpB44 := step111 tB46 hpB46 hpB62 hp464
          have hp363 := step79 t346 hp346 (full p36) hp464
          have hpB52 := step112 tB35 hpB34 hpB56 hp356
          have hp361 := step97 tB36 hpB34 hpB62 hp363
          have hp352 := step32 t356 hp356 hp361 hp563
          exact step100 tB35 hpB34 hpB52 hp352
        · have hpb51 := step60 tb45 spb45 hpb55 sp455
          have hpB44 := step113 tB45 hpB46 hpB56 sp455
          have hp353 := step114 t345 (full p34) (full p35) sp455
          have hpB52 := step73 tB45 hpB44 hpB56 sp455
          have hpB34 := step115 tB35 hpB36 hpB52 hp353
          have hp365 := step5 tB36 hpB34 hpB66 (full p36)
          have hp374 := step110 tB37 hpB34 spB77 hp376
          have hp346 := step67 t346 (full p34) hp365 hp465
          have hp351 := step97 tB35 hpB34 hpB52 hp353
          have hp364 := step23 t356 hp351 hp365 (full p56)
          have hpB62 := step73 tB36 hpB34 hpB66 hp364
          have hp461 := step116 t346 hp346 hp364 hp465
          have hp562 := step27 t356 hp351 hp364 (full p56)
          have hp574 := step117 t567 hp562 hp576 hp676
          have hpb64 := step107 tb46 spb45 hpb65 hp461
          have hp674 := step99 tb67 hpb64 spb76 hp676
          exact step118 t567 hp562 hp574 hp674
    · have hpb43 := step108 tb47 (full pb4) spb76 hp476
      have hpb53 := step108 tb57 (full pb5) spb76 hp576
      have hpb63 := step108 tb67 (full pb6) spb76 hp676
      have hp456 := step42 tb45 hpb43 hpb53 (full p45)
      have hp466 := step42 tb46 hpb43 hpb63 (full p46)
      have hp472 := step109 tb47 hpb43 spb76 hp476
      have hp572 := step109 tb57 hpb53 spb76 hp576
      have hp672 := step109 tb67 hpb63 spb76 hp676
      have hpB42 := step49 tB47 hpB46 spB77 hp472
      have hpB52 := step49 tB57 hpB56 spB77 hp572
      have hpB62 := step49 tB67 hpB66 spB77 hp672
      have hp561 := step119 t567 (full p56) hp572 hp672
      have hpB34 := step11 tB35 hpB36 hpB52 (full p35)
      have hp365 := step36 tB36 hpB34 hpB62 (full p36)
      have hp374 := step110 tB37 hpB34 spB77 hp376
      exact step53 tB45 hpB42 hpB52 hp456
  · rcases split6 spB77 with spB76|spB76
    · have hpbB3 := step120 tbB7 (full pbB) (full pb7) spB76
      have hpB35 := step2 tB37 (full pB3) spB76 (full p37)
      have hpB45 := step2 tB47 (full pB4) spB76 (full p47)
      have hpB55 := step2 tB57 (full pB5) spB76 (full p57)
      have hpB65 := step2 tB67 (full pB6) spB76 (full p67)
      rcases split7 (full pb7) with spb77|spb77
      · have hpbB2 := step65 tbB7 hpbB3 spb77 spB76
        have hpb46 := step29 tb47 (full pb4) spb77 (full p47)
        have hpb56 := step29 tb57 (full pb5) spb77 (full p57)
        have hpb66 := step29 tb67 (full pb6) spb77 (full p67)
        have hp476 := step31 tb47 hpb46 spb77 (full p47)
        have hp576 := step31 tb57 hpb56 spb77 (full p57)
        have hp676 := step31 tb67 hpb66 spb77 (full p67)
        rcases split6 hpb46 with spb46|spb46
        · have hpb54 := step3 tb45 spb46 hpb56 (full p45)
          have hpb64 := step3 tb46 spb46 hpb66 (full p46)
          have hp574 := step110 tb57 hpb54 spb77 hp576
          have hp674 := step110 tb67 hpb64 spb77 hp676
          exact step94 t567 (full p56) hp574 hp674
        · have hp455 := step5 tb45 spb46 hpb56 (full p45)
          have hp465 := step5 tb46 spb46 hpb66 (full p46)
          have hp474 := step110 tb47 spb46 spb77 hp476
          have hpB44 := step121 tB45 hpB45 hpB55 hp455
          rcases split5 hp455 with sp455|sp455
          · have hpB54 := step107 tB45 hpB44 hpB55 sp455
            have hp574 := step99 tB57 hpB54 spB76 hp576
            have hp346 := step103 t345 (full p34) (full p35) sp455
            have hp563 := step108 t567 (full p56) hp574 hp676
            have hp353 := step28 tB35 hpB35 hpB54 (full p35)
            have hp344 := step122 t345 hp346 hp353 sp455
            have hp672 := step109 t567 hp563 hp574 hp676
            have hpb62 := step49 tb67 hpb66 spb77 hp672
            have hpB61 := step76 tB67 hpB65 spB76 hp672
            have hp352 := step72 t345 hp344 hp353 sp455
            have hp365 := step123 t356 hp352 (full p36) hp563
            have hpB31 := step124 tB35 hpB35 hpB54 hp352
            exact step125 tB36 hpB31 hpB61 hp365
          · have hpb52 := step73 tb45 spb46 hpb56 sp455
            have hpB51 := step60 tB45 hpB44 hpB55 sp455
            have hp353 := step114 t345 (full p34) (full p35) sp455
            exact step91 tB35 hpB35 hpB51 hp353
      · rcases split6 spb77 with spb76|spb76
        · have hpbB1 := step51 tbB7 hpbB3 spb76 spB76
          have hpb45 := step2 tb47 (full pb4) spb76 (full p47)
          have hpb55 := step2 tb57 (full pb5) spb76 (full p57)
          have hpb65 := step2 tb67 (full pb6) spb76 (full p67)
          rcases split5 hpb45 with spb45|spb45
          · have hpb54 := step23 tb45 spb45 hpb55 (full p45)
            have hpb64 := step23 tb46 spb45 hpb65 (full p46)
            have hp476 := step98 tb47 spb45 spb76 (full p47)
            have hp575 := step36 tb57 hpb54 spb76 (full p57)
            have hp675 := step36 tb67 hpb64 spb76 (full p67)
            have hp566 := step67 t567 (full p56) hp575 hp675
            have hp452 := step27 tb45 spb45 hpb54 (full p45)
            have hp462 := step27 tb46 spb45 hpb64 (full p46)
            have hpB41 := step126 tB45 hpB45 hpB55 hp452
            have hpB64 := step127 tB46 hpB41 hpB65 hp462
            have hp343 := step120 t345 (full p34) (full p35) hp452
            have hp363 := step28 tB36 hpB35 hpB64 (full p36)
            have hpB54 := step127 tB45 hpB41 hpB55 hp452
            have hp353 := step28 tB35 hpB35 hpB54 (full p35)
            rcases split5 hp575 with sp575|sp575
            · have hp674 := step128 t567 hp566 sp575 hp675
              rcases split5 hpB35 with spB35|spB35
              · have hp352 := step75 tB35 spB35 hpB54 hp353
                have hp362 := step75 tB36 spB35 hpB64 hp363
                have hp376 := step98 tB37 spB35 spB76 (full p37)
                have hp341 := step51 t345 hp343 hp352 hp452
                exact step53 t356 hp352 hp362 hp566
              · have hp351 := step70 tB35 spB35 hpB54 hp353
                have hp361 := step70 tB36 spB35 hpB64 hp363
                have hp375 := step36 tB37 spB35 spB76 (full p37)
                have hp342 := step65 t345 hp343 hp351 hp452
                exact step55 t356 hp351 hp361 hp566
            · have hp671 := step116 t567 hp566 sp575 hp675
              rcases split5 hpB35 with spB35|spB35
              · have hp352 := step75 tB35 spB35 hpB54 hp353
                have hp362 := step75 tB36 spB35 hpB64 hp363
                have hp376 := step98 tB37 spB35 spB76 (full p37)
                have hp341 := step51 t345 hp343 hp352 hp452
                exact step53 t356 hp352 hp362 hp566
              · have hp351 := step70 tB35 spB35 hpB54 hp353
                have hp361 := step70 tB36 spB35 hpB64 hp363
                have hp375 := step36 tB37 spB35 spB76 (full p37)
                have hp342 := step65 t345 hp343 hp351 hp452
                exact step55 t356 hp351 hp361 hp566
          · have hp455 := step14 tb45 spb45 hpb55 (full p45)
            have hp465 := step14 tb46 spb45 hpb65 (full p46)
            have hp475 := step36 tb47 spb45 spb76 (full p47)
            have hpB44 := step121 tB45 hpB45 hpB55 hp455
            rcases split5 hp455 with sp455|sp455
            · have hpb54 := step107 tb45 spb45 hpb55 sp455
              have hp575 := step36 tb57 hpb54 spb76 (full p57)
              have hpB54 := step107 tB45 hpB44 hpB55 sp455
              have hp346 := step103 t345 (full p34) (full p35) sp455
              have hp353 := step28 tB35 hpB35 hpB54 (full p35)
              have hp344 := step122 t345 hp346 hp353 sp455
              have hp352 := step72 t345 hp344 hp353 sp455
              have hp365 := step12 t356 hp352 (full p36) (full p56)
              have hpB31 := step124 tB35 hpB35 hpB54 hp352
              exact step129 tB36 hpB31 hpB65 hp365
            · have hpb51 := step60 tb45 spb45 hpb55 sp455
              have hp576 := step98 tb57 hpb51 spb76 (full p57)
              have hpB51 := step60 tB45 hpB44 hpB55 sp455
              have hp353 := step114 t345 (full p34) (full p35) sp455
              exact step91 tB35 hpB35 hpB51 hp353
        · have hp473 := step8 tb47 (full pb4) spb76 (full p47)
          have hp573 := step8 tb57 (full pb5) spb76 (full p57)
          have hp673 := step8 tb67 (full pb6) spb76 (full p67)
          rcases split7 (full pb4) with spb47|spb47
          · have hpb56 := step0 tb45 spb47 (full pb5) (full p45)
            have hpb66 := step0 tb46 spb47 (full pb6) (full p46)
            have hp472 := step75 tb47 spb47 spb76 hp473
            have hpB41 := step76 tB47 hpB45 spB76 hp472
            have hp456 := step1 tb45 spb47 hpb56 (full p45)
            have hp466 := step1 tb46 spb47 hpb66 (full p46)
            have hpB54 := step130 tB45 hpB41 hpB55 hp456
            have hpB64 := step130 tB46 hpB41 hpB65 hp466
            have hp571 := step97 tB57 hpB54 spB76 hp573
            have hp671 := step97 tB67 hpB64 spB76 hp673
            exact step89 t567 (full p56) hp571 hp671
          · rcases split6 spb47 with spb46|spb46
            · have hpb55 := step12 tb45 spb46 (full pb5) (full p45)
              have hpb65 := step12 tb46 spb46 (full pb6) (full p46)
              rcases split7 (full p45) with sp457|sp457
              · have hpb54 := step13 tb45 spb46 hpb55 sp457
                have hp571 := step70 tb57 hpb54 spb76 hp573
                have hpB44 := step131 tB45 hpB45 hpB55 sp457
                have hp465 := step14 tB46 hpB44 hpB65 (full p46)
                have hp471 := step97 tB47 hpB44 spB76 hp473
                have hpB54 := step81 tB57 hpB55 spB76 hp571
                have hp346 := step103 t345 (full p34) (full p35) sp457
                have hp562 := step15 t567 (full p56) hp571 hp673
                have hp353 := step28 tB35 hpB35 hpB54 (full p35)
                have hp344 := step122 t345 hp346 hp353 sp457
                have hp672 := step16 t567 hp562 hp571 hp673
                have hpb61 := step124 tb67 hpb65 spb76 hp672
                have hpB61 := step76 tB67 hpB65 spB76 hp672
                have hp352 := step72 t345 hp344 hp353 sp457
                have hp365 := step50 t356 hp352 (full p36) hp562
                have hp464 := step78 tb46 spb46 hpb61 hp465
                have hpB31 := step124 tB35 hpB35 hpB54 hp352
                exact step125 tB36 hpB31 hpB61 hp365
              · rcases split6 sp457 with sp456|sp456
                · have hpB41 := step126 tB45 hpB45 hpB55 sp456
                  have hpB64 := step23 tB46 hpB41 hpB65 (full p46)
                  have hp472 := step93 tB47 hpB41 spB76 hp473
                  have hp671 := step97 tB67 hpB64 spB76 hp673
                  have hp343 := step120 t345 (full p34) (full p35) sp456
                  have hp564 := step71 t567 (full p56) hp573 hp671
                  have hpb64 := step132 tb67 hpb65 spb76 hp671
                  have hp363 := step28 tB36 hpB35 hpB64 (full p36)
                  have hpB54 := step127 tB45 hpB41 hpB55 sp456
                  have hp462 := step27 tB46 hpB41 hpB64 (full p46)
                  have hp571 := step97 tB57 hpB54 spB76 hp573
                  exact step133 t567 hp564 hp571 hp671
                · have hpb51 := step20 tb45 spb46 hpb55 sp456
                  have hp572 := step75 tb57 hpb51 spb76 hp573
                  have hpB44 := step134 tB45 hpB45 hpB55 sp456
                  have hp465 := step14 tB46 hpB44 hpB65 (full p46)
                  have hp471 := step97 tB47 hpB44 spB76 hp473
                  have hpB51 := step76 tB57 hpB55 spB76 hp572
                  have hp353 := step114 t345 (full p34) (full p35) sp456
                  have hp565 := step74 t567 (full p56) hp572 hp673
                  exact step91 tB35 hpB35 hpB51 hp353
            · have hp455 := step24 tb45 spb46 (full pb5) (full p45)
              have hp465 := step24 tb46 spb46 (full pb6) (full p46)
              have hp471 := step70 tb47 spb46 spb76 hp473
              have hpB44 := step121 tB45 hpB45 hpB55 hp455
              rcases split5 hp455 with sp455|sp455
              · have hpb56 := step45 tb45 spb46 (full pb5) sp455
                have hpB54 := step107 tB45 hpB44 hpB55 sp455
                have hp571 := step97 tB57 hpB54 spB76 hp573
                have hp346 := step103 t345 (full p34) (full p35) sp455
                have hp562 := step15 t567 (full p56) hp571 hp673
                have hp353 := step28 tB35 hpB35 hpB54 (full p35)
                have hp344 := step122 t345 hp346 hp353 sp455
                have hp672 := step16 t567 hp562 hp571 hp673
                have hpb63 := step18 tb67 (full pb6) spb76 hp672
                have hpB61 := step76 tB67 hpB65 spB76 hp672
                have hp352 := step72 t345 hp344 hp353 sp455
                have hp365 := step50 t356 hp352 (full p36) hp562
                have hpB31 := step124 tB35 hpB35 hpB54 hp352
                exact step125 tB36 hpB31 hpB61 hp365
              · have hpb53 := step46 tb45 spb46 (full pb5) sp455
                have hpB51 := step60 tB45 hpB44 hpB55 sp455
                have hp572 := step93 tB57 hpB51 spB76 hp573
                have hp353 := step114 t345 (full p34) (full p35) sp455
                have hp565 := step74 t567 (full p56) hp572 hp673
                exact step91 tB35 hpB35 hpB51 hp353
    · have hpb73 := step114 tbB7 (full pbB) (full pb7) spB76
      have hp373 := step8 tB37 (full pB3) spB76 (full p37)
      have hp473 := step8 tB47 (full pB4) spB76 (full p47)
      have hp573 := step8 tB57 (full pB5) spB76 (full p57)
      have hp673 := step8 tB67 (full pB6) spB76 (full p67)
      rcases split3 hpb73 with spb73|spb73
      · have hpbB6 := step135 tbB7 (full pbB) spb73 spB76
        have hpb42 := step15 tb47 (full pb4) spb73 hp473
        have hpb52 := step15 tb57 (full pb5) spb73 hp573
        have hpb62 := step15 tb67 (full pb6) spb73 hp673
        exact step7 tb45 hpb42 hpb52 (full p45)
      · have hpbB5 := step136 tbB7 (full pbB) spb73 spB76
        have hpb45 := step74 tb47 (full pb4) spb73 hp473
        have hpb55 := step74 tb57 (full pb5) spb73 hp573
        have hpb65 := step74 tb67 (full pb6) spb73 hp673
        rcases split5 hpb45 with spb45|spb45
        · have hpb54 := step23 tb45 spb45 hpb55 (full p45)
          have hpb64 := step23 tb46 spb45 hpb65 (full p46)
          have hp472 := step93 tb47 spb45 spb73 hp473
          have hp571 := step97 tb57 hpb54 spb73 hp573
          have hp671 := step97 tb67 hpb64 spb73 hp673
          have hpB43 := step18 tB47 (full pB4) spB76 hp472
          have hpB56 := step137 tB57 (full pB5) spB76 hp571
          have hpB66 := step137 tB67 (full pB6) spB76 hp671
          exact step89 t567 (full p56) hp571 hp671
        · have hp455 := step14 tb45 spb45 hpb55 (full p45)
          have hp465 := step14 tb46 spb45 hpb65 (full p46)
          have hp471 := step97 tb47 spb45 spb73 hp473
          have hpB46 := step137 tB47 (full pB4) spB76 hp471
          rcases split5 hp455 with sp455|sp455
          · have hpb54 := step107 tb45 spb45 hpb55 sp455
            have hp571 := step97 tb57 hpb54 spb73 hp573
            have hpB56 := step104 tB45 hpB46 (full pB5) sp455
            have hp346 := step103 t345 (full p34) (full p35) sp455
            have hp562 := step15 t567 (full p56) hp571 hp673
            have hp356 := step104 t345 hp346 (full p35) sp455
            have hp352 := step47 t356 hp356 (full p36) hp562
            have hp672 := step16 t567 hp562 hp571 hp673
            have hpb61 := step76 tb67 hpb65 spb73 hp672
            have hpB33 := step48 tB35 (full pB3) hpB56 hp352
            have hpB63 := step18 tB67 (full pB6) spB76 hp672
            have hp344 := step105 t345 hp346 hp352 sp455
            have hp365 := step50 t356 hp352 (full p36) hp562
            have hp464 := step34 tb46 spb45 hpb61 hp465
            have hp364 := step80 tB36 hpB33 hpB63 hp365
            exact step138 t346 hp344 hp364 hp464
          · have hpb51 := step60 tb45 spb45 hpb55 sp455
            have hp572 := step93 tb57 hpb51 spb73 hp573
            have hpB53 := step79 tB45 hpB46 (full pB5) sp455
            have hp353 := step114 t345 (full p34) (full p35) sp455
            have hp565 := step74 t567 (full p56) hp572 hp673
            rcases split5 hp465 with sp465|sp465
            · have hpb64 := step107 tb46 spb45 hpb65 sp465
              have hp671 := step97 tb67 hpb64 spb73 hp673
              have hpB66 := step104 tB46 hpB46 (full pB6) sp465
              have hp346 := step103 t346 (full p34) (full p36) sp465
              have hp564 := step81 t567 hp565 hp572 hp671
              have hp366 := step104 t346 hp346 (full p36) sp465
              have hp351 := step139 t356 hp353 hp366 hp564
              have hpB34 := step71 tB35 (full pB3) hpB53 hp351
              have hpB62 := step112 tB36 hpB34 hpB66 hp366
              have hp371 := step70 tB37 hpB34 spB76 hp373
              have hpB44 := step105 tB46 hpB46 hpB62 sp465
              have hp362 := step6 t356 hp351 hp366 hp564
              have hpB52 := step72 tB35 hpB34 hpB53 hp351
              exact step100 tB36 hpB34 hpB62 hp362
            · have hpb61 := step60 tb46 spb45 hpb65 sp465
              have hp672 := step93 tb67 hpb61 spb73 hp673
              have hpB63 := step79 tB46 hpB46 (full pB6) sp465
              have hp363 := step114 t346 (full p34) (full p36) sp465
              have hp564 := step80 t356 hp353 hp363 hp565
              exact step100 t567 hp564 hp572 hp672
#print axioms local3
theorem local4 (pbc pb3 pb4 pb5 pb6 pb7 pc3 pc4 pc5 pc6 pc7 p34 p35 p36 p37 p45 p46 p47 p56 p57 p67 : D)
    (tbc3 : hit pbc pb3 pc3)
    (tbc4 : hit pbc pb4 pc4)
    (tbc5 : hit pbc pb5 pc5)
    (tbc6 : hit pbc pb6 pc6)
    (tb35 : hit pb3 pb5 p35)
    (tb36 : hit pb3 pb6 p36)
    (tb37 : hit pb3 pb7 p37)
    (tb45 : hit pb4 pb5 p45)
    (tb46 : hit pb4 pb6 p46)
    (tb47 : hit pb4 pb7 p47)
    (tb57 : hit pb5 pb7 p57)
    (tb67 : hit pb6 pb7 p67)
    (tc37 : hit pc3 pc7 p37)
    (tc57 : hit pc5 pc7 p57)
    (tc67 : hit pc6 pc7 p67)
    (t346 : hit p34 p36 p46)
    (t347 : hit p34 p37 p47)
    (t567 : hit p56 p57 p67)
    : False := by
  rcases split7 (full pbc) with spbc7|spbc7
  · have hpb36 := step0 tbc3 spbc7 (full pb3) (full pc3)
    have hpb46 := step0 tbc4 spbc7 (full pb4) (full pc4)
    have hpb56 := step0 tbc5 spbc7 (full pb5) (full pc5)
    have hpb66 := step0 tbc6 spbc7 (full pb6) (full pc6)
    have hpc36 := step1 tbc3 spbc7 hpb36 (full pc3)
    have hpc46 := step1 tbc4 spbc7 hpb46 (full pc4)
    have hpc56 := step1 tbc5 spbc7 hpb56 (full pc5)
    have hpc66 := step1 tbc6 spbc7 hpb66 (full pc6)
    rcases split6 hpb36 with spb36|spb36
    · have hpb54 := step3 tb35 spb36 hpb56 (full p35)
      have hpb64 := step3 tb36 spb36 hpb66 (full p36)
      have hpb75 := step12 tb37 spb36 (full pb7) (full p37)
      have hp453 := step19 tb45 hpb46 hpb54 (full p45)
      have hp463 := step19 tb46 hpb46 hpb64 (full p46)
      have hp575 := step14 tb57 hpb54 hpb75 (full p57)
      have hp675 := step14 tb67 hpb64 hpb75 (full p67)
      have hp566 := step67 t567 (full p56) hp575 hp675
      have hpc52 := step9 tbc5 spbc7 hpb54 hpc56
      have hpc62 := step9 tbc6 spbc7 hpb64 hpc66
      have hp353 := step10 tb35 spb36 hpb54 (full p35)
      have hp363 := step10 tb36 spb36 hpb64 (full p36)
      have hpc75 := step33 tc57 hpc52 (full pc7) hp575
      rcases split6 hpb46 with spb46|spb46
      · rcases split5 hpb75 with spb75|spb75
        · have hp376 := step26 tb37 spb36 spb75 (full p37)
          have hp476 := step26 tb47 spb46 spb75 (full p47)
          have hp574 := step34 tb57 hpb54 spb75 hp575
          have hp674 := step34 tb67 hpb64 spb75 hp675
          have hpc71 := step20 tc57 hpc52 hpc75 hp574
          exact step68 t567 hp566 hp574 hp674
        · have hp373 := step10 tb37 spb36 spb75 (full p37)
          have hp473 := step10 tb47 spb46 spb75 (full p47)
          have hp571 := step39 tb57 hpb54 spb75 hp575
          have hp671 := step39 tb67 hpb64 spb75 hp675
          have hpc74 := step13 tc57 hpc52 hpc75 hp571
          exact step69 t567 hp566 hp571 hp671
      · have hpc42 := step9 tbc4 spbc7 spb46 hpc46
        have hp451 := step70 tb45 spb46 hpb54 hp453
        have hp461 := step70 tb46 spb46 hpb64 hp463
        have hp475 := step14 tb47 spb46 hpb75 (full p47)
        have hp344 := step71 t346 (full p34) hp363 hp461
        have hp362 := step72 t346 hp344 hp363 hp461
        rcases split5 hpb75 with spb75|spb75
        · have hp376 := step26 tb37 spb36 spb75 (full p37)
          have hp474 := step34 tb47 spb46 spb75 hp475
          have hp574 := step34 tb57 hpb54 spb75 hp575
          have hp674 := step34 tb67 hpb64 spb75 hp675
          have hpc71 := step20 tc57 hpc52 hpc75 hp574
          have hp372 := step73 t347 hp344 hp376 hp474
          exact step68 t567 hp566 hp574 hp674
        · have hp373 := step10 tb37 spb36 spb75 (full p37)
          have hp471 := step39 tb47 spb46 spb75 hp475
          have hp571 := step39 tb57 hpb54 spb75 hp575
          have hp671 := step39 tb67 hpb64 spb75 hp675
          have hpc74 := step13 tc57 hpc52 hpc75 hp571
          have hp372 := step72 t347 hp344 hp373 hp471
          exact step69 t567 hp566 hp571 hp671
    · have hpc32 := step9 tbc3 spbc7 spb36 hpc36
      have hp355 := step5 tb35 spb36 hpb56 (full p35)
      have hp365 := step5 tb36 spb36 hpb66 (full p36)
      have hp375 := step24 tb37 spb36 (full pb7) (full p37)
      have hpc75 := step33 tc37 hpc32 (full pc7) hp375
      rcases split6 hpb46 with spb46|spb46
      · have hpb54 := step3 tb45 spb46 hpb56 (full p45)
        have hpb64 := step3 tb46 spb46 hpb66 (full p46)
        have hpb75 := step12 tb47 spb46 (full pb7) (full p47)
        have hp575 := step14 tb57 hpb54 hpb75 (full p57)
        have hp675 := step14 tb67 hpb64 hpb75 (full p67)
        have hp566 := step67 t567 (full p56) hp575 hp675
        have hpc52 := step9 tbc5 spbc7 hpb54 hpc56
        have hpc62 := step9 tbc6 spbc7 hpb64 hpc66
        have hp351 := step39 tb35 spb36 hpb54 hp355
        have hp361 := step39 tb36 spb36 hpb64 hp365
        have hp453 := step10 tb45 spb46 hpb54 (full p45)
        have hp463 := step10 tb46 spb46 hpb64 (full p46)
        have hp342 := step15 t346 (full p34) hp361 hp463
        have hp462 := step16 t346 hp342 hp361 hp463
        rcases split5 hpb75 with spb75|spb75
        · have hp374 := step34 tb37 spb36 spb75 hp375
          have hp476 := step26 tb47 spb46 spb75 (full p47)
          have hp574 := step34 tb57 hpb54 spb75 hp575
          have hp674 := step34 tb67 hpb64 spb75 hp675
          have hpc71 := step20 tc37 hpc32 hpc75 hp374
          have hp472 := step25 t347 hp342 hp374 hp476
          exact step68 t567 hp566 hp574 hp674
        · have hp371 := step39 tb37 spb36 spb75 hp375
          have hp473 := step10 tb47 spb46 spb75 (full p47)
          have hp571 := step39 tb57 hpb54 spb75 hp575
          have hp671 := step39 tb67 hpb64 spb75 hp675
          have hpc74 := step13 tc37 hpc32 hpc75 hp371
          have hp472 := step16 t347 hp342 hp371 hp473
          exact step69 t567 hp566 hp571 hp671
      · have hpc42 := step9 tbc4 spbc7 spb46 hpc46
        have hp455 := step5 tb45 spb46 hpb56 (full p45)
        have hp465 := step5 tb46 spb46 hpb66 (full p46)
        have hp475 := step24 tb47 spb46 (full pb7) (full p47)
        have hp346 := step67 t346 (full p34) hp365 hp465
        rcases split6 hpb56 with spb56|spb56
        · have hpb75 := step12 tb57 spb56 (full pb7) (full p57)
          rcases split6 hpb66 with spb66|spb66
          · rcases split5 hpb75 with spb75|spb75
            · have hp374 := step34 tb37 spb36 spb75 hp375
              have hp474 := step34 tb47 spb46 spb75 hp475
              have hp576 := step26 tb57 spb56 spb75 (full p57)
              have hp676 := step26 tb67 spb66 spb75 (full p67)
              have hpc71 := step20 tc37 hpc32 hpc75 hp374
              exact step68 t347 hp346 hp374 hp474
            · have hp371 := step39 tb37 spb36 spb75 hp375
              have hp471 := step39 tb47 spb46 spb75 hp475
              have hp573 := step10 tb57 spb56 spb75 (full p57)
              have hp673 := step10 tb67 spb66 spb75 (full p67)
              have hpc74 := step13 tc37 hpc32 hpc75 hp371
              exact step69 t347 hp346 hp371 hp471
          · have hpc62 := step9 tbc6 spbc7 spb66 hpc66
            have hp361 := step39 tb36 spb36 spb66 hp365
            have hp461 := step39 tb46 spb46 spb66 hp465
            have hp675 := step14 tb67 spb66 hpb75 (full p67)
            exact step69 t346 hp346 hp361 hp461
        · have hpc52 := step9 tbc5 spbc7 spb56 hpc56
          have hp351 := step39 tb35 spb36 spb56 hp355
          have hp451 := step39 tb45 spb46 spb56 hp455
          have hp575 := step24 tb57 spb56 (full pb7) (full p57)
          rcases split6 hpb66 with spb66|spb66
          · have hpb75 := step12 tb67 spb66 (full pb7) (full p67)
            rcases split5 hpb75 with spb75|spb75
            · have hp374 := step34 tb37 spb36 spb75 hp375
              have hp474 := step34 tb47 spb46 spb75 hp475
              have hp574 := step34 tb57 spb56 spb75 hp575
              have hp676 := step26 tb67 spb66 spb75 (full p67)
              have hpc71 := step20 tc37 hpc32 hpc75 hp374
              exact step68 t347 hp346 hp374 hp474
            · have hp371 := step39 tb37 spb36 spb75 hp375
              have hp471 := step39 tb47 spb46 spb75 hp475
              have hp571 := step39 tb57 spb56 spb75 hp575
              have hp673 := step10 tb67 spb66 spb75 (full p67)
              have hpc74 := step13 tc37 hpc32 hpc75 hp371
              exact step69 t347 hp346 hp371 hp471
          · have hpc62 := step9 tbc6 spbc7 spb66 hpc66
            have hp361 := step39 tb36 spb36 spb66 hp365
            have hp461 := step39 tb46 spb46 spb66 hp465
            have hp675 := step24 tb67 spb66 (full pb7) (full p67)
            exact step69 t346 hp346 hp361 hp461
  · rcases split6 spbc7 with spbc6|spbc6
    · have hpb35 := step12 tbc3 spbc6 (full pb3) (full pc3)
      have hpb45 := step12 tbc4 spbc6 (full pb4) (full pc4)
      have hpb55 := step12 tbc5 spbc6 (full pb5) (full pc5)
      have hpb65 := step12 tbc6 spbc6 (full pb6) (full pc6)
      rcases split5 hpb35 with spb35|spb35
      · have hpc36 := step26 tbc3 spbc6 spb35 (full pc3)
        have hpb54 := step23 tb35 spb35 hpb55 (full p35)
        have hpb64 := step23 tb36 spb35 hpb65 (full p36)
        have hpb76 := step0 tb37 spb35 (full pb7) (full p37)
        have hp453 := step28 tb45 hpb45 hpb54 (full p45)
        have hp463 := step28 tb46 hpb45 hpb64 (full p46)
        have hp575 := step5 tb57 hpb54 hpb76 (full p57)
        have hp675 := step5 tb67 hpb64 hpb76 (full p67)
        have hp566 := step67 t567 (full p56) hp575 hp675
        have hpc53 := step10 tbc5 spbc6 hpb54 (full pc5)
        have hpc63 := step10 tbc6 spbc6 hpb64 (full pc6)
        have hp352 := step27 tb35 spb35 hpb54 (full p35)
        have hp362 := step27 tb36 spb35 hpb64 (full p36)
        have hp376 := step1 tb37 spb35 hpb76 (full p37)
        have hp345 := step74 t346 (full p34) hp362 hp463
        rcases split5 hpb45 with spb45|spb45
        · have hpc46 := step26 tbc4 spbc6 spb45 (full pc4)
          have hp452 := step75 tb45 spb45 hpb54 hp453
          have hp462 := step75 tb46 spb45 hpb64 hp463
          have hp476 := step1 tb47 spb45 hpb76 (full p47)
          have hp341 := step76 t346 hp345 hp362 hp462
          rcases split6 hpb76 with spb76|spb76
          · rcases split6 hp376 with sp376|sp376
            · have hpc32 := step47 tc37 hpc36 (full pc7) sp376
              have hpc75 := step50 tc37 hpc32 (full pc7) sp376
              have hpc52 := step77 tc57 hpc53 hpc75 hp575
              have hpc62 := step77 tc67 hpc63 hpc75 hp675
              rcases split5 hp575 with sp575|sp575
              · have hpc74 := step13 tc57 hpc52 hpc75 sp575
                have hp671 := step30 tc67 hpc62 hpc74 hp675
                exact step69 t567 hp566 sp575 hp671
              · have hpc71 := step20 tc57 hpc52 hpc75 sp575
                have hp674 := step78 tc67 hpc62 hpc71 hp675
                exact step68 t567 hp566 sp575 hp674
            · have hpc73 := step79 tc37 hpc36 (full pc7) sp376
              have hp574 := step80 tc57 hpc53 hpc73 hp575
              have hp674 := step80 tc67 hpc63 hpc73 hp675
              have hp472 := step9 t347 hp341 sp376 hp476
              exact step68 t567 hp566 hp574 hp674
          · have hp372 := step9 tb37 spb35 spb76 hp376
            have hp472 := step9 tb47 spb45 spb76 hp476
            have hp571 := step39 tb57 hpb54 spb76 hp575
            have hp671 := step39 tb67 hpb64 spb76 hp675
            have hpc32 := step47 tc37 hpc36 (full pc7) hp372
            have hpc52 := step62 tc57 hpc53 (full pc7) hp571
            have hpc62 := step62 tc67 hpc63 (full pc7) hp671
            exact step69 t567 hp566 hp571 hp671
        · have hpc43 := step10 tbc4 spbc6 spb45 (full pc4)
          have hp451 := step70 tb45 spb45 hpb54 hp453
          have hp461 := step70 tb46 spb45 hpb64 hp463
          have hp475 := step5 tb47 spb45 hpb76 (full p47)
          have hp344 := step81 t346 hp345 hp362 hp461
          rcases split6 hpb76 with spb76|spb76
          · rcases split6 hp376 with sp376|sp376
            · have hpc32 := step47 tc37 hpc36 (full pc7) sp376
              have hpc75 := step50 tc37 hpc32 (full pc7) sp376
              have hpc52 := step77 tc57 hpc53 hpc75 hp575
              have hpc62 := step77 tc67 hpc63 hpc75 hp675
              rcases split5 hp575 with sp575|sp575
              · have hpc74 := step13 tc57 hpc52 hpc75 sp575
                have hp671 := step30 tc67 hpc62 hpc74 hp675
                exact step69 t567 hp566 sp575 hp671
              · have hpc71 := step20 tc57 hpc52 hpc75 sp575
                have hp674 := step78 tc67 hpc62 hpc71 hp675
                exact step68 t567 hp566 sp575 hp674
            · have hpc73 := step79 tc37 hpc36 (full pc7) sp376
              have hp574 := step80 tc57 hpc53 hpc73 hp575
              have hp674 := step80 tc67 hpc63 hpc73 hp675
              have hp471 := step39 t347 hp344 sp376 hp475
              exact step68 t567 hp566 hp574 hp674
          · have hp372 := step9 tb37 spb35 spb76 hp376
            have hp471 := step39 tb47 spb45 spb76 hp475
            have hp571 := step39 tb57 hpb54 spb76 hp575
            have hp671 := step39 tb67 hpb64 spb76 hp675
            have hpc32 := step47 tc37 hpc36 (full pc7) hp372
            have hpc52 := step62 tc57 hpc53 (full pc7) hp571
            have hpc62 := step62 tc67 hpc63 (full pc7) hp671
            exact step69 t567 hp566 hp571 hp671
      · have hpc33 := step10 tbc3 spbc6 spb35 (full pc3)
        have hp355 := step14 tb35 spb35 hpb55 (full p35)
        have hp365 := step14 tb36 spb35 hpb65 (full p36)
        have hp375 := step24 tb37 spb35 (full pb7) (full p37)
        rcases split5 hpb45 with spb45|spb45
        · have hpc46 := step26 tbc4 spbc6 spb45 (full pc4)
          have hpb54 := step23 tb45 spb45 hpb55 (full p45)
          have hpb64 := step23 tb46 spb45 hpb65 (full p46)
          have hpb76 := step0 tb47 spb45 (full pb7) (full p47)
          have hp575 := step5 tb57 hpb54 hpb76 (full p57)
          have hp675 := step5 tb67 hpb64 hpb76 (full p67)
          have hp566 := step67 t567 (full p56) hp575 hp675
          have hpc53 := step10 tbc5 spbc6 hpb54 (full pc5)
          have hpc63 := step10 tbc6 spbc6 hpb64 (full pc6)
          have hp351 := step39 tb35 spb35 hpb54 hp355
          have hp361 := step39 tb36 spb35 hpb64 hp365
          have hp452 := step27 tb45 spb45 hpb54 (full p45)
          have hp462 := step27 tb46 spb45 hpb64 (full p46)
          have hp476 := step1 tb47 spb45 hpb76 (full p47)
          have hp342 := step82 t346 (full p34) hp361 hp462
          rcases split6 hpb76 with spb76|spb76
          · rcases split5 hp375 with sp375|sp375
            · have hpc32 := step62 tc37 hpc33 (full pc7) sp375
              have hpc74 := step64 tc37 hpc32 (full pc7) sp375
              have hpc52 := step83 tc57 hpc53 hpc74 hp575
              have hpc62 := step83 tc67 hpc63 hpc74 hp675
              have hp571 := step30 tc57 hpc52 hpc74 hp575
              have hp671 := step30 tc67 hpc62 hpc74 hp675
              exact step69 t567 hp566 hp571 hp671
            · have hpc73 := step84 tc37 hpc33 (full pc7) sp375
              have hp574 := step80 tc57 hpc53 hpc73 hp575
              have hp674 := step80 tc67 hpc63 hpc73 hp675
              have hp472 := step25 t347 hp342 sp375 hp476
              exact step68 t567 hp566 hp574 hp674
          · have hp371 := step39 tb37 spb35 spb76 hp375
            have hp472 := step9 tb47 spb45 spb76 hp476
            have hp571 := step39 tb57 hpb54 spb76 hp575
            have hp671 := step39 tb67 hpb64 spb76 hp675
            have hpc32 := step62 tc37 hpc33 (full pc7) hp371
            have hpc52 := step62 tc57 hpc53 (full pc7) hp571
            have hpc62 := step62 tc67 hpc63 (full pc7) hp671
            exact step69 t567 hp566 hp571 hp671
        · have hpc43 := step10 tbc4 spbc6 spb45 (full pc4)
          have hp455 := step14 tb45 spb45 hpb55 (full p45)
          have hp465 := step14 tb46 spb45 hpb65 (full p46)
          have hp475 := step24 tb47 spb45 (full pb7) (full p47)
          have hp346 := step67 t346 (full p34) hp365 hp465
          rcases split5 hpb55 with spb55|spb55
          · have hpc56 := step26 tbc5 spbc6 spb55 (full pc5)
            have hp354 := step34 tb35 spb35 spb55 hp355
            have hp454 := step34 tb45 spb45 spb55 hp455
            have hpb76 := step0 tb57 spb55 (full pb7) (full p57)
            have hp576 := step1 tb57 spb55 hpb76 (full p57)
            rcases split5 hpb65 with spb65|spb65
            · have hpc66 := step26 tbc6 spbc6 spb65 (full pc6)
              have hp364 := step34 tb36 spb35 spb65 hp365
              have hp464 := step34 tb46 spb45 spb65 hp465
              have hp676 := step1 tb67 spb65 hpb76 (full p67)
              exact step68 t346 hp346 hp364 hp464
            · have hpc63 := step10 tbc6 spbc6 spb65 (full pc6)
              have hp361 := step39 tb36 spb35 spb65 hp365
              have hp461 := step39 tb46 spb45 spb65 hp465
              have hp675 := step5 tb67 spb65 hpb76 (full p67)
              exact step69 t346 hp346 hp361 hp461
          · have hpc53 := step10 tbc5 spbc6 spb55 (full pc5)
            have hp351 := step39 tb35 spb35 spb55 hp355
            have hp451 := step39 tb45 spb45 spb55 hp455
            have hp575 := step24 tb57 spb55 (full pb7) (full p57)
            rcases split5 hpb65 with spb65|spb65
            · have hpc66 := step26 tbc6 spbc6 spb65 (full pc6)
              have hp364 := step34 tb36 spb35 spb65 hp365
              have hp464 := step34 tb46 spb45 spb65 hp465
              have hpb76 := step0 tb67 spb65 (full pb7) (full p67)
              exact step68 t346 hp346 hp364 hp464
            · have hpc63 := step10 tbc6 spbc6 spb65 (full pc6)
              have hp361 := step39 tb36 spb35 spb65 hp365
              have hp461 := step39 tb46 spb45 spb65 hp465
              have hp675 := step24 tb67 spb65 (full pb7) (full p67)
              exact step69 t346 hp346 hp361 hp461
    · have hpc35 := step24 tbc3 spbc6 (full pb3) (full pc3)
      have hpc45 := step24 tbc4 spbc6 (full pb4) (full pc4)
      have hpc55 := step24 tbc5 spbc6 (full pb5) (full pc5)
      have hpc65 := step24 tbc6 spbc6 (full pb6) (full pc6)
      rcases split7 (full pb3) with spb37|spb37
      · have hpc34 := step34 tbc3 spbc6 spb37 hpc35
        have hpb56 := step0 tb35 spb37 (full pb5) (full p35)
        have hpb66 := step0 tb36 spb37 (full pb6) (full p36)
        have hpb76 := step0 tb37 spb37 (full pb7) (full p37)
        have hp375 := step24 tc37 hpc34 (full pc7) (full p37)
        have hp356 := step1 tb35 spb37 hpb56 (full p35)
        have hp366 := step1 tb36 spb37 hpb66 (full p36)
        have hpb72 := step85 tb37 spb37 hpb76 hp375
        have hpb45 := step2 tb47 (full pb4) hpb72 (full p47)
        have hpb54 := step11 tb57 hpb56 hpb72 (full p57)
        have hpb64 := step11 tb67 hpb66 hpb72 (full p67)
        have hpc51 := step39 tbc5 spbc6 hpb54 hpc55
        have hpc61 := step39 tbc6 spbc6 hpb64 hpc65
        have hp352 := step9 tb35 spb37 hpb54 hp356
        have hp362 := step9 tb36 spb37 hpb64 hp366
        have hp374 := step41 tb37 spb37 hpb72 hp375
        have hp453 := step28 tb45 hpb45 hpb54 (full p45)
        have hp463 := step28 tb46 hpb45 hpb64 (full p46)
        have hp575 := step36 tb57 hpb54 hpb72 (full p57)
        have hp675 := step36 tb67 hpb64 hpb72 (full p67)
        have hpc73 := step46 tc37 hpc34 (full pc7) hp374
        have hpc72 := step86 tc57 hpc51 hpc73 hp575
        have hp674 := step41 tc67 hpc61 hpc72 hp675
        have hp345 := step74 t346 (full p34) hp362 hp463
        have hp473 := step28 t347 hp345 hp374 (full p47)
        have hp566 := step87 t567 (full p56) hp575 hp674
        have hp574 := step41 tc57 hpc51 hpc72 hp575
        exact step68 t567 hp566 hp574 hp674
      · rcases split6 spb37 with spb36|spb36
        · have hpb55 := step12 tb35 spb36 (full pb5) (full p35)
          have hpb65 := step12 tb36 spb36 (full pb6) (full p36)
          have hpb75 := step12 tb37 spb36 (full pb7) (full p37)
          rcases split7 (full pb4) with spb47|spb47
          · have hpc44 := step34 tbc4 spbc6 spb47 hpc45
            have hpb54 := step23 tb45 spb47 hpb55 (full p45)
            have hpb64 := step23 tb46 spb47 hpb65 (full p46)
            have hpb74 := step23 tb47 spb47 hpb75 (full p47)
            have hp571 := step4 tb57 hpb54 hpb74 (full p57)
            have hp671 := step4 tb67 hpb64 hpb74 (full p67)
            have hpc54 := step88 tc57 hpc55 (full pc7) hp571
            have hpc64 := step88 tc67 hpc65 (full pc7) hp671
            exact step89 t567 (full p56) hp571 hp671
          · rcases split6 spb47 with spb46|spb46
            · rcases split5 hpb55 with spb55|spb55
              · have hpc54 := step34 tbc5 spbc6 spb55 hpc55
                have hp356 := step26 tb35 spb36 spb55 (full p35)
                have hp456 := step26 tb45 spb46 spb55 (full p45)
                have hpb74 := step23 tb57 spb55 hpb75 (full p57)
                have hp673 := step28 tb67 hpb65 hpb74 (full p67)
                have hp575 := step24 tc57 hpc54 (full pc7) (full p57)
                have hpc76 := step90 tc67 hpc65 (full pc7) hp673
                have hp373 := step10 tb37 spb36 hpb74 (full p37)
                have hp473 := step10 tb47 spb46 hpb74 (full p47)
                exact step58 tb57 spb55 hpb74 hp575
              · have hpc51 := step39 tbc5 spbc6 spb55 hpc55
                have hp353 := step10 tb35 spb36 spb55 (full p35)
                have hp453 := step10 tb45 spb46 spb55 (full p45)
                have hp575 := step14 tb57 spb55 hpb75 (full p57)
                have hpc72 := step59 tc57 hpc51 (full pc7) hp575
                have hp574 := step41 tc57 hpc51 hpc72 hp575
                have hp673 := step8 t567 (full p56) hp574 (full p67)
                have hpb71 := step60 tb57 spb55 hpb75 hp574
                exact step91 tb67 hpb65 hpb71 hp673
            · have hpc41 := step39 tbc4 spbc6 spb46 hpc45
              have hp455 := step14 tb45 spb46 hpb55 (full p45)
              have hp465 := step14 tb46 spb46 hpb65 (full p46)
              have hp475 := step14 tb47 spb46 hpb75 (full p47)
              rcases split5 hpb55 with spb55|spb55
              · have hpc54 := step34 tbc5 spbc6 spb55 hpc55
                have hp356 := step26 tb35 spb36 spb55 (full p35)
                have hp454 := step34 tb45 spb46 spb55 hp455
                have hpb74 := step23 tb57 spb55 hpb75 (full p57)
                have hp673 := step28 tb67 hpb65 hpb74 (full p67)
                have hp575 := step24 tc57 hpc54 (full pc7) (full p57)
                have hpc76 := step90 tc67 hpc65 (full pc7) hp673
                have hp373 := step10 tb37 spb36 hpb74 (full p37)
                have hp471 := step39 tb47 spb46 hpb74 hp475
                exact step58 tb57 spb55 hpb74 hp575
              · have hpc51 := step39 tbc5 spbc6 spb55 hpc55
                have hp353 := step10 tb35 spb36 spb55 (full p35)
                have hp451 := step39 tb45 spb46 spb55 hp455
                have hp575 := step14 tb57 spb55 hpb75 (full p57)
                have hpc72 := step59 tc57 hpc51 (full pc7) hp575
                have hp574 := step41 tc57 hpc51 hpc72 hp575
                have hp673 := step8 t567 (full p56) hp574 (full p67)
                have hpb71 := step60 tb57 spb55 hpb75 hp574
                exact step91 tb67 hpb65 hpb71 hp673
        · have hpc31 := step39 tbc3 spbc6 spb36 hpc35
          have hp355 := step24 tb35 spb36 (full pb5) (full p35)
          have hp365 := step24 tb36 spb36 (full pb6) (full p36)
          have hp375 := step24 tb37 spb36 (full pb7) (full p37)
          have hpc72 := step59 tc37 hpc31 (full pc7) hp375
          have hp374 := step41 tc37 hpc31 hpc72 hp375
          have hp473 := step8 t347 (full p34) hp374 (full p47)
          have hpb73 := step46 tb37 spb36 (full pb7) hp374
          rcases split7 (full pb4) with spb47|spb47
          · have hpc44 := step34 tbc4 spbc6 spb47 hpc45
            have hpb56 := step0 tb45 spb47 (full pb5) (full p45)
            have hpb66 := step0 tb46 spb47 (full pb6) (full p46)
            have hpb72 := step92 tb47 spb47 hpb73 hp473
            have hpb54 := step11 tb57 hpb56 hpb72 (full p57)
            have hpb64 := step11 tb67 hpb66 hpb72 (full p67)
            have hpc51 := step39 tbc5 spbc6 hpb54 hpc55
            have hpc61 := step39 tbc6 spbc6 hpb64 hpc65
            have hp351 := step39 tb35 spb36 hpb54 hp355
            have hp361 := step39 tb36 spb36 hpb64 hp365
            have hp452 := step27 tb45 spb47 hpb54 (full p45)
            have hp462 := step27 tb46 spb47 hpb64 (full p46)
            have hp472 := step93 tb47 spb47 hpb72 hp473
            have hp575 := step36 tb57 hpb54 hpb72 (full p57)
            have hp675 := step36 tb67 hpb64 hpb72 (full p67)
            have hp574 := step41 tc57 hpc51 hpc72 hp575
            have hp674 := step41 tc67 hpc61 hpc72 hp675
            have hp342 := step82 t346 (full p34) hp361 hp462
            exact step94 t567 (full p56) hp574 hp674
          · rcases split6 spb47 with spb46|spb46
            · have hpb55 := step12 tb45 spb46 (full pb5) (full p45)
              have hpb65 := step12 tb46 spb46 (full pb6) (full p46)
              have hpb71 := step95 tb47 spb46 hpb73 hp473
              have hpb54 := step38 tb57 hpb55 hpb71 (full p57)
              have hpb64 := step38 tb67 hpb65 hpb71 (full p67)
              have hpc51 := step39 tbc5 spbc6 hpb54 hpc55
              have hpc61 := step39 tbc6 spbc6 hpb64 hpc65
              have hp351 := step39 tb35 spb36 hpb54 hp355
              have hp361 := step39 tb36 spb36 hpb64 hp365
              have hp453 := step10 tb45 spb46 hpb54 (full p45)
              have hp463 := step10 tb46 spb46 hpb64 (full p46)
              have hp472 := step16 tb47 spb46 hpb71 hp473
              have hp574 := step61 tb57 hpb54 hpb71 (full p57)
              have hp674 := step61 tb67 hpb64 hpb71 (full p67)
              have hp342 := step15 t346 (full p34) hp361 hp463
              exact step94 t567 (full p56) hp574 hp674
            · have hpc41 := step39 tbc4 spbc6 spb46 hpc45
              have hp455 := step24 tb45 spb46 (full pb5) (full p45)
              have hp465 := step24 tb46 spb46 (full pb6) (full p46)
              have hpb72 := step96 tb47 spb46 hpb73 hp473
              have hpb55 := step2 tb57 (full pb5) hpb72 (full p57)
              have hpb65 := step2 tb67 (full pb6) hpb72 (full p67)
              have hp346 := step67 t346 (full p34) hp365 hp465
              have hp471 := step97 tb47 spb46 hpb72 hp473
              rcases split5 hpb55 with spb55|spb55
              · have hpc54 := step34 tbc5 spbc6 spb55 hpc55
                have hp354 := step34 tb35 spb36 spb55 hp355
                have hp454 := step34 tb45 spb46 spb55 hp455
                have hp576 := step98 tb57 spb55 hpb72 (full p57)
                have hp574 := step99 tc57 hpc54 hpc72 hp576
                have hp673 := step8 t567 (full p56) hp574 (full p67)
                rcases split5 hpb65 with spb65|spb65
                · have hpc64 := step34 tbc6 spbc6 spb65 hpc65
                  have hp364 := step34 tb36 spb36 spb65 hp365
                  have hp464 := step34 tb46 spb46 spb65 hp465
                  have hp672 := step93 tb67 spb65 hpb72 hp673
                  exact step100 tc67 hpc64 hpc72 hp672
                · have hpc61 := step39 tbc6 spbc6 spb65 hpc65
                  have hp361 := step39 tb36 spb36 spb65 hp365
                  have hp461 := step39 tb46 spb46 spb65 hp465
                  have hp671 := step97 tb67 spb65 hpb72 hp673
                  exact step101 tc67 hpc61 hpc72 hp671
              · have hpc51 := step39 tbc5 spbc6 spb55 hpc55
                have hp351 := step39 tb35 spb36 spb55 hp355
                have hp451 := step39 tb45 spb46 spb55 hp455
                have hp575 := step36 tb57 spb55 hpb72 (full p57)
                have hp574 := step41 tc57 hpc51 hpc72 hp575
                have hp673 := step8 t567 (full p56) hp574 (full p67)
                rcases split5 hpb65 with spb65|spb65
                · have hpc64 := step34 tbc6 spbc6 spb65 hpc65
                  have hp364 := step34 tb36 spb36 spb65 hp365
                  have hp464 := step34 tb46 spb46 spb65 hp465
                  have hp672 := step93 tb67 spb65 hpb72 hp673
                  exact step100 tc67 hpc64 hpc72 hp672
                · have hpc61 := step39 tbc6 spbc6 spb65 hpc65
                  have hp361 := step39 tb36 spb36 spb65 hp365
                  have hp461 := step39 tb46 spb46 spb65 hp465
                  have hp671 := step97 tb67 spb65 hpb72 hp673
                  exact step101 tc67 hpc61 hpc72 hp671
#print axioms local4
theorem step140 {x y z : D} : hit x y z → has 5 x → has 3 y → has 3 z → has 2 y := by cases x <;> cases y <;> cases z <;> decide
theorem local5 (pbc pb3 pb4 pb5 pb6 pb7 pc3 pc4 pc5 pc6 pc7 p34 p35 p36 p37 p45 p46 p47 p56 p57 p67 : D)
    (tbc3 : hit pbc pb3 pc3)
    (tbc4 : hit pbc pb4 pc4)
    (tbc5 : hit pbc pb5 pc5)
    (tbc6 : hit pbc pb6 pc6)
    (tb35 : hit pb3 pb5 p35)
    (tb36 : hit pb3 pb6 p36)
    (tb37 : hit pb3 pb7 p37)
    (tb45 : hit pb4 pb5 p45)
    (tb46 : hit pb4 pb6 p46)
    (tb47 : hit pb4 pb7 p47)
    (tb57 : hit pb5 pb7 p57)
    (tb67 : hit pb6 pb7 p67)
    (tc37 : hit pc3 pc7 p37)
    (tc57 : hit pc5 pc7 p57)
    (t345 : hit p34 p35 p45)
    (t346 : hit p34 p36 p46)
    (t347 : hit p34 p37 p47)
    (t356 : hit p35 p36 p56)
    : False := by
  rcases split7 (full pbc) with spbc7|spbc7
  · have hpb36 := step0 tbc3 spbc7 (full pb3) (full pc3)
    have hpb46 := step0 tbc4 spbc7 (full pb4) (full pc4)
    have hpb56 := step0 tbc5 spbc7 (full pb5) (full pc5)
    have hpb66 := step0 tbc6 spbc7 (full pb6) (full pc6)
    have hpc36 := step1 tbc3 spbc7 hpb36 (full pc3)
    have hpc46 := step1 tbc4 spbc7 hpb46 (full pc4)
    have hpc56 := step1 tbc5 spbc7 hpb56 (full pc5)
    have hpc66 := step1 tbc6 spbc7 hpb66 (full pc6)
    rcases split6 hpb36 with spb36|spb36
    · have hpb54 := step3 tb35 spb36 hpb56 (full p35)
      have hpb64 := step3 tb36 spb36 hpb66 (full p36)
      have hpb75 := step12 tb37 spb36 (full pb7) (full p37)
      have hp453 := step19 tb45 hpb46 hpb54 (full p45)
      have hp463 := step19 tb46 hpb46 hpb64 (full p46)
      have hp575 := step14 tb57 hpb54 hpb75 (full p57)
      have hp675 := step14 tb67 hpb64 hpb75 (full p67)
      have hpc52 := step9 tbc5 spbc7 hpb54 hpc56
      have hpc62 := step9 tbc6 spbc7 hpb64 hpc66
      have hp353 := step10 tb35 spb36 hpb54 (full p35)
      have hp363 := step10 tb36 spb36 hpb64 (full p36)
      have hpc75 := step33 tc57 hpc52 (full pc7) hp575
      have hp566 := step42 t356 hp353 hp363 (full p56)
      rcases split6 hpb46 with spb46|spb46
      · rcases split5 hpb75 with spb75|spb75
        · have hp376 := step26 tb37 spb36 spb75 (full p37)
          have hp476 := step26 tb47 spb46 spb75 (full p47)
          have hp574 := step34 tb57 hpb54 spb75 hp575
          have hp674 := step34 tb67 hpb64 spb75 hp675
          have hpc71 := step20 tc57 hpc52 hpc75 hp574
          rcases split3 hp353 with sp353|sp353
          · have hp342 := step15 t345 (full p34) sp353 hp453
            have hp361 := step95 t346 hp342 hp363 hp463
            have hp374 := step117 t347 hp342 hp376 hp476
            exact step55 t356 sp353 hp361 hp566
          · have hp345 := step74 t345 (full p34) sp353 hp453
            have hp362 := step140 t346 hp345 hp363 hp463
            exact step53 t356 sp353 hp362 hp566
        · have hp373 := step10 tb37 spb36 spb75 (full p37)
          have hp473 := step10 tb47 spb46 spb75 (full p47)
          have hp571 := step39 tb57 hpb54 spb75 hp575
          have hp671 := step39 tb67 hpb64 spb75 hp675
          have hpc74 := step13 tc57 hpc52 hpc75 hp571
          rcases split3 hp353 with sp353|sp353
          · have hp342 := step15 t345 (full p34) sp353 hp453
            have hp361 := step95 t346 hp342 hp363 hp463
            have hp371 := step95 t347 hp342 hp373 hp473
            exact step55 t356 sp353 hp361 hp566
          · have hp345 := step74 t345 (full p34) sp353 hp453
            have hp362 := step140 t346 hp345 hp363 hp463
            have hp372 := step140 t347 hp345 hp373 hp473
            exact step53 t356 sp353 hp362 hp566
      · have hpc42 := step9 tbc4 spbc7 spb46 hpc46
        have hp451 := step70 tb45 spb46 hpb54 hp453
        have hp461 := step70 tb46 spb46 hpb64 hp463
        have hp475 := step14 tb47 spb46 hpb75 (full p47)
        have hp344 := step71 t345 (full p34) hp353 hp451
        have hp362 := step72 t346 hp344 hp363 hp461
        have hp351 := step56 t356 hp353 hp362 hp566
        exact step133 t345 hp344 hp351 hp451
    · have hpc32 := step9 tbc3 spbc7 spb36 hpc36
      have hp355 := step5 tb35 spb36 hpb56 (full p35)
      have hp365 := step5 tb36 spb36 hpb66 (full p36)
      have hp375 := step24 tb37 spb36 (full pb7) (full p37)
      have hpc75 := step33 tc37 hpc32 (full pc7) hp375
      rcases split6 hpb46 with spb46|spb46
      · have hpb54 := step3 tb45 spb46 hpb56 (full p45)
        have hpb64 := step3 tb46 spb46 hpb66 (full p46)
        have hpb75 := step12 tb47 spb46 (full pb7) (full p47)
        have hp575 := step14 tb57 hpb54 hpb75 (full p57)
        have hp675 := step14 tb67 hpb64 hpb75 (full p67)
        have hpc52 := step9 tbc5 spbc7 hpb54 hpc56
        have hpc62 := step9 tbc6 spbc7 hpb64 hpc66
        have hp351 := step39 tb35 spb36 hpb54 hp355
        have hp361 := step39 tb36 spb36 hpb64 hp365
        have hp453 := step10 tb45 spb46 hpb54 (full p45)
        have hp463 := step10 tb46 spb46 hpb64 (full p46)
        have hp342 := step15 t345 (full p34) hp351 hp453
        have hp462 := step16 t346 hp342 hp361 hp463
        exact step21 t356 hp351 hp361 (full p56)
      · have hpc42 := step9 tbc4 spbc7 spb46 hpc46
        have hp455 := step5 tb45 spb46 hpb56 (full p45)
        have hp465 := step5 tb46 spb46 hpb66 (full p46)
        have hp475 := step24 tb47 spb46 (full pb7) (full p47)
        have hp346 := step67 t345 (full p34) hp355 hp455
        rcases split6 hpb56 with spb56|spb56
        · have hpb75 := step12 tb57 spb56 (full pb7) (full p57)
          rcases split6 hpb66 with spb66|spb66
          · rcases split5 hpb75 with spb75|spb75
            · have hp374 := step34 tb37 spb36 spb75 hp375
              have hp474 := step34 tb47 spb46 spb75 hp475
              have hp576 := step26 tb57 spb56 spb75 (full p57)
              have hp676 := step26 tb67 spb66 spb75 (full p67)
              have hpc71 := step20 tc37 hpc32 hpc75 hp374
              exact step68 t347 hp346 hp374 hp474
            · have hp371 := step39 tb37 spb36 spb75 hp375
              have hp471 := step39 tb47 spb46 spb75 hp475
              have hp573 := step10 tb57 spb56 spb75 (full p57)
              have hp673 := step10 tb67 spb66 spb75 (full p67)
              have hpc74 := step13 tc37 hpc32 hpc75 hp371
              exact step69 t347 hp346 hp371 hp471
          · have hpc62 := step9 tbc6 spbc7 spb66 hpc66
            have hp361 := step39 tb36 spb36 spb66 hp365
            have hp461 := step39 tb46 spb46 spb66 hp465
            have hp675 := step14 tb67 spb66 hpb75 (full p67)
            exact step69 t346 hp346 hp361 hp461
        · have hpc52 := step9 tbc5 spbc7 spb56 hpc56
          have hp351 := step39 tb35 spb36 spb56 hp355
          have hp451 := step39 tb45 spb46 spb56 hp455
          have hp575 := step24 tb57 spb56 (full pb7) (full p57)
          exact step69 t345 hp346 hp351 hp451
  · rcases split6 spbc7 with spbc6|spbc6
    · have hpb35 := step12 tbc3 spbc6 (full pb3) (full pc3)
      have hpb45 := step12 tbc4 spbc6 (full pb4) (full pc4)
      have hpb55 := step12 tbc5 spbc6 (full pb5) (full pc5)
      have hpb65 := step12 tbc6 spbc6 (full pb6) (full pc6)
      rcases split5 hpb35 with spb35|spb35
      · have hpc36 := step26 tbc3 spbc6 spb35 (full pc3)
        have hpb54 := step23 tb35 spb35 hpb55 (full p35)
        have hpb64 := step23 tb36 spb35 hpb65 (full p36)
        have hpb76 := step0 tb37 spb35 (full pb7) (full p37)
        have hp453 := step28 tb45 hpb45 hpb54 (full p45)
        have hp463 := step28 tb46 hpb45 hpb64 (full p46)
        have hp575 := step5 tb57 hpb54 hpb76 (full p57)
        have hp675 := step5 tb67 hpb64 hpb76 (full p67)
        have hpc53 := step10 tbc5 spbc6 hpb54 (full pc5)
        have hpc63 := step10 tbc6 spbc6 hpb64 (full pc6)
        have hp352 := step27 tb35 spb35 hpb54 (full p35)
        have hp362 := step27 tb36 spb35 hpb64 (full p36)
        have hp376 := step1 tb37 spb35 hpb76 (full p37)
        have hp345 := step74 t345 (full p34) hp352 hp453
        exact step7 t356 hp352 hp362 (full p56)
      · have hpc33 := step10 tbc3 spbc6 spb35 (full pc3)
        have hp355 := step14 tb35 spb35 hpb55 (full p35)
        have hp365 := step14 tb36 spb35 hpb65 (full p36)
        have hp375 := step24 tb37 spb35 (full pb7) (full p37)
        rcases split5 hpb45 with spb45|spb45
        · have hpc46 := step26 tbc4 spbc6 spb45 (full pc4)
          have hpb54 := step23 tb45 spb45 hpb55 (full p45)
          have hpb64 := step23 tb46 spb45 hpb65 (full p46)
          have hpb76 := step0 tb47 spb45 (full pb7) (full p47)
          have hp575 := step5 tb57 hpb54 hpb76 (full p57)
          have hp675 := step5 tb67 hpb64 hpb76 (full p67)
          have hpc53 := step10 tbc5 spbc6 hpb54 (full pc5)
          have hpc63 := step10 tbc6 spbc6 hpb64 (full pc6)
          have hp351 := step39 tb35 spb35 hpb54 hp355
          have hp361 := step39 tb36 spb35 hpb64 hp365
          have hp452 := step27 tb45 spb45 hpb54 (full p45)
          have hp462 := step27 tb46 spb45 hpb64 (full p46)
          have hp476 := step1 tb47 spb45 hpb76 (full p47)
          have hp342 := step82 t345 (full p34) hp351 hp452
          exact step21 t356 hp351 hp361 (full p56)
        · have hpc43 := step10 tbc4 spbc6 spb45 (full pc4)
          have hp455 := step14 tb45 spb45 hpb55 (full p45)
          have hp465 := step14 tb46 spb45 hpb65 (full p46)
          have hp475 := step24 tb47 spb45 (full pb7) (full p47)
          have hp346 := step67 t345 (full p34) hp355 hp455
          rcases split5 hpb55 with spb55|spb55
          · have hpc56 := step26 tbc5 spbc6 spb55 (full pc5)
            have hp354 := step34 tb35 spb35 spb55 hp355
            have hp454 := step34 tb45 spb45 spb55 hp455
            have hpb76 := step0 tb57 spb55 (full pb7) (full p57)
            exact step68 t345 hp346 hp354 hp454
          · have hpc53 := step10 tbc5 spbc6 spb55 (full pc5)
            have hp351 := step39 tb35 spb35 spb55 hp355
            have hp451 := step39 tb45 spb45 spb55 hp455
            have hp575 := step24 tb57 spb55 (full pb7) (full p57)
            exact step69 t345 hp346 hp351 hp451
    · have hpc35 := step24 tbc3 spbc6 (full pb3) (full pc3)
      have hpc45 := step24 tbc4 spbc6 (full pb4) (full pc4)
      have hpc55 := step24 tbc5 spbc6 (full pb5) (full pc5)
      have hpc65 := step24 tbc6 spbc6 (full pb6) (full pc6)
      rcases split7 (full pb3) with spb37|spb37
      · have hpc34 := step34 tbc3 spbc6 spb37 hpc35
        have hpb56 := step0 tb35 spb37 (full pb5) (full p35)
        have hpb66 := step0 tb36 spb37 (full pb6) (full p36)
        have hpb76 := step0 tb37 spb37 (full pb7) (full p37)
        have hp375 := step24 tc37 hpc34 (full pc7) (full p37)
        have hp356 := step1 tb35 spb37 hpb56 (full p35)
        have hp366 := step1 tb36 spb37 hpb66 (full p36)
        have hpb72 := step85 tb37 spb37 hpb76 hp375
        have hpb45 := step2 tb47 (full pb4) hpb72 (full p47)
        have hpb54 := step11 tb57 hpb56 hpb72 (full p57)
        have hpb64 := step11 tb67 hpb66 hpb72 (full p67)
        have hpc51 := step39 tbc5 spbc6 hpb54 hpc55
        have hpc61 := step39 tbc6 spbc6 hpb64 hpc65
        have hp352 := step9 tb35 spb37 hpb54 hp356
        have hp362 := step9 tb36 spb37 hpb64 hp366
        have hp374 := step41 tb37 spb37 hpb72 hp375
        have hp453 := step28 tb45 hpb45 hpb54 (full p45)
        have hp463 := step28 tb46 hpb45 hpb64 (full p46)
        have hp575 := step36 tb57 hpb54 hpb72 (full p57)
        have hp675 := step36 tb67 hpb64 hpb72 (full p67)
        have hpc73 := step46 tc37 hpc34 (full pc7) hp374
        have hpc72 := step86 tc57 hpc51 hpc73 hp575
        have hp345 := step74 t345 (full p34) hp352 hp453
        have hp473 := step28 t347 hp345 hp374 (full p47)
        exact step7 t356 hp352 hp362 (full p56)
      · rcases split6 spb37 with spb36|spb36
        · have hpb55 := step12 tb35 spb36 (full pb5) (full p35)
          have hpb65 := step12 tb36 spb36 (full pb6) (full p36)
          have hpb75 := step12 tb37 spb36 (full pb7) (full p37)
          rcases split7 (full pb4) with spb47|spb47
          · have hpc44 := step34 tbc4 spbc6 spb47 hpc45
            have hpb54 := step23 tb45 spb47 hpb55 (full p45)
            have hpb64 := step23 tb46 spb47 hpb65 (full p46)
            have hpb74 := step23 tb47 spb47 hpb75 (full p47)
            have hp571 := step4 tb57 hpb54 hpb74 (full p57)
            have hp671 := step4 tb67 hpb64 hpb74 (full p67)
            have hpc54 := step88 tc57 hpc55 (full pc7) hp571
            exact step138 tbc5 spbc6 hpb54 hpc54
          · rcases split6 spb47 with spb46|spb46
            · rcases split5 hpb55 with spb55|spb55
              · have hpc54 := step34 tbc5 spbc6 spb55 hpc55
                have hp356 := step26 tb35 spb36 spb55 (full p35)
                have hp456 := step26 tb45 spb46 spb55 (full p45)
                have hpb74 := step23 tb57 spb55 hpb75 (full p57)
                have hp673 := step28 tb67 hpb65 hpb74 (full p67)
                have hp575 := step24 tc57 hpc54 (full pc7) (full p57)
                have hp373 := step10 tb37 spb36 hpb74 (full p37)
                have hp473 := step10 tb47 spb46 hpb74 (full p47)
                exact step58 tb57 spb55 hpb74 hp575
              · have hpc51 := step39 tbc5 spbc6 spb55 hpc55
                have hp353 := step10 tb35 spb36 spb55 (full p35)
                have hp453 := step10 tb45 spb46 spb55 (full p45)
                have hp575 := step14 tb57 spb55 hpb75 (full p57)
                have hpc72 := step59 tc57 hpc51 (full pc7) hp575
                have hp574 := step41 tc57 hpc51 hpc72 hp575
                have hpb71 := step60 tb57 spb55 hpb75 hp574
                have hpb64 := step38 tb67 hpb65 hpb71 (full p67)
                have hpc61 := step39 tbc6 spbc6 hpb64 hpc65
                have hp363 := step10 tb36 spb36 hpb64 (full p36)
                have hp376 := step26 tb37 spb36 hpb71 (full p37)
                have hp463 := step10 tb46 spb46 hpb64 (full p46)
                have hp476 := step26 tb47 spb46 hpb71 (full p47)
                have hp674 := step61 tb67 hpb64 hpb71 (full p67)
                have hp566 := step42 t356 hp353 hp363 (full p56)
                rcases split3 hp353 with sp353|sp353
                · have hp342 := step15 t345 (full p34) sp353 hp453
                  have hp361 := step95 t346 hp342 hp363 hp463
                  have hp374 := step117 t347 hp342 hp376 hp476
                  exact step55 t356 sp353 hp361 hp566
                · have hp345 := step74 t345 (full p34) sp353 hp453
                  have hp362 := step140 t346 hp345 hp363 hp463
                  exact step53 t356 sp353 hp362 hp566
            · have hpc41 := step39 tbc4 spbc6 spb46 hpc45
              have hp455 := step14 tb45 spb46 hpb55 (full p45)
              have hp465 := step14 tb46 spb46 hpb65 (full p46)
              have hp475 := step14 tb47 spb46 hpb75 (full p47)
              rcases split5 hpb55 with spb55|spb55
              · have hpc54 := step34 tbc5 spbc6 spb55 hpc55
                have hp356 := step26 tb35 spb36 spb55 (full p35)
                have hp454 := step34 tb45 spb46 spb55 hp455
                have hpb74 := step23 tb57 spb55 hpb75 (full p57)
                have hp673 := step28 tb67 hpb65 hpb74 (full p67)
                have hp575 := step24 tc57 hpc54 (full pc7) (full p57)
                have hp345 := step102 t345 (full p34) hp356 hp454
                have hp373 := step10 tb37 spb36 hpb74 (full p37)
                have hp471 := step39 tb47 spb46 hpb74 hp475
                exact step58 tb57 spb55 hpb74 hp575
              · have hpc51 := step39 tbc5 spbc6 spb55 hpc55
                have hp353 := step10 tb35 spb36 spb55 (full p35)
                have hp451 := step39 tb45 spb46 spb55 hp455
                have hp575 := step14 tb57 spb55 hpb75 (full p57)
                have hpc72 := step59 tc57 hpc51 (full pc7) hp575
                have hp344 := step71 t345 (full p34) hp353 hp451
                have hp574 := step41 tc57 hpc51 hpc72 hp575
                have hp352 := step72 t345 hp344 hp353 hp451
                have hp365 := step12 t356 hp352 (full p36) (full p56)
                have hpb71 := step60 tb57 spb55 hpb75 hp574
                have hpb64 := step38 tb67 hpb65 hpb71 (full p67)
                have hpc61 := step39 tbc6 spbc6 hpb64 hpc65
                have hp361 := step30 tb36 spb36 hpb64 hp365
                have hp376 := step26 tb37 spb36 hpb71 (full p37)
                have hp461 := step39 tb46 spb46 hpb64 hp465
                have hp474 := step34 tb47 spb46 hpb71 hp475
                have hp674 := step61 tb67 hpb64 hpb71 (full p67)
                exact step133 t346 hp344 hp361 hp461
        · have hpc31 := step39 tbc3 spbc6 spb36 hpc35
          have hp355 := step24 tb35 spb36 (full pb5) (full p35)
          have hp365 := step24 tb36 spb36 (full pb6) (full p36)
          have hp375 := step24 tb37 spb36 (full pb7) (full p37)
          have hpc72 := step59 tc37 hpc31 (full pc7) hp375
          have hp374 := step41 tc37 hpc31 hpc72 hp375
          have hp473 := step8 t347 (full p34) hp374 (full p47)
          have hpb73 := step46 tb37 spb36 (full pb7) hp374
          rcases split7 (full pb4) with spb47|spb47
          · have hpc44 := step34 tbc4 spbc6 spb47 hpc45
            have hpb56 := step0 tb45 spb47 (full pb5) (full p45)
            have hpb66 := step0 tb46 spb47 (full pb6) (full p46)
            have hpb72 := step92 tb47 spb47 hpb73 hp473
            have hpb54 := step11 tb57 hpb56 hpb72 (full p57)
            have hpb64 := step11 tb67 hpb66 hpb72 (full p67)
            have hpc51 := step39 tbc5 spbc6 hpb54 hpc55
            have hpc61 := step39 tbc6 spbc6 hpb64 hpc65
            have hp351 := step39 tb35 spb36 hpb54 hp355
            have hp361 := step39 tb36 spb36 hpb64 hp365
            have hp452 := step27 tb45 spb47 hpb54 (full p45)
            have hp462 := step27 tb46 spb47 hpb64 (full p46)
            have hp472 := step93 tb47 spb47 hpb72 hp473
            have hp575 := step36 tb57 hpb54 hpb72 (full p57)
            have hp675 := step36 tb67 hpb64 hpb72 (full p67)
            have hp574 := step41 tc57 hpc51 hpc72 hp575
            have hp342 := step82 t345 (full p34) hp351 hp452
            exact step21 t356 hp351 hp361 (full p56)
          · rcases split6 spb47 with spb46|spb46
            · have hpb55 := step12 tb45 spb46 (full pb5) (full p45)
              have hpb65 := step12 tb46 spb46 (full pb6) (full p46)
              have hpb71 := step95 tb47 spb46 hpb73 hp473
              have hpb54 := step38 tb57 hpb55 hpb71 (full p57)
              have hpb64 := step38 tb67 hpb65 hpb71 (full p67)
              have hpc51 := step39 tbc5 spbc6 hpb54 hpc55
              have hpc61 := step39 tbc6 spbc6 hpb64 hpc65
              have hp351 := step39 tb35 spb36 hpb54 hp355
              have hp361 := step39 tb36 spb36 hpb64 hp365
              have hp453 := step10 tb45 spb46 hpb54 (full p45)
              have hp463 := step10 tb46 spb46 hpb64 (full p46)
              have hp472 := step16 tb47 spb46 hpb71 hp473
              have hp574 := step61 tb57 hpb54 hpb71 (full p57)
              have hp674 := step61 tb67 hpb64 hpb71 (full p67)
              have hp342 := step15 t345 (full p34) hp351 hp453
              have hp462 := step16 t346 hp342 hp361 hp463
              exact step21 t356 hp351 hp361 (full p56)
            · have hpc41 := step39 tbc4 spbc6 spb46 hpc45
              have hp455 := step24 tb45 spb46 (full pb5) (full p45)
              have hp465 := step24 tb46 spb46 (full pb6) (full p46)
              have hpb72 := step96 tb47 spb46 hpb73 hp473
              have hpb55 := step2 tb57 (full pb5) hpb72 (full p57)
              have hpb65 := step2 tb67 (full pb6) hpb72 (full p67)
              have hp346 := step67 t345 (full p34) hp355 hp455
              have hp471 := step97 tb47 spb46 hpb72 hp473
              rcases split5 hpb55 with spb55|spb55
              · have hpc54 := step34 tbc5 spbc6 spb55 hpc55
                have hp354 := step34 tb35 spb36 spb55 hp355
                have hp454 := step34 tb45 spb46 spb55 hp455
                have hp576 := step98 tb57 spb55 hpb72 (full p57)
                have hp574 := step99 tc57 hpc54 hpc72 hp576
                exact step68 t345 hp346 hp354 hp454
              · have hpc51 := step39 tbc5 spbc6 spb55 hpc55
                have hp351 := step39 tb35 spb36 spb55 hp355
                have hp451 := step39 tb45 spb46 spb55 hp455
                have hp575 := step36 tb57 spb55 hpb72 (full p57)
                have hp574 := step41 tc57 hpc51 hpc72 hp575
                exact step69 t345 hp346 hp351 hp451
#print axioms local5
end Local
