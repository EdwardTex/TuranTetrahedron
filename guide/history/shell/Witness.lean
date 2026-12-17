import Std
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
namespace Near
-- 0 missing, 1 forward, 2 reverse. Pair order ij,ik,jk.
abbrev D := Fin 3
def hit (a b c : D) : Bool :=
  !((a == 0 && b == 0) || (a == 0 && c == 0) || (b == 0 && c == 0) ||
    (a == 1 && b == 1) || (a == 2 && c == 1) || (b == 2 && c == 2))
theorem force : ∀ i j k p q r : D, hit p i j → hit q i k → hit r j k →
    i = 1 ∨ j = 1 ∨ k = 1 := by decide +kernel
theorem clash : ∀ xa ya xy : D, hit xa 1 1 → hit ya 1 1 → ¬ hit xy xa ya := by
  decide +kernel
abbrev T := Fin 3
def localOK (u : T → D) (p : T → T → D) : Prop :=
  hit (p 0 1) (u 0) (u 1) ∧ hit (p 0 2) (u 0) (u 2) ∧ hit (p 1 2) (u 1) (u 2)
theorem send (u : T → D) (p : T → T → D) (h : localOK u p) : ∃ i, u i = 1 := by
  rcases force _ _ _ _ _ _ h.1 h.2.1 h.2.2 with h0|h1|h2
  · exact ⟨0,h0⟩
  · exact ⟨1,h1⟩
  · exact ⟨2,h2⟩
-- Every one of x, y, a has three vertices. Spokes are ordered towards b.
theorem obstruction (x y a : T → D) (xx yy aa xa ya xy : T → T → D)
    (hx : localOK x xx) (hy : localOK y yy) (ha : localOK a aa)
    (hxa : ∀ i k, hit (xa i k) (x i) (a k))
    (hya : ∀ j k, hit (ya j k) (y j) (a k))
    (hxy : ∀ i j k, hit (xy i j) (xa i k) (ya j k)) : False := by
  obtain ⟨i,hi⟩ := send x xx hx
  obtain ⟨j,hj⟩ := send y yy hy
  obtain ⟨k,hk⟩ := send a aa ha
  apply clash (xa i k) (ya j k) (xy i j) _ _ (hxy i j k)
  · simpa [hi,hk] using hxa i k
  · simpa [hj,hk] using hya j k
#print axioms obstruction
end Near
