import Std
namespace Lift
variable {V C T : Type}
def Free (G : C → C → C → Prop) :=
  ∀ a b c d, G a b c → G a b d → G a c d → G b c d → False
theorem liftFree (G : C → C → C → Prop) (H : V → V → V → Prop)
    (color : V → C) (tag : V → T) (fg : Free G)
    (cyc : ∀ a b c, H a b c → H b c a)
    (flip : ∀ a b c, H a b c → H b a c)
    (base : ∀ a b c, H a b c → color a ≠ color b → color a ≠ color c →
      color b ≠ color c → G (color a) (color b) (color c))
    (distinct : ∀ a b c, H a b c → tag a ≠ tag b)
    (unique : ∀ a b c d, color a = color b → H a b c → H a b d → tag c = tag d) :
    Free H := by
  intro a b c d abc abd acd bcd
  have rot : ∀ x y z, H x y z → H z x y :=
    fun x y z h => cyc _ _ _ (cyc x y z h)
  have ab : color a ≠ color b :=
    fun h => distinct _ _ _ (cyc _ _ _ bcd) (unique a b c d h abc abd)
  have ac : color a ≠ color c := by
    intro h
    have t := unique c a b d h.symm (rot _ _ _ abc) (by
      exact flip _ _ _ acd)
    exact distinct _ _ _ (cyc _ _ _ abd) t
  have ad : color a ≠ color d :=
    fun h => distinct _ _ _ (cyc _ _ _ abc)
      (unique d a b c h.symm (rot _ _ _ abd) (rot _ _ _ acd))
  have bc : color b ≠ color c :=
    fun h => distinct _ _ _ (rot _ _ _ abd)
      (unique b c d a h bcd (cyc _ _ _ abc))
  have bd : color b ≠ color d := by
    intro h
    exact distinct _ _ _ (flip _ _ _ acd)
      (unique d b c a h.symm (rot _ _ _ bcd) (flip _ _ _ (cyc _ _ _ abd)))
  have cd : color c ≠ color d :=
    fun h => distinct _ _ _ abc (unique c d a b h (cyc _ _ _ acd) (cyc _ _ _ bcd))
  exact fg _ _ _ _ (base _ _ _ abc ab ac bc) (base _ _ _ abd ab ad bd)
    (base _ _ _ acd ac ad cd) (base _ _ _ bcd bc bd cd)
theorem slopeUnique {a b u v i j : Nat} (h : a ≠ b)
    (s : u + b*i = v + a*i) (t : u + b*j = v + a*j) : i = j := by
  have f : ∀ x y : Nat, u + b*x = v + a*x → u + b*y = v + a*y → x ≤ y → x = y := by
    intro x y hx hy hxy
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
    rw [Nat.mul_add,Nat.mul_add] at hy
    by_cases hd : d = 0
    · omega
    · have he : b*d = a*d := by omega
      exact False.elim (h (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd) he.symm))
  exact (Nat.le_total i j).elim (f i j s t) (fun hji => (f j i t s hji).symm)
#print axioms liftFree
#print axioms slopeUnique
end Lift
