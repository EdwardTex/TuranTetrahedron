import Std
set_option maxHeartbeats 2000000

-- a,b,c indicate the three forward cyclic arcs. x,y,z are reverse arcs.
theorem wedge (a b c x y z : Nat) (g : Int)
    (ab : a+x ≤ 1) (bc : b+y ≤ 1) (ca : c+z ≤ 1)
    (nine : g ≤ ↑(a+b+c+x+y+z))
    (reg : g = ↑(a+b+c+x+y+z) →
        2*(a+z)+x+c = a+b+c+x+y+z ∧
        2*(b+x)+y+a = a+b+c+x+y+z ∧
        2*(c+y)+z+b = a+b+c+x+y+z) :
    g ≤ ↑((a+x)*(b+y)+(b+y)*(c+z)+(c+z)*(a+x)+x*c+y*a+z*b) := by
  have split : ∀ a b : Nat, a+b ≤ 1 → (a=0 ∧ b=0) ∨ (a=1 ∧ b=0) ∨ (a=0 ∧ b=1) := by
    intros
    omega
  rcases split a x ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases split b y bc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases split c z ca with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp at * <;> omega

#print axioms wedge
