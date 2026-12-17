import Orient
namespace Palette
noncomputable section
set_option maxHeartbeats 1500000
variable {U : Type}

-- Inside one type, choose the same seed on opposite edges of K4.
theorem mono (f : U → U → U → ℝ)
    (bit : ∀ x y z, f x y z = 0 ∨ f x y z = 1)
    (sym : ∀ x y z, f x y z = f y x z ∧ f x y z = f x z y)
    (ban : ∀ a b c d e g, f a b d + f a c e + f b c g + f d e g ≤ 3)
    (x y z : U) : f x y z = 0 := by
  rcases bit x y z with h|h
  · exact h
  · linarith only [h,ban x y z z y x,(sym x y z).2,(sym x y z).1,
      (sym y x z).2,(sym y z x).1]

-- First argument is the seed within the doubled type.
structure Side (U : Type) where
  f : U → U → U → ℝ
  g : U → U → U → ℝ
  bf : ∀ i x u, f i x u = 0 ∨ f i x u = 1
  bg : ∀ j x u, g j x u = 0 ∨ g j x u = 1
  sf : ∀ i x u, f i x u = f i u x
  sg : ∀ j x u, g j x u = g j u x
  square : ∀ i j x u y v, f i x u + f i y v + g j x y + g j u v ≤ 3

theorem axis (s : Side U) (i j x u : U) : One (s.f i x u) (s.g j x u) := by
  rcases s.bf i x u with h|h <;> rcases s.bg j x u with k|k
  · exact Or.inl ⟨h,k⟩
  · exact Or.inr (Or.inr ⟨h,k⟩)
  · exact Or.inr (Or.inl ⟨h,k⟩)
  · linarith only [h,k,s.square i j x u u x,s.sf i x u,s.sg j x u]

structure Table (U : Type) where
  ab : Side U
  bc : Side U
  ca : Side U
  t : U → U → U → ℝ
  top : ∀ x y z, t x y z ≤ 1
  atA : ∀ i x u y z w, ab.f i x u + ca.g i z w + t x y z + t u y w ≤ 3
  atB : ∀ j x u y v z, bc.f j y v + ab.g j x u + t x y z + t u v z ≤ 3
  atC : ∀ k x y v z w, ca.f k z w + bc.g k y v + t x y z + t x v w ≤ 3

def boxVal (m : Table U) (a b c : ℝ) (i j k x u y v z w : U) : ℝ :=
  val a b c (m.ab.f i x u) (m.ab.g j x u) (m.bc.f j y v) (m.bc.g k y v)
    (m.ca.f k z w) (m.ca.g i z w)
    ((m.t x y z + m.t u y w + m.t u v z + m.t x v w)/4)

theorem pointwise (m : Table U) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (i j k x u y v z w : U) : boxVal m a b c i j k x u y v z w ≤ cap a b c := by
  apply orient ha hb hc (axis _ _ _ _ _) (axis _ _ _ _ _) (axis _ _ _ _ _)
  · linarith only [m.top x y z, m.top u y w, m.top u v z, m.top x v w]
  · intro h l
    linarith only [h,l,m.atA i x u y z w,m.atA i x u v w z,m.ca.sg i z w]
  · intro h l
    linarith only [h,l,m.atB j x u y v z,m.atB j x u v y w,m.bc.sf j y v]
  · intro h l
    linarith only [h,l,m.atC k x y v z w,m.atC k u y v w z,m.ca.sf k z w]

end
end Palette
