import Certificate
import Piece

/-! The fast table computes a sum of rank-one terms. These lemmas do not
depend on the external data or require rank or coefficient bounds. -/
namespace Tide
namespace Fast
theorem total_sum (f : ℕ → ℤ) (n : ℕ) (a : ℤ) :
    total f n a = a + ∑ i : Fin n, f i.val := by
  induction n generalizing a with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih,Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc,Fin.val_last]
    ring

theorem dot_sum (g : Features) (i j : ℕ) :
    dot g i j = ∑ k : Fin g.rank, feature g i k.val * feature g j k.val := by
  unfold dot
  rw [total_sum,zero_add]

theorem prepareRoot_eq (g : Features) (x y : ℕ) :
    (prepareRoot g).get x y = dot g (g.col x) (g.col y) := by
  simp only [prepareRoot]
  split
  · split
    · simp only [Vector.getElem_ofFn]
    · rename_i h
      simp only [dot_sum,feature,dif_neg h,mul_zero,Finset.sum_const_zero]
  · rename_i h
    simp only [dot_sum,feature,dif_neg h,zero_mul,Finset.sum_const_zero]

def coord (c : Config) (i : Fin c.radix) (k : Fin c.groups[i.val].rank) (x : ℕ) : ℤ :=
  if x % c.radix = i.val then
    let g := c.groups[i.val]
    feature g (g.col (x / c.radix)) k.val
  else 0

theorem matrix_gram (c : Config) (x y : ℕ) :
    (matrix c).get x y =
      ∑ i : Fin c.radix, ∑ k : Fin c.groups[i.val].rank, coord c i k x * coord c i k y := by
  simp only [matrix]
  split
  · rename_i h
    rw [Finset.sum_eq_single (⟨x%c.radix,h⟩ : Fin c.radix)]
    · simp only [Vector.getElem_ofFn,prepareRoot_eq,dot_sum,coord,ite_true]
      split
      · rename_i e
        simp only [if_pos e.symm]
      · rename_i e
        simp only [if_neg (Ne.symm e),mul_zero,Finset.sum_const_zero]
    · intro j _ hj
      have ne : x % c.radix ≠ j.val := fun e => hj (Fin.ext e.symm)
      simp only [coord,if_neg ne,zero_mul,Finset.sum_const_zero]
    · simp
  · rename_i h
    symm
    apply Finset.sum_eq_zero
    intro j _
    have ne : x % c.radix ≠ j.val := fun e => h (e.symm ▸ j.isLt)
    simp only [coord,if_neg ne,zero_mul,Finset.sum_const_zero]

theorem tabulate_eq {α : Type} (n : ℕ) (f : ℕ → α) (i : ℕ) :
    (tabulate n f).get i = f i := by
  simp only [tabulate]
  split
  · simp only [Vector.getElem_ofFn]
  · rfl

end Fast
open Fast
noncomputable section

theorem Score.Sound.add {a b : Score} (ha : a.Sound) (hb : b.Sound) :
    Score.Sound (fun G => a G + b G) := by
  intro V inst H h w hw
  simp only [map_add,avg_add]
  exact (ha _ H h w hw).add (hb _ H h w hw)

theorem matrix_sound (c : Config) (x y : Seven → ℕ) (A : Seven → ℤ →+ ℤ × ℤ)
    (h : ∀ f : ℕ → ℤ, Score.Sound (fun G => A G (f (x G) * f (y G)))) :
    Score.Sound (fun G => A G ((matrix c).get (x G) (y G))) := by
  have hh := Score.Sound.sum (s:=fun i G =>
    ∑ k : Fin c.groups[i.val].rank, A G (coord c i k (x G) * coord c i k (y G)))
    (fun i => Score.Sound.sum (s:=fun k G => A G (coord c i k (x G) * coord c i k (y G)))
      (fun k => h (coord c i k)))
  simpa only [matrix_gram,map_sum] using hh
end
end Tide
