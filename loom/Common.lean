import Types
namespace Loom
def cheap (i j : N) : Bool :=
    let k := loss i + loss j
    if k ≥ 7 then true else
    30 * cap (tag i &&& tag j) ≤ 100 + 13*k

def f (a b c : Fin 128) : Mask :=
  ⟨16384*a.val+128*b.val+c.val, by omega⟩
def g (a b : Fin 109) : N :=
  ⟨(109*a.val+b.val)%11877, by omega⟩
def Good (m : Mask) := legal m.val = true →
    count m.val ≤ 20 ∧ w0 m.val ≤ 5 ∧ w1 m.val ≤ 5 ∧
    w0 m.val + mix m.val ≤ 10 ∧ w1 m.val + mix m.val ≤ 10 ∧
    (gap m.val ≤ 6 → index m.val < 11877 ∧ tags[index m.val]! = m.val)
instance (m : Mask) : Decidable (Good m) := by unfold Good; infer_instance
def Pack (x : Fin 128) := ∀ b c : Fin 128, Good (f x b c) ∧
    ∀ s : V, (f x b c).val &&& pairs s = 0 → card s ≤ cap (f x b c).val
instance (x : Fin 128) : Decidable (Pack x) := by unfold Pack; infer_instance
def Match (i j : N) := (777 ≤ i.val ∨ 777 ≤ j.val) → cheap i j = true
instance (i j : N) : Decidable (Match i j) := by unfold Match; infer_instance
def Batch (x : Fin 109) := ∀ b c d : Fin 109, Match (g b x) (g c d)
instance (x : Fin 109) : Decidable (Batch x) := by unfold Batch; infer_instance
end Loom
