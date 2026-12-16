import Std

namespace Edit

-- E marks vertices whose incident link edges are replaced.
-- W is an independent set of the old link.
def change (ex ey wx wy old : Bool) : Bool :=
  if ex then !ey && wy else if ey then wx else old

theorem triangle (ex ey ez wx wy wz xy xz yz : Bool)
    (hxy : ¬ (wx && wy && xy) = true)
    (hxz : ¬ (wx && wz && xz) = true)
    (hyz : ¬ (wy && wz && yz) = true)
    (a : change ex ey wx wy xy = true)
    (b : change ex ez wx wz xz = true)
    (c : change ey ez wy wz yz = true) :
    xy = true ∧ xz = true ∧ yz = true := by
  unfold change at *
  bv_decide

theorem independent (iij iik ijk : Bool)
    (h : ¬ (iij && iik && ijk && ijk) = true)
    (u : iij = true) (v : iik = true) : ijk = false := by
  bv_decide
end Edit

#print axioms Edit.triangle
#print axioms Edit.independent
