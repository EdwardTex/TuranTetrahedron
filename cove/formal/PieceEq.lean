import Projections
import Concrete

namespace Tide
open Fast Packet
noncomputable section
attribute [local irreducible] Fast.cfg0 Fast.cfg1 Fast.cfg2 Fast.cfg3 Fast.cfg4 Fast.cfg5 Fast.cfg6
attribute [local irreducible] Fast.matrix Fast.filters Fast.select Fast.alpha Fast.beta Packet.mask
set_option maxHeartbeats 700000

private theorem cash_eq (z : ℤ) : cash z = (z,0) := rfl
private theorem deb_eq (G : Seven) (z : ℤ) : deb G z = loss G z := rfl

private theorem arithmetic (a b c d e f x y z u v r : ℤ) :
    ((a+b+c+d+e+f) + r * ((40000000000000000 + x - y + z) - (u+v)),
      -((40000000000000000 + x - y + z) - (u+v))) =
    (a,0) + (b,0) + (c,0) + (d,0) + (e,0) + (f,0) +
      (-r*u,u) + (-r*v,v) + (40000000000000000 : ℕ) • (r*1, -(1:ℤ)) +
      (-r*(-x),-x) + (r*(-y),-(-y)) + (r*z,-z) := by
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
    <;> simp only [nsmul_eq_mul,Nat.cast_ofNat] <;> ring

open Slice
private def L (c0 c1 c2 c3 c4 c5 c6 : Config) (s : String) : Box (ℕ → ℤ × ℤ) :=
  let a := (tabulate 16 (alpha s)).get
  let b := (tabulate 1024 (beta s)).get
  let hits := (tabulate 1024 (select s)).get
  let flt := (tabulate 65536 (filters s)).get
  let g0 := (matrix c0).get
  let g1 := (matrix c1).get
  let g2 := (matrix c2).get
  let g3 := (matrix c3).get
  let g4 := (matrix c4).get
  let g5 := (matrix c5).get
  let g6 := (matrix c6).get
  ⟨fun m =>
    let e := read xyz m
    let t := read p5 m
    let x := read p7 m
    let y := read p11 m
    let z := read p12 m
    let gain : Int := 40000000000000000 + a t - a (read p13 m) + b (read p14 m)
    let loss := g6 x y + flt (hits x &&& hits y &&& hits z)
    let gram := g0 (read p0 m) e + g1 (read p1 m) (read p2 m) +
        g2 (read p3 m) (read p4 m) + g3 t (read p6 m) + g4 x (read p8 m) +
        g5 (read p9 m) (read p10 m)
    let net := gain - loss
    (gram + e * net, -net), 0⟩

private def R (c0 c1 c2 c3 c4 c5 c6 : Config) (s : String) : Score := fun G =>
  flex0 c0 G + flex1 c1 G + flex2 c2 G +
  flex3 c3 G + flex4 c4 G + flex5 c5 G + flex6 c6 G +
  loss G (filters s (select s (mask (extension G 0)) &&& select s (mask (extension G 1)) &&&
    select s (mask (extension G 2)))) +
  (40000000000000000 : ℕ) • Atom.edge.score G +
  (Atom.independent (fun g => -alpha s (mask g))).score G +
  (Atom.linear (fun g => -alpha s (mask (sample g ![4,0,1,2])))).score G +
  (Atom.linear (fun g => beta s (mask (sample g ![4,0,1,2,3])))).score G


private theorem LR (c0 c1 c2 c3 c4 c5 c6 : Config) (s : String) (m : ℕ) :
   (L c0 c1 c2 c3 c4 c5 c6 s).get m = R c0 c1 c2 c3 c4 c5 c6 s (decodeMask m) := by
  simp only [L, tabulate_eq,cut_xyz,cut_p0,cut_p1,cut_p2,cut_p3,cut_p4,cut_p5,
    cut_p6,cut_p7,cut_p8,cut_p9,cut_p10,cut_p11,cut_p12,cut_p13,cut_p14,xyz_face]
  simp only [R,flex0,flex1,flex2,flex3,flex4,flex5,flex6,view,cash_eq,deb_eq,
    Atom.score,reAlpha,reBeta,roots_mask]
  simp only [ext_0,ext_1,ext_2,gain,loss]
  exact arithmetic _ _ _ _ _ _ _ _ _ _ _ _

theorem fast_eq (s : String) (m : ℕ) : (Fast.make s).get m = orderedScore s (decodeMask m) :=
  LR (cfg0 s) (cfg1 s) (cfg2 s) (cfg3 s) (cfg4 s) (cfg5 s) (cfg6 s) s m

theorem piece_eq (m : ℕ) (_h : m < 2^35) : piece m = baseScore (decodeMask m) :=
  by unfold piece baseScore pieceBox; exact fast_eq scoreData m
#print axioms piece_eq
end
end Tide
