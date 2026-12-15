import GeneralizedFDF.Illustrations

/-! Run with `lake env lean --run Render.lean` from generalized-fdf/.
    The verification script regenerates the files in a temporary directory. -/
open GeneralizedFDF.Pictures

namespace Diagram
abbrev Pos := Int × Int
def name (i : Point) : String := #["A","B","C","D"][i.val]'i.isLt
def pt (p : Pos) : String := s!"{p.1},{p.2}"
def text (p : Pos) (size : Nat) (color title : String) : String :=
  s!"<text x='{p.1}' y='{p.2}' text-anchor='middle' fill='{color}' font-size='{size}'>{title}</text>\n"

def node (i : Point) (p : Pos) (dark : Bool) : String :=
  let c := if dark then "#f8fbff" else "#153450"
  let t := if dark then "#102c46" else "#ffffff"
  s!"<circle cx='{p.1}' cy='{p.2}' r='18' fill='{c}'/>" ++ text (p.1,p.2+7) 20 t (name i)

/-- Straight arrow with the tip just outside the label. -/
def edge (p q : Pos) (c : String) : String :=
  let dx := q.1-p.1
  let dy := q.2-p.2
  let d : Int := ((List.range 400).find? fun n => (dx*dx+dy*dy).toNat ≤ n*n).getD 1
  let atDist (u v : Int) : Pos :=
    (q.1 - (dx*u-dy*v)/d, q.2 - (dy*u+dx*v)/d)
  s!"<path d='M{pt p} L{pt (atDist 35 0)}' stroke='{c}' stroke-width='4'/>" ++
  s!"<polygon points='{pt (atDist 21 0)} {pt (atDist 38 8)} {pt (atDist 38 (-8))}' fill='{c}'/>\n"

def arrows (xs : List (Point × Pos)) (a : Arrows Point) (c : String) : String :=
  String.join <| xs.map fun (i,p) => String.join <| xs.map fun (j,q) =>
    if a i j then edge p q c else ""

def overview (mode : Nat) (a : Arrows Point) : String :=
  let ps : List (Point × Pos) := match mode with
    | 0 => [(0, (151,39)), (1,(151,146)), (2,(43,219)), (3,(259,219))]
    | 1 => [(0,(39,132)), (1,(151,39)), (2,(151,225)), (3,(263,132))]
    | _ => [(0,(68,49)), (1,(234,49)), (2,(234,215)), (3,(68,215))]
  let faces := String.join <| labels.map fun (i,j,k) =>
    let get (x : Point) := pt ((ps.lookup x).getD (0,0))
    let c := if k == 2 then "#248a9b" else if i == 0 then "#4ec7b5" else "#176f86"
    if ordinary i j k then
      s!"<polygon points='{get i} {get j} {get k}' fill='{c}' stroke='#b4f6e9' stroke-width='3'/>\n"
    else ""
  (if mode == 0 then faces else arrows ps a "#86edda") ++
    String.join (ps.map fun (i,p) => node i p true)

def tile (mode : Nat) (a : Arrows Point) (h : Table Point)
    (cx : Int) (i j k : Point) : String :=
  let ok := h i j k
  let c := if ok then "#087368" else "#b33d21"
  let bg := if ok then "#d1f3eb" else "#ffe3d6"
  let ps := [(i,(cx,42)),(j,(cx-59,149)),(k,(cx+59,149))]
  let verts := String.intercalate " " (ps.map fun (_,p) => pt p)
  let stroke := if mode != 0 then "" else if ok then s!"stroke='{c}'" else s!"stroke='{c}' stroke-dasharray='8 7'"
  let symbol := if ok then "M-7,0 L-2,5 L8,-6" else "M-6,-6 L6,6 M6,-6 L-6,6"
  s!"<polygon points='{verts}' fill='{bg}' {stroke} stroke-width='3'/>\n" ++
    (if mode == 0 then "" else arrows ps a c) ++
    String.join (ps.map fun (v,p) => node v p false) ++
    s!"<g transform='translate({cx-44} 215)'><circle r='15' fill='{c}'/><path d='{symbol}' stroke='white' fill='none' stroke-width='4' stroke-linecap='round' stroke-linejoin='round'/></g>" ++
    text (cx+20,224) 25 c (name i ++ name j ++ name k)

def draw (mode : Nat) (title : String) (a : Arrows Point) (h : Table Point) : String :=
  "<svg xmlns='http://www.w3.org/2000/svg' width='1080' height='264' viewBox='0 0 1080 264'>\n" ++
  s!"<title>{title}</title>\n" ++
  "<rect width='1080' height='264' rx='20' fill='#f1f6fa'/>\n" ++
  "<path d='M20 0 H302 V264 H20 Q0 264 0 244 V20 Q0 0 20 0' fill='#102c46'/>\n" ++
  "<g font-family='DejaVu Sans,Arial,sans-serif' font-weight='bold'>\n" ++
  overview mode a ++
  String.join (labels.zipIdx.map fun ((i,j,k),n) => tile mode a h (405+190*(n:Int)) i j k) ++
  "</g>\n</svg>\n"
end Diagram

def main (args : List String) : IO Unit := do
  let dest : System.FilePath := args.headD "figures"
  IO.FS.createDirAll dest
  IO.FS.writeFile (dest / "turan.svg") (Diagram.draw 0 "Turán" (fun _ _ => false) ordinary)
  IO.FS.writeFile (dest / "fdf.svg") (Diagram.draw 1 "Fon-der-Flaass" original (candidate original))
  IO.FS.writeFile (dest / "generalized.svg") (Diagram.draw 2 "Generalized FDF" square repaired)
