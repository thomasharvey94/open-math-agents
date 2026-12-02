"""Emit one concrete Lean witness from a stream of exact integer placements."""
import argparse
from itertools import permutations
from pathlib import Path
from even_strip import wrapping
from placements import decode, verify_layout
from strip import square


def cross(a, b):
    return (a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0])


def natlit(n):
    return str(n) if n >= 0 else f"({n})"


def frame_code(p):
    third = cross(p.across, p.up)
    rows = list(zip(p.across, p.up, third))
    axes = tuple(next(i for i,a in enumerate(row) if a) for row in rows)
    labels = list(permutations(range(3)))
    flip = sum(1 << i for i, row in enumerate(rows) if row[axes[i]] < 0)
    return (labels.index(axes), flip, *p.origin)


def emit(m, path):
    count = verify_layout(m, wrapping(m))
    tiles = list(wrapping(m))
    flat_at = {frozenset(t.cell): i for i,t in enumerate(tiles) if len(set(t.images))==4}
    perms = list(permutations(range(3)))
    expr = {(0,1,2):"Equiv.refl _"}
    while len(expr)<6:
        for p,s in list(expr.items()):
            for i,j in ((0,1),(0,2),(1,2)):
                q = tuple(j if x==i else i if x==j else x for x in p)
                expr.setdefault(q,f"({s}).trans (Equiv.swap ({i}:Fin 3) {j})")
    lines = [
        "namespace CubeStrip.Mesh"+str(m),
        "open OMA.S_mo_494950",
        "private structure Code where",
        "  kind : ExitEdge", "  order : Nat", "  signs : Nat",
        "  x : Int", "  y : Int", "  z : Int", "",
        "private def perms : Array (Equiv.Perm (Fin 3)) := #[",
        "  "+",\n  ".join(expr[p] for p in perms)+"]",
        "private def codes : Array Code := #[",
    ]
    values = []
    for tile in tiles:
        p = decode(tile)
        values.append("⟨."+p.kind+","+ ",".join(map(natlit,frame_code(p)))+"⟩")
    lines.append("  "+",\n  ".join(values)+"]")
    lines.extend([
        f"private def code (i : Fin {count}) : Code := codes[i.val]?.getD ⟨.opposite,0,0,0,0,0⟩",
        f"private def kind (i : Fin {count}) := (code i).kind",
        f"private def frame (i : Fin {count}) : GridFrame :=",
        "  let c := code i",
        "  ⟨perms[c.order]?.getD (Equiv.refl _),fun j => c.signs.testBit j.val,![c.x,c.y,c.z]⟩",
        "private def owners : Array Nat := #[",
    ])
    lookup = [flat_at[frozenset(square(a,b,i,j))]
              for a in range(3) for b in (0,m) for i in range(m) for j in range(m)]
    lines.append("  "+",".join(map(str,lookup))+"]")
    lines.append(f"""private def owner (a : Fin 3) (b : Bool) (i j : Fin {m}) : Fin {count} :=
  Fin.ofNat {count} ((owners[(((a.val*2+b.toNat)*{m}+i.val)*{m})+j.val]?).getD 0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 16000000 in
private theorem adjacent : ∀ i : Fin {count-1}, ∀ b : Bool,
    (frame i.castSucc).act (exitVertex (kind i.castSucc) b)=(frame i.succ).act (inputVertex b) := by decide

set_option maxRecDepth 60000 in
set_option maxHeartbeats 16000000 in
private theorem cells : ∀ (a : Fin 3) (b : Bool) (i j : Fin {m}),
    kind (owner a b i j)=.opposite ∧ ∀ c d : Bool, ∃ p q : Bool,
    (frame (owner a b i j)).act (faceVertex p q)=gridVertex {m} a b i j c d := by decide

/-- This exact rectangular sheet area is feasible for every positive count r. -/
theorem feasible_area (r : ℕ) (hr : 0 < r) : ({count}:ℝ)/({m}^2*r) ∈ feasible r := by
  apply feasible_from_layout (m:={m}) (n:={count}) (by decide) (by decide) kind frame _ _ hr
  · intro i j adj b
    have li := i.isLt
    have lj := j.isLt
    let k : Fin {count-1} := ⟨i.val,by omega⟩
    have hi : k.castSucc=i := Fin.ext rfl
    have hj : k.succ=j := Fin.ext (by change i.val+1=j.val;omega)
    simpa only [hi,hj] using adjacent k b
  · intro a b i j
    exact ⟨owner a b i j,cells a b i j⟩

end CubeStrip.Mesh{m}
""")
    path.write_text("\n".join(lines),encoding="utf-8")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mesh",type=int)
    parser.add_argument("out",type=Path)
    args=parser.parse_args()
    emit(args.mesh,args.out)

