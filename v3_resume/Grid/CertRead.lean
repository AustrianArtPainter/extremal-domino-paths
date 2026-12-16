import v3_resume.Grid.CertPack
import v3_resume.Grid.CertSym
import Lean

/-! An untrusted proof-term generator. It declares a sequence of
ordinary theorems and applies Cert.finish at the root. The exported
mathematics does not depend on this program. -/
set_option warningAsError true
namespace Grid.Narrow.Cert.Read
open Lean

private structure Row where
  bits : Nat
  price : Nat
  pf : Expr
  deriving Inhabited

private def lit (x : Nat) : Expr := mkRawNatLit x

private def yes : Expr := mkApp2 (mkConst `Eq.refl [Level.one]) (mkConst `Bool) (mkConst `Bool.true)

private def pack : Nat → Nat → Name
  | 2, 0 => ``pack2_0
  | 2, 1 => ``pack2_1
  | 2, 2 => ``pack2_2
  | 2, _ => ``pack2_3
  | _, 0 => ``pack4_0
  | _, 4 => ``pack4_4
  | _, 8 => ``pack4_8
  | _, _ => ``pack4_12

private def branch (M N w h code : Nat) (ids : Array Nat) (lines : Array Row) :
    Except String Row := do
  let n := if code < 4 then 2 else 4
  if ids.size != n then throw "wrong number of summands"
  let rev := code % 2 == 1
  let mut flag := 0
  let mut p := 0
  let mut zs := #[]
  let mut vs := #[lit M,lit N,lit w,lit h,mkConst (if rev then `Bool.true else `Bool.false)]
  let mut ps := #[yes]
  for i in [:n] do
    let id := ids[i]!
    let k := i/2+1
    let north := i%2 == 1
    if id == 0 then
      flag := flag + 2^i
      p := p ||| (if north then stopU w h k rev else stopE w h k rev)
      zs := zs.push (0 : Nat)
    else
      let some x := lines[id]? | throw "nonexistent or future line"
      vs := (vs.push (lit x.bits)).push (lit x.price)
      ps := ps.push x.pf
      p := p ||| move rev x.bits (if north then pos 0 k else pos k 0)
      zs := zs.push x.price
  if n == 4 && flag % 4 != 0 then throw "redundant quad with blocked first direction"
  let price :=
    if n == 2 then zs[0]!+zs[1]! else max (zs[0]!+zs[3]!) (zs[1]!+zs[2]!)
  return ⟨p, price, mkAppN (mkAppN (mkConst (pack n flag)) vs) ps⟩

private def cut (M N i j : Nat) (ids : Array Nat) (lines : Array Row) :
    Except String Row := do
  if ids.size != 4 then throw "a split needs four branches"
  let mut bits := 0
  let mut price := 0
  let mut vs := #[lit M,lit N,lit i,lit j]
  let mut ps := #[yes]
  for k in [:4] do
    let id := ids[k]!
    if id == 0 then throw "missing branch"
    let some x := lines[id]? | throw "nonexistent or future line"
    let z := pos (i + if k==1 then 1 else 0) (j + if k==0 then 1 else 0) + k%2
    bits := bits ||| erase x.bits z
    price := max price x.price
    vs := (vs.push (lit x.bits)).push (lit x.price)
    ps := ps.push x.pf
  return ⟨bits,price,mkAppN (mkAppN (mkConst ``Cert.split) vs) ps⟩

private def row (M N : Nat) (data : List Nat) (lines : Array Row) : Except String Row := do
  match data with
  | [0,w,h] => return ⟨0, smallCap w h, mkApp5 (mkConst ``cap) (lit M) (lit N) (lit w) (lit h) yes⟩
  | [1,w,0,i] => return ⟨bit (pos i 0),0,mkApp5 (mkConst ``axisE) (lit M) (lit N) (lit w) (lit i) yes⟩
  | [1,0,h,i] => return ⟨bit (pos 0 i+1),0,mkApp5 (mkConst ``axisU) (lit M) (lit N) (lit h) (lit i) yes⟩
  | [7,0,0,u,v] =>
    if M != N || u == 0 || v == 0 then throw "malformed square"
    let some a := lines[u]? | throw "missing top"
    let some c := lines[v]? | throw "missing bottom"
    let zero := mkApp2 (mkConst `Eq.refl [Level.one]) (mkConst `Nat) (lit 0)
    let pf := mkAppN (mkConst ``Cert.square)
      #[lit M, lit a.bits, lit a.price, lit c.bits, lit c.price, yes, a.pf, c.pf, zero]
    return ⟨0,max a.price c.price,pf⟩
  | 6::i::j::ids => cut M N i j ids.toArray lines
  | c::w::h::ids =>
    if c<2 || c>5 then throw "bad rule"
    branch M N w h c ids.toArray lines
  | _ => throw "malformed certificate"

open Lean.Elab Command

private def save (name : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| Lean.addDecl <| .thmDecl { name, levelParams := [], type, value }

private def compile (name : Name) (M N : Nat) (text : String) : CommandElabM Unit := do
  let mut lines : Array Row := #[default]
  for s in text.splitOn "\n" do
    if s.isEmpty then continue
    let some (op::i::j::args) := (s.splitOn " ").mapM String.toNat? |
      throwError "non-numeral or missing dimensions at line {lines.size}"
    if op ≥ 18 then throwError "unknown operation at line {lines.size}"
    let k := op%10
    let .ok x := row M N (k::i::j::args) lines |
      throwError "malformed proof at line {lines.size}"
    if op ≥ 10 then
      let aux := name.appendAfter ("_step" ++ toString lines.size)
      let w := if k < 6 then i else M
      let h := if k < 6 then j else N
      let ty := mkApp6 (mkConst ``Bound) (lit M) (lit N) (lit w) (lit h) (lit x.bits) (lit x.price)
      save aux ty x.pf
      lines := lines.push { x with pf := mkConst aux }
    else lines := lines.push x
  if lines.size < 2 then throwError "empty certificate"
  let last := lines.back!
  if last.bits != 0 then throwError "root has an undischarged condition"
  let pf := mkApp5 (mkConst ``finish) (lit M) (lit N) (lit last.price) yes last.pf
  save name (mkApp2 (mkConst ``Case) (lit M) (lit N)) pf

elab "grid_proof " name:ident m:num n:num data:str : command => do
  compile ((← getCurrNamespace) ++ name.getId) m.getNat n.getNat data.getString

end Grid.Narrow.Cert.Read
