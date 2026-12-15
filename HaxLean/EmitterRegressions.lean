/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public meta import HaxLean.PrettyPrint
public import HaxLean.PrettyPrint
public meta import HaxLean.PrettyPrintT
public import HaxLean.PrettyPrintT
public meta import HaxLean.ThreadMutations
public import HaxLean.ThreadMutations
public meta import HaxLean.SemanticsCF
public import HaxLean.SemanticsCF
public meta import HaxLean.Pipeline
public import HaxLean.Pipeline
public meta import HaxLean.Phase.WrapMatchArms
public import HaxLean.Phase.WrapMatchArms
public meta import HaxLean.CertifiedTExprs
public import HaxLean.CertifiedTExprs
public meta import HaxLean.MonadicEmit
public import HaxLean.MonadicEmit
public import HaxLean.RuntimeM

/-!
# Emitter regressions

Pins on the emitter's analyses and rendering: the accumulators the analysis
reports for loop body shapes whose state must be carried, the projection
paths of tuple destructuring chains, which follow the tuple's arity, and the
form and `denote'` of Rust's `?` operator after the match-arm wrap.
-/

@[expose] public section

namespace Hax.EmitterRegressions

/-- A rotation: no right-hand side names its own target, yet `h` and `g` are
    loop-carried because an earlier statement read them. `t` is written before
    it is read and is local. -/
def rotation : ImpExpr :=
  .seq (.letBind "t" (.var "h") (.var "t"))
    (.seq (.letBind "h" (.var "g") (.var "h"))
      (.letBind "g" (.var "f") (.var "g")))

#guard extractAccumulators rotation == ["h", "g"]

/-- A conditional subtract under a `while true`: the guard reads `r`, the branch
    rebinds it through a temporary and continues. -/
def condSubtract : ImpExpr :=
  .ifThenElse (.app "Ge" [(.app "cmp256" [(.var "r"), (.var "P")]), (.lit (ImpLit.int 0))])
    (.letBind "_tup" (.app "sub256" [(.var "r"), (.var "P")])
      (.letBind "s" (.proj (.var "_tup") 0)
        (.letBind "_" (.proj (.var "_tup") 1)
          (.seq (.seq (.letBind "r" (.var "s") (.var "r")) .unitVal) .unitVal))))
    (.seq (.cfBreak .unitVal) .unitVal)

#guard extractWhileAccumulators condSubtract == ["r"]

/-- A Rust block in statement position arrives as `let _ := <block>; ()`; a
    rebind of an outer name inside the block is loop-carried. -/
def statementBlock : ImpExpr :=
  .letBind "_" (.letBind "coeffs" (.app "from_elem" [(.lit (.int 0)), (.var "n")])
      (.seq (.seq (.letBind "result"
          (.app "array_update" [(.var "result"), (.var "col"), (.var "coeffs")])
          (.var "result")) .unitVal) .unitVal))
    .unitVal

#guard extractAccumulators statementBlock == ["result"]

/-- A name written before it is ever read is local, not loop-carried. -/
def freshLocal : ImpExpr :=
  .seq (.letBind "tmp" (.var "x") (.var "tmp"))
    (.letBind "y" (.app "f" [(.var "tmp")]) (.app "g" [(.var "y")]))

#guard !(extractAccumulators freshLocal).contains "tmp"

/-- A carry chain: `carry` is read by the first statement and rebound by the
    second, from the loop index. Its pre-loop value is live, and the rebind
    names the index, so no initializer is hoisted before the loop. -/
def carryShift : ImpExpr :=
  .seq (.letBind "result"
      (.app "array_update" [(.var "result"), (.var "i"),
        (.app "bitor" [(.app "shl" [(.app "index" [(.var "a"), (.var "i")]), (.lit (.int 1))]),
          (.var "carry")])])
      (.var "result"))
    (.letBind "carry"
      (.app "shr" [(.app "index" [(.var "a"), (.var "i")]), (.lit (.int 7))])
      (.var "carry"))

#guard extractAccumulators carryShift == ["result", "carry"]
#guard accInitOverrides ["result", "carry"] carryShift ["i"] == []

/-- A fresh assignment that names only the loop index is not hoisted either. -/
def indexInit : ImpExpr :=
  .seq (.letBind "x" (.app "index" [(.var "a"), (.var "i")]) (.var "x"))
    (.letBind "y" (.app "f" [(.var "x"), (.var "y")]) (.var "y"))

#guard accInitOverrides ["x", "y"] indexInit ["i"] == []

/-- A `forFoldReturn` body with a `continue` and a function return, and no
    loop-level `break`. -/
def returnOnly : ImpExpr :=
  .ifThenElse (.var "c") (.cfBreak (.cfBreak (.var "r")))
    (.cfContinue (.tuple [(.var "a"), (.var "b")]))

#guard !hasCfBreakContinue returnOnly
#guard hasCfBreakContinue (.seq returnOnly (.cfBreakContinue .unitVal))

-- hax's loop-state placeholder `0` under a struct type renders as `default`.
#guard toLean (.typeAscription (.lit (.int 0)) "Array (Int) × Int") == "(default : Array (Int) × Int)"
#guard !(toLean (.typeAscription (.lit (.int 0)) "Int")).startsWith "(default"

/-- The adapter's lowering of `let (a, _, c) = f(); ...` followed by a read of
    `c`: a destructuring chain over a three-component tuple, in statement
    position. -/
def tripleDestr : ImpExpr :=
  .seq
    (.letBind "_tup" (.app "f" [])
      (.letBind "a" (.proj (.var "_tup") 0)
        (.letBind "_" (.proj (.var "_tup") 1)
          (.letBind "c" (.proj (.var "_tup") 2) .unitVal))))
    (.var "c")

/-- The same chain over a pair. -/
def pairDestr : ImpExpr :=
  .seq
    (.letBind "_tup" (.app "f" [])
      (.letBind "a" (.proj (.var "_tup") 0)
        (.letBind "_" (.proj (.var "_tup") 1) .unitVal)))
    (.var "a")

-- Components of a right-nested triple are `.1`, `.2.1` and `.2.2`.
#guard toLean tripleDestr 1 ==
  "  let _tup := f\n  let a := _tup.1\n  let _ := _tup.2.1\n  let c := _tup.2.2\n  c"
#guard toLean pairDestr 1 == "  let _tup := f\n  let a := _tup.1\n  let _ := _tup.2\n  a"
-- A chain in tail position renders as a tuple pattern.
#guard toLean (.letBind "_tup" (.app "f" [])
    (.letBind "a" (.proj (.var "_tup") 0) (.letBind "b" (.proj (.var "_tup") 1)
      (.letBind "c" (.proj (.var "_tup") 2) (.var "c"))))) 1 ==
  "  let (a, b, c) := f\n  c"
-- A projection with no destructuring chain: component `0` renders, a later
-- component is refused. This is the untyped fallback, unchanged by the
-- typed `.proj` marker below: it only fires when the receiver's tuple
-- arity cannot be recovered from a `TExpr.ty` annotation.
#guard toLean (.proj (.var "t") 0) == "t.1"
#guard toLean (.proj (.var "t") 1) == "(hax_unsupported_tuple_projection t 1)"

/-! ## Typed tuple projection outside a destructuring chain

`markNamedProj` (`PrettyPrintT.lean`) rewrites a `TExpr.proj e i` node whose
receiver `e` carries a known tuple type into the same `::proj::<path>`
marker `markProjChainWith` emits for a destructuring chain, so a component
past `0` renders via the recovered arity instead of the untyped fallback's
refusal above. -/

/-- A pair-typed variable, projected at component `1` with no destructuring
    chain (e.g. `let s := t.1` after a call whose hax type is a 2-tuple, as
    in `let (was_square, s) = sqrt_ratio_m1(..)` when only `s` is used
    further down). -/
def pairProjTyped : TExpr :=
  .mk (.proj (.mk (.var "t") (.tuple [.unknown, .unknown])) 1) .unknown

#guard toLean (markNamedProj pairProjTyped).erase == "t.2"

/-- A triple-typed variable, projected at component `1`. -/
def tripleProjTyped1 : TExpr :=
  .mk (.proj (.mk (.var "t") (.tuple [.unknown, .unknown, .unknown])) 1) .unknown

/-- A triple-typed variable, projected at component `2`. -/
def tripleProjTyped2 : TExpr :=
  .mk (.proj (.mk (.var "t") (.tuple [.unknown, .unknown, .unknown])) 2) .unknown

#guard toLean (markNamedProj tripleProjTyped1).erase == "t.2.1"
#guard toLean (markNamedProj tripleProjTyped2).erase == "t.2.2"

/-- A nested projection: component `1` of a pair that is itself component
    `1` of a triple, i.e. `(t.2.1).2` — `markNamedProj` recurses into the
    receiver before checking its type, so the inner and outer projections
    are each rewritten from the tuple type at their own site. -/
def nestedProjTyped : TExpr :=
  let inner := .mk (.proj (.mk (.var "t") (.tuple [.unknown, .tuple [.unknown, .unknown], .unknown])) 1)
    (.tuple [.unknown, .unknown])
  .mk (.proj inner 1) .unknown

#guard toLean (markNamedProj nestedProjTyped).erase == "(t.2.1).2"

/-! ## `tDestructure`'s flat projections

`tDestructure` (`HaxLean/ThreadMutations.lean`) rebinds the variables of a
branch-mutation join from the tuple `_mtup` by the flat projections
`.proj _mtup i`, the receiver at the `n`-tuple type (`tAtTupleTy`). The
surface marker step `markNamedProj` prints each projection by the nested
path of its flat index (`PrettyPrint.projPath`). -/

/-- Two mutated variables: `_mtup = (h, block)`, `h` at index `0` and `block`
    at index `1`. -/
def destr2 : TExpr :=
  tDestructure ["h", "block"] (.mk (.var "_mtup") .unknown) (.mk (.var "cont") .unknown)

#guard toLean (markNamedProj destr2).erase 1 == "  let h := _mtup.1\n  let block := _mtup.2\n  cont"

/-- Three mutated variables: the second and third components print as the
    paths `.2.1` and `.2.2`. -/
def destr3 : TExpr :=
  tDestructure ["a", "b", "c"] (.mk (.var "_mtup") .unknown) (.mk (.var "cont") .unknown)

#guard toLean (markNamedProj destr3).erase 1 ==
  "  let a := _mtup.1\n  let b := _mtup.2.1\n  let c := _mtup.2.2\n  cont"

/-! ## `tDestructure` behind its own `_mtup` binding

`destr2`/`destr3` above destructure a free `_mtup`; the branch-mutation
rewrite (`ThreadMutations.tThreadMut`) always destructures a `_mtup` it
just bound to the joined branches' value (`ThreadMutations.lean`, the
`.letBind "_mtup" ifE (tDestructure m …)` construction). That extra
binding is what `extractTupleDestr` (`PrettyPrint.lean`) inspects to
decide whether the whole chain collapses to a tuple pattern
`let (a, b) := ifE`; the chain of `projPath` markers collapses at every
arity. -/

/-- Two components behind a `_mtup` binding collapse to a tuple pattern. -/
def destr2Wrapped : TExpr :=
  .mk (.letBind "_mtup" (.mk (.var "ifE") .unknown)
    (tDestructure ["h", "block"] (.mk (.var "_mtup") .unknown) (.mk (.var "cont") .unknown)))
    .unknown

#guard toLean (markNamedProj destr2Wrapped).erase 1 ==
  "  let (h, block) := ifE\n  cont"

/-- Three components behind a `_mtup` binding collapse to a tuple pattern. -/
def destr3Wrapped : TExpr :=
  .mk (.letBind "_mtup" (.mk (.var "ifE") .unknown)
    (tDestructure ["a", "b", "c"] (.mk (.var "_mtup") .unknown) (.mk (.var "cont") .unknown)))
    .unknown

#guard toLean (markNamedProj destr3Wrapped).erase 1 ==
  "  let (a, b, c) := ifE\n  cont"

/-! ## The `_mtup` join of the literal sunk into its branches

The literal step `sinkMutTuple` (`HaxLean/TPhase/SinkMutTuple.lean`) drops the
binding of `_mtup` and its destructuring, the branch tails `(x, y)` becoming
`unitVal`. -/

/-- `let _mtup := if c then (x := 1; (x, y)) else (x, y); let x := _mtup.0;
    let y := _mtup.1; (x, y)`. -/
def mtupJoin : ImpExpr :=
  .letBind "_mtup"
    (.ifThenElse (.var "c")
      (.letBind "x" (.lit (.int 1)) (.tuple [.var "x", .var "y"]))
      (.tuple [.var "x", .var "y"]))
    (.letBind "x" (.proj (.var "_mtup") 0) (.letBind "y" (.proj (.var "_mtup") 1)
      (.tuple [.var "x", .var "y"])))

#guard toLeanImpExpr (sinkMutTuple mtupJoin) ==
  "(.seq (.ifThenElse (.var \"c\") (.letBind \"x\" (.lit (ImpLit.int 1)) .unitVal) .unitVal) " ++
    "(.tuple [(.var \"x\"), (.var \"y\")]))"

/-! ## Erased newtype constructor calls

`struct Scalar(pub(crate) [u8; 32])` is an erased newtype: `buildNewtypeMap`
(`HaxAdapter.lean`) records it as `("Scalar", <inner type>)`, and the printer
turns that into the transparent alias `abbrev Scalar := Array (Int)` plus the
definitional unwrap `«Scalar.0» x := x` and the definitional constructor
`«Scalar.mk» x := x`. A constructor call `Scalar(bytes)` in a source body
(`from_bytes_secret(bytes) -> Self { Scalar(bytes) }`) is the identity on
`bytes`; without a definition its call head reads as an unknown function, and
lands in the generated `Deps` class. The constructor is named `«Scalar.mk»`
rather than `Scalar`, which the alias holds. -/

/-- `fn from_bytes_secret(bytes) -> Self { Scalar(bytes) }`, with the source
    constructor name at the call head. -/
def scalarCtorFn : TExpr :=
  .mk (.lam ["bytes"] (.mk (.app "Scalar" [.mk (.var "bytes") .unknown]) .unknown)) .unknown

/-- The newtype map of a crate whose one erased newtype is `Scalar([u8; 32])`. -/
def scalarNewtypes : HaxAdapter.NewtypeMap := [("Scalar", .array (.uint .w8) 32)]

-- The `Deps` class generated for a module whose only call is an erased
-- newtype constructor has no fields: the constructor is excluded from the
-- dependency computation (`newtypeCtorNames` in `generatePreambleTyped`).
#guard (generatePreambleTyped [("from_bytes_secret", scalarCtorFn)] "Test" []
    [] [] [] (newtypes := scalarNewtypes)).1 ==
  "\n/-- External dependencies for Test extraction (auto-generated). -/\nclass TestDeps where\n\n"

-- The newtype preamble emits three declarations under three distinct names:
-- the alias `Scalar`, the unwrap `«Scalar.0»` and the identity constructor
-- `«Scalar.mk»`. The call site in `from_bytes_secret`'s body carries the
-- constructor name in the surface rendering; the literals elide the
-- construction to its argument (`elideNewtype`).
#guard toLeanCertifiedFileTyped [("from_bytes_secret", scalarCtorFn)] "Test" [] [] []
    (newtypes := scalarNewtypes) ==
  "/-\n  Auto-generated by haxpipeT --emit-certified (typed extraction pipeline)\n  Surface code + ImpExpr and TExpr literals for agreement proofs.\n-/\nimport HaxLean.Runtime\nimport HaxLean.AST\nimport HaxLean.TExpr\nimport HaxLean.Semantics\nimport HaxLean.Secrecy\n\n"
  ++ moduleDocstring "Test" "" false 1 []
  ++ "\nset_option autoImplicit false\nset_option linter.unusedVariables false\nset_option maxRecDepth 2048\n\nnamespace Test\n\nopen Hax\n\n-- All emitted functions are `noncomputable`: extracted bodies may\n-- depend on Runtime axioms (sha256, bridgeCast, ...) which the Lean\n-- code generator rejects. Verification doesn't require execution.\nnoncomputable section\n\n/-- Newtype tuple-struct aliases: transparent type equalities\n    with definitional `.0` unwraps and definitional constructors. Inner\n    types may themselves be opaque (see the opaque types above). -/\nabbrev Scalar := Array (Int)\nnoncomputable def «Scalar.0» (x : Scalar) : Array (Int) := x\nnoncomputable def «Scalar.mk» (x : Array (Int)) : Scalar := x\n\n\n/-- External dependencies for Test extraction (auto-generated). -/\nclass TestDeps where\n\n\n/-- Type annotations shared by the `TExpr` literals. -/\nabbrev ty_0 : ImpType := .unknown\n\nmutual\n\ndef from_bytes_secret :=\n(fun bytes => «Scalar.mk» bytes)\n\nend\n\ndef from_bytes_secret_impExpr : ImpExpr :=\n  (.lam [\"bytes\"] (.var \"bytes\"))\n\ndef from_bytes_secret_texpr : TExpr :=\n  (.mk (.lam [\"bytes\"] (.mk (.var \"bytes\") ty_0)) ty_0)\n\nexample : from_bytes_secret_texpr.erase = from_bytes_secret_impExpr := rfl\n\nend  -- noncomputable section\n\nend Test\n"

/-- `const fn U8(x: u8) -> U8 { x }`, a function named like the alias `type U8 = u8`. -/
def u8CtorFn : TExpr :=
  .mk (.lam ["x"] (.mk (.var "x") .unknown)) .unknown

/-- The file printed for `u8CtorFn` beside the aliases `type U8 = u8` and `type U9 = u8`. -/
def u8AliasFile : String :=
  toLeanCertifiedFileTyped [("U8", u8CtorFn)] "Test" [] [] []
    (aliasMeta := [{ name := "U8", body := .uint .w8 }, { name := "U9", body := .uint .w8 }])

-- A `pub type` alias that a definition of the file names is declared under the
-- clash rename `U8_T`, so `U8` is declared once, by the definition; an alias no
-- definition names keeps its name.
#guard (u8AliasFile.splitOn "abbrev U8_T := ").length == 2
#guard (u8AliasFile.splitOn "abbrev U8 :=").length == 1
#guard (u8AliasFile.splitOn "abbrev U9 := ").length == 2
#guard (u8AliasFile.splitOn "\ndef U8 ").length == 2

/-! ## Operator methods on a type parameter

A generic type parameter is parsed as `.slice .int` (`Array (Int)` at the
surface). A trait method with an operator name called on it — `Mul::mul` of
`primeir_hax::Field` — is an external function, so it renders bare and enters
the `Deps` class; the same head on an integer or `Bool` operand is the runtime
builtin. The `ImpExpr` literal carries the untagged head in both cases. -/

/-- The adapter's type of an erased type parameter. -/
def typeParamTy : ImpType := .slice .int

/-- `a * b` on a type parameter. -/
def mulOnTypeParam : TExpr :=
  .mk (.app "mul" [.mk (.var "a") typeParamTy, .mk (.var "b") typeParamTy]) typeParamTy

/-- `a * b` on `u64`. -/
def mulOnU64 : TExpr :=
  .mk (.app "mul" [.mk (.var "a") (.uint .w64), .mk (.var "b") (.uint .w64)]) (.uint .w64)

/-- `a == b` on `bool`. -/
def eqOnBool : TExpr :=
  .mk (.app "eq" [.mk (.var "a") .bool, .mk (.var "b") .bool]) .bool

#guard toLean (markDepOperators mulOnTypeParam).erase == "mul a b"
#guard toLean (markDepOperators mulOnU64).erase == "Hax.mul a b"
#guard toLean (markDepOperators eqOnBool).erase == "Hax.beq a b"
#guard toLeanImpExpr (unmarkDepOperators (markDepOperators mulOnTypeParam).erase) ==
  "(.app \"mul\" [(.var \"a\"), (.var \"b\")])"

/-- `fn f(a: F, b: F) -> F { a * b }`, in the adapter's parameter encoding. -/
def mulFnTypeParam : TExpr :=
  .mk (.letBind "a" (.mk (.var "a") typeParamTy)
    (.mk (.letBind "b" (.mk (.var "b") typeParamTy) mulOnTypeParam) typeParamTy)) typeParamTy

/-- `fn f(a: u64, b: u64) -> u64 { a * b }`. -/
def mulFnU64 : TExpr :=
  .mk (.letBind "a" (.mk (.var "a") (.uint .w64))
    (.mk (.letBind "b" (.mk (.var "b") (.uint .w64)) mulOnU64) (.uint .w64))) (.uint .w64)

-- The type-parameter `mul` is a `Deps` field with the surface types of its
-- call site; the `u64` `mul` is a runtime builtin and the class is empty.
#guard (generatePreambleTyped [("f", markDepOperators mulFnTypeParam)] "Test" [] [] [] []).1 ==
  "\n/-- External dependencies for Test extraction (auto-generated from typed TExpr). -/\nclass TestDeps where\n  mul (a : Array (Int)) (b : Array (Int)) : Array (Int)\n\nexport TestDeps (mul)\n\nvariable [TestDeps]\n\n"
#guard (generatePreambleTyped [("f", markDepOperators mulFnU64)] "Test" [] [] [] []).1 ==
  "\n/-- External dependencies for Test extraction (auto-generated). -/\nclass TestDeps where\n\n"

-- The rendered definition and its literal, from the file printer.
#guard ((toLeanCertifiedFileTyped [("f", mulFnTypeParam)] "Test" [] [] []).splitOn
  "def f (a : Array (Int)) (b : Array (Int)) : Array (Int) :=\nmul a b\n\nend\n\ndef f_impExpr : ImpExpr :=\n  (.letBind \"a\" (.var \"a\") (.letBind \"b\" (.var \"b\") (.app \"mul\" [(.var \"a\"), (.var \"b\")])))\n").length == 2
#guard ((toLeanCertifiedFileTyped [("f", mulFnU64)] "Test" [] [] []).splitOn
  "def f (a : Int) (b : Int) :=\nHax.mul a b\n").length == 2

/-! ## Dependency-crate names the export also defines

A `DefId` is named by the last segment of its path, so a function of a
dependency crate and a function of the exported crate can claim one name.
`Hax.HaxAdapter.extractDefIdName` qualifies the dependency one with its parent
module, which keeps it out of the emitted definitions and so routes it to the
`Deps` class. These pins fix the rule on both sides: the qualification applies
to a dependency name the export defines, and to nothing else. -/

open Lean in
/-- A `DefId` path segment `{data: {<ns>: <name>}}`. -/
def defIdSeg (ns nm : String) : Json :=
  Json.mkObj [("data", Json.mkObj [(ns, Json.str nm)])]

open Lean in
/-- A `DefId` in `krate` with the given path segments. -/
def mkDefIdJson (krate : String) (segs : List Json) : Json :=
  Json.mkObj [("krate", Json.str krate), ("path", Json.arr segs.toArray)]

open Lean in
/-- A top-level `Fn` item of `krate`, in module `mod`, named `nm`. -/
def fnItemJson (krate mod nm : String) : Json :=
  Json.mkObj
    [("kind", Json.mkObj [("Fn", Json.mkObj [])]),
     ("def_id", mkDefIdJson krate [defIdSeg "TypeNs" mod, defIdSeg "ValueNs" nm])]

open Lean in
/-- An export of `ristretto255_hax` defining `scalar::scalar_add` and
    `group::point_add`. -/
def shadowExport : Json :=
  Json.arr #[fnItemJson "ristretto255_hax" "scalar" "scalar_add",
             fnItemJson "ristretto255_hax" "group" "point_add"]

#guard (Hax.HaxAdapter.localCrateOfExport shadowExport).krates == ["ristretto255_hax"]
#guard (Hax.HaxAdapter.localCrateOfExport shadowExport).fnNames.contains "scalar_add"
#guard Hax.HaxAdapter.shadowsLocalFn
  (Hax.HaxAdapter.localCrateOfExport shadowExport) "libcrux_specs_hax" "scalar_add"
#guard !Hax.HaxAdapter.shadowsLocalFn
  (Hax.HaxAdapter.localCrateOfExport shadowExport) "libcrux_specs_hax" "scalar_mul_mod_l"
#guard !Hax.HaxAdapter.shadowsLocalFn
  (Hax.HaxAdapter.localCrateOfExport shadowExport) "ristretto255_hax" "scalar_add"
#guard !Hax.HaxAdapter.shadowsLocalFn
  (Hax.HaxAdapter.localCrateOfExport shadowExport) "core" "scalar_add"

/-- `libcrux_specs_hax::edwards25519::scalar_add`, which `shadowExport` shadows. -/
def depScalarAdd : Lean.Json :=
  mkDefIdJson "libcrux_specs_hax"
    [defIdSeg "TypeNs" "edwards25519", defIdSeg "ValueNs" "scalar_add"]

/-- `libcrux_specs_hax::edwards25519::scalar_mul_mod_l`, which it does not. -/
def depScalarMul : Lean.Json :=
  mkDefIdJson "libcrux_specs_hax"
    [defIdSeg "TypeNs" "edwards25519", defIdSeg "ValueNs" "scalar_mul_mod_l"]

/-- `core::slice::len`, a runtime builtin whose bare name is the table key. -/
def coreSliceLen : Lean.Json :=
  mkDefIdJson "core" [defIdSeg "TypeNs" "slice", defIdSeg "ValueNs" "len"]

/-- The exporting crate's own `scalar::scalar_add`. -/
def localScalarAdd : Lean.Json :=
  mkDefIdJson "ristretto255_hax"
    [defIdSeg "TypeNs" "scalar", defIdSeg "ValueNs" "scalar_add"]

/-- An exporting crate that also defines `len`. -/
def shadowCrate : Hax.HaxAdapter.LocalCrate :=
  { krates := ["ristretto255_hax"], fnNames := ["scalar_add", "point_add", "len"] }

#guard Hax.HaxAdapter.extractDefIdName depScalarAdd [] shadowCrate == "edwards25519_scalar_add"
#guard Hax.HaxAdapter.extractDefIdName depScalarMul [] shadowCrate == "scalar_mul_mod_l"
#guard Hax.HaxAdapter.extractDefIdName localScalarAdd [] shadowCrate == "scalar_add"
#guard Hax.HaxAdapter.extractDefIdName coreSliceLen [] shadowCrate == "len"
#guard Hax.HaxAdapter.extractDefIdName depScalarAdd == "scalar_add"

/-! ## Items nested in `Mod` items

An export lists the items of a module both at the top level and inside the
module's `Mod` item, once per enclosing module. `Hax.HaxAdapter.flattenModItems`
lists each item once, in pre-order at its first occurrence, with every `Mod`
sub-item list emptied. These pins fix the order, the emptied lists, that the
flattening is idempotent and that the crate names read off the export agree
with those of the unflattened export. -/

open Lean in
/-- A `Fn` item of `krate` at the module path `mods`, named `nm`. -/
def nestedFnItem (krate : String) (mods : List String) (nm : String) : Json :=
  Json.mkObj
    [("kind", Json.mkObj [("Fn", Json.mkObj [])]),
     ("def_id", mkDefIdJson krate (mods.map (defIdSeg "TypeNs" ·) ++ [defIdSeg "ValueNs" nm]))]

open Lean in
/-- A `Mod` item of `krate` at the module path `mods` with sub-items `sub`. -/
def nestedModItem (krate : String) (mods : List String) (sub : Array Json) : Json :=
  Json.mkObj
    [("kind", Json.mkObj [("Mod", Json.arr #[Json.str (mods.getLastD ""), Json.arr sub])]),
     ("def_id", mkDefIdJson krate (mods.map (defIdSeg "TypeNs" ·)))]

/-- `outer::f_a` and `outer::inner::f_b`. -/
def nestedFnA : Lean.Json := nestedFnItem "nest_hax" ["outer"] "f_a"
def nestedFnB : Lean.Json := nestedFnItem "nest_hax" ["outer", "inner"] "f_b"
/-- The module `outer::inner`, holding `f_b`. -/
def nestedInner : Lean.Json := nestedModItem "nest_hax" ["outer", "inner"] #[nestedFnB]
/-- The module `outer`, holding `f_a` and `outer::inner`. -/
def nestedOuter : Lean.Json := nestedModItem "nest_hax" ["outer"] #[nestedFnA, nestedInner]

/-- An export in the layout `cargo hax json` writes: both modules and both
    functions at the top level, and each module's contents repeated in it. -/
def nestedModExport : Lean.Json :=
  Lean.Json.arr #[nestedOuter, nestedInner, nestedFnA, nestedFnB]

/-- The items of `nestedModExport` after `flattenModItems`. -/
def nestedModFlat : Array Lean.Json :=
  ((Hax.HaxAdapter.flattenModItems nestedModExport).getArr?.toOption).getD #[]

#guard nestedModFlat.map Hax.HaxAdapter.haxItemKey ==
  #[nestedOuter, nestedFnA, nestedInner, nestedFnB].map Hax.HaxAdapter.haxItemKey
#guard nestedModFlat.all fun it => (Hax.HaxAdapter.modSubItems it).isEmpty
#guard (Hax.HaxAdapter.modSubItems nestedOuter).size == 2
#guard (Hax.HaxAdapter.flattenModItems (Lean.Json.arr nestedModFlat)).compress ==
  (Lean.Json.arr nestedModFlat).compress
#guard
  let flat := (Hax.HaxAdapter.localCrateOfExport (Lean.Json.arr nestedModFlat)).fnNames
  let full := (Hax.HaxAdapter.localCrateOfExport nestedModExport).fnNames
  flat.length == 2 && flat.all full.contains && full.all flat.contains

/-! ## A trait `impl` resolved against a `Deps` field of one type

A trait `impl` the crate defines is emitted at the concrete self type, and its
method bodies reach the wrapped type through trait methods and associated
constants of a further `impl`, which stays opaque. Where the crate is also
generic over the trait, its generic functions use those same names at a type
parameter. The `Deps` class carries one field, hence one type, per name, so the
two readings have to print alike: they do when the wrapped type is transparent
at the surface, and they do not when it is a type the export does not define
and the emitter declares `opaque`.

`Hax.traitImplDepTypeConflicts` separates the two, over both the methods and
the associated constants. A non-empty answer is
`HaxAdapter.parseHaxFileWithTExpr`'s `resolveTraitImpls := false`, under which
the `impl` contributes no definition and all of its methods reach `Deps`. -/

/-- The wrapped type, an ADT the export does not define. -/
def wrappedTy : ImpType := .adt "Fe51" []

/-- `fn inv(self: W) -> W { W(self.0.inv()) }`, as the trait-`impl` resolution
    emits it: `inv` of the wrapped type, at that type. -/
def implInvDef : TExpr :=
  .mk (.letBind "self" (.mk (.var "self") wrappedTy)
    (.mk (.app "inv" [.mk (.var "self") wrappedTy]) wrappedTy)) wrappedTy

/-- `fn inv0<F: Field>(x: F) -> F { x.inv() }`: the same name at a type
    parameter. -/
def genericInvDef : TExpr :=
  .mk (.letBind "x" (.mk (.var "x") typeParamTy)
    (.mk (.app "inv" [.mk (.var "x") typeParamTy]) typeParamTy)) typeParamTy

/-- The two of them, as the adapter hands them to the preamble. -/
def wrapperDefs : List (String × TExpr) :=
  [("Field_inv", implInvDef), ("inv0", genericInvDef)]

/-- The struct lookup of an export that defines no struct of that name: the
    wrapped type is opaque and prints as its own name. -/
def opaqueInner : String → Option String := fun _ => none

/-- The struct lookup of an export whose wrapped type is a newtype over a limb
    array, which prints as the type parameter does. -/
def transparentInner : String → Option String :=
  fun n => if n == "Fe51" then some "Array Int" else none

#guard traitImplDepTypeConflicts wrapperDefs ["Field_inv"] opaqueInner == ["inv"]
#guard traitImplDepTypeConflicts wrapperDefs ["Field_inv"] transparentInner == []
-- Read with the `impl` opaque, the method body is not a definition and the one
-- remaining site fixes the field's type.
#guard traitImplDepTypeConflicts [("inv0", genericInvDef)] [] opaqueInner == []
-- A name the export defines is not a field of `Deps`.
#guard traitImplDepTypeConflicts (("inv", genericInvDef) :: wrapperDefs)
  ["Field_inv"] opaqueInner == []

/-- The `impl`'s associated constant, read at the concrete self type. -/
def implConstDef : TExpr :=
  .mk (.letBind "self" (.mk (.var "self") wrappedTy)
    (.mk (.var "Z") wrappedTy)) wrappedTy

/-- The same constant at a type parameter. -/
def genericConstDef : TExpr :=
  .mk (.letBind "x" (.mk (.var "x") typeParamTy)
    (.mk (.var "Z") typeParamTy)) typeParamTy

#guard traitImplDepTypeConflicts
  [("SqrtRatio_z", implConstDef), ("map_to_curve", genericConstDef)]
  ["SqrtRatio_z"] opaqueInner == ["Z"]
#guard traitImplDepTypeConflicts
  [("SqrtRatio_z", implConstDef), ("map_to_curve", genericConstDef)]
  ["SqrtRatio_z"] transparentInner == []

/-! ### The wrapped type of an emitted newtype alias

The newtype block is emitted from the crate's struct declarations, so
`abbrev <Name> := <Inner>` and the two definitional wrappers name the wrapped
type whichever definitions survive to the emit. When the wrapped type is opaque
and nothing else names it — which is what reading a crate with its trait
`impl`s opaque leaves behind, the `impl` method bodies having been the only
sites at the concrete type — the block of opaque types is still what gives the
alias a right-hand side. -/

/-- The emitted file of a crate that defines `inv0` and one newtype, where no
    body, signature or `Deps` field names the wrapped type. -/
def newtypeFile (inner : ImpType) : String :=
  toLeanCertifiedFileTyped [("inv0", genericInvDef)] "Test" [] []
    [("inv0", genericInvDef)] [("Fe51H2C", inner)]

#guard ((newtypeFile wrappedTy).splitOn "def Fe51 : Type := Fe51.impl.1\n").length == 2
#guard ((newtypeFile wrappedTy).splitOn "abbrev Fe51H2C := Fe51\n").length == 2
-- A wrapped type the surface prints structurally is declared by the alias
-- itself and takes no opaque type.
#guard ((newtypeFile (.array (.uint .w64) 5)).splitOn "opaque Fe51").length == 1
#guard ((newtypeFile (.array (.uint .w64) 5)).splitOn
  "abbrev Fe51H2C := Array (Int)\n").length == 2

/-! ### Module docstring and elaboration options of the emitted header

The generated file carries a module docstring in the `/-! ... -/` form with a
`## Main definitions` section, placed after the imports, and sets only the
recursion depth the nested literals need. The docstring is derived from the
emit: the crate, the `Deps` class and whether the definitions stand under its
`variable` binder, the number of extracted functions, and the types left
`opaque`. -/

/-- The emitted file of the erased-newtype crate above, whose `Deps` class has
    no fields. -/
def scalarCtorFile : String :=
  toLeanCertifiedFileTyped [("from_bytes_secret", scalarCtorFn)] "Test" [] [] []
    (newtypes := scalarNewtypes)

#guard ((newtypeFile wrappedTy).splitOn "\n/-!\n# `Test`: haxpipeT extraction\n").length == 2
#guard ((newtypeFile wrappedTy).splitOn "\n## Main definitions\n").length == 2
#guard ((scalarCtorFile.splitOn "\n## Main definitions\n")).length == 2

-- The header sets no heartbeat budget: every extraction elaborates inside the
-- 200000 default, and the recursion depth is the one option the nested
-- `ImpExpr`/`TExpr` literals need.
#guard ((newtypeFile wrappedTy).splitOn "maxHeartbeats").length == 1
#guard (scalarCtorFile.splitOn "maxHeartbeats").length == 1
#guard ((newtypeFile wrappedTy).splitOn "set_option maxRecDepth 2048\n").length == 2

-- The `mutual` block closes before the first `ImpExpr` literal, so each
-- literal is a separate command with its own heartbeat budget.
#guard (scalarCtorFile.splitOn "\nend\n\ndef from_bytes_secret_impExpr : ImpExpr").length == 2
#guard (((scalarCtorFile.splitOn "_texpr : TExpr").getD 1 "").splitOn "\nend\n").length == 1

-- The `Deps` class is named either way, and the parametricity claim follows the
-- `variable` binder: a class with fields carries one, an empty class does not.
#guard ((moduleDocstring "Test" "test-hax" true 3 []).splitOn
  "variable [TestDeps]").length == 2
#guard ((moduleDocstring "Test" "test-hax" false 3 []).splitOn
  "the class has no fields").length == 2
#guard (scalarCtorFile.splitOn "the class has no fields").length == 2

-- The opaque types of the emit are named, the crate is named when the caller
-- supplies one, and the function count agrees in number.
#guard ((newtypeFile wrappedTy).splitOn "instantiate: `Fe51`.").length == 2
#guard ((moduleDocstring "Test" "test-hax" true 3 []).splitOn "`test-hax`").length == 2
#guard ((moduleDocstring "Test" "" true 3 []).splitOn "extraction of the crate,").length == 2
#guard ((moduleDocstring "Test" "t-hax" true 1 []).splitOn
  "1 extracted function:").length == 2
#guard ((moduleDocstring "Test" "t-hax" true 2 []).splitOn
  "2 extracted functions:").length == 2

/-! ### Trait-to-class emission

`--emit-classes` (`Hax.ClassEmit`) renders each trait as a class, keeps a
generic function generic over its trait bounds, renders each trait `impl` as
an instance, and orders definitions and instances so that each instance stands
between the definitions it names and the ones that use it. The pins below run
on a synthetic trait `Ring` over a supertrait `Base`. -/

open ClassEmit in
/-- `trait Ring: Base { const ZERO: Self; fn add(self, rhs: Self) -> Self; }`
    in the export form of a hax `Trait` item, with its type parameter kept. -/
def ringTraitJson : Lean.Json :=
  let self : Lean.Json := Lean.Json.mkObj [("id", 1), ("value",
    Lean.Json.mkObj [("Param", Lean.Json.mkObj [("index", 0), ("name", "Self")])])]
  let base : Lean.Json := Lean.Json.mkObj [("kind", Lean.Json.mkObj [("value",
    Lean.Json.mkObj [("Trait", Lean.Json.mkObj [("trait_ref", Lean.Json.mkObj [("value",
      Lean.Json.mkObj [("def_id", Lean.Json.mkObj [("contents", Lean.Json.mkObj [("value",
        Lean.Json.mkObj [("krate", "k"), ("path", Lean.Json.arr #[Lean.Json.mkObj
          [("data", Lean.Json.mkObj [("TypeNs", "Base")])]])])])])])])])])])]
  let item (name : String) (kind : Lean.Json) : Lean.Json :=
    Lean.Json.mkObj [("ident", Lean.Json.arr #[name, .null]), ("kind", kind)]
  let zero := item "ZERO" (Lean.Json.mkObj [("Const", Lean.Json.arr #[self, .null])])
  let add := item "add" (Lean.Json.mkObj [("RequiredFn", Lean.Json.arr #[
    Lean.Json.mkObj [("decl", Lean.Json.mkObj [("inputs", Lean.Json.arr #[self, self]),
      ("output", Lean.Json.mkObj [("Return", self)])])],
    Lean.Json.arr #[Lean.Json.arr #["self", .null], Lean.Json.arr #["rhs", .null]]])])
  keepTypeParams (Lean.Json.arr #[Lean.Json.mkObj [
    ("kind", Lean.Json.mkObj [("Trait", Lean.Json.arr #["NotConst", "No", "Safe",
      Lean.Json.arr #["Ring", .null], Lean.Json.mkObj [], Lean.Json.arr #[base],
      Lean.Json.arr #[zero, add]])]),
    ("owner_id", Lean.Json.mkObj [("contents", Lean.Json.mkObj [("value",
      Lean.Json.mkObj [("krate", "k")])])])]])

/-- The plan for a crate generic over `Ring`: `Ring` and `Base` as classes, `add`
    exported, `f<F: Ring>` generic, a generic struct `P<F>`, and one `impl Ring
    for Fe`. -/
def ringHooks : ClassEmit.ClassHooks :=
  { traits := ClassEmit.orderTraits
      ({ name := "Base", krate := "k" } :: ClassEmit.parseTraitDefs ringTraitJson)
    exports := [("Ring", ["add"])]
    genericFns := [{ name := "f", typeParams := ["F"], bounds := [("Ring", "F")] }]
    genericStructs := [("P", ["F"])]
    instances := [{ trait := "Ring", selfTy := .adt "Fe" [],
                    fields := [("ZERO", "Ring_ZERO"), ("add", "Ring_add")] }] }

-- A type parameter is kept as a named type variable only in a rewritten export.
#guard match HaxAdapter.parseHaxType (Lean.Json.mkObj [("value",
    Lean.Json.mkObj [("Param", Lean.Json.mkObj [("index", 0), ("name", "F")])])]) with
  | .slice .int => true | _ => false
#guard match HaxAdapter.parseHaxType (ClassEmit.keepTypeParams (Lean.Json.mkObj [("value",
    Lean.Json.mkObj [("Param", Lean.Json.mkObj [("index", 0), ("name", "F")])])])) with
  | .typeVar "F" => true | _ => false

-- The trait definition is read with its supertrait, constant and method, and
-- follows its supertrait.
#guard ringHooks.traits.map (·.name) == ["Base", "Ring"]
#guard ((ringHooks.renderClasses (fun _ => none)).splitOn
  "class Ring (Self : Type) extends Base Self where\n  ZERO : Self\n  add (self : Self) (rhs : Self) : Self").length == 2
#guard ((ringHooks.renderClasses (fun _ => none)).splitOn "export Ring (add)").length == 2

open ClassEmit in
/-- `trait Poly: PartialEq { type NttForm: PartialEq; }` in the export form of a
    hax `Trait` item: a `core::cmp::PartialEq` supertrait and an associated type
    with a `PartialEq` bound. -/
def polyEqTraitJson : Lean.Json :=
  let partialEq : Lean.Json := Lean.Json.mkObj [("kind", Lean.Json.mkObj [("value",
    Lean.Json.mkObj [("Trait", Lean.Json.mkObj [("trait_ref", Lean.Json.mkObj [("value",
      Lean.Json.mkObj [("def_id", Lean.Json.mkObj [("contents", Lean.Json.mkObj [("value",
        Lean.Json.mkObj [("krate", "core"), ("path", Lean.Json.arr #[Lean.Json.mkObj
          [("data", Lean.Json.mkObj [("TypeNs", "PartialEq")])]])])])])])])])])])]
  let ntt := Lean.Json.mkObj [("ident", Lean.Json.arr #["NttForm", .null]),
    ("kind", Lean.Json.mkObj [("Type", Lean.Json.arr #[Lean.Json.arr #[partialEq], .null])])]
  keepTypeParams (Lean.Json.arr #[Lean.Json.mkObj [
    ("kind", Lean.Json.mkObj [("Trait", Lean.Json.arr #["NotConst", "No", "Safe",
      Lean.Json.arr #["Poly", .null], Lean.Json.mkObj [], Lean.Json.arr #[partialEq],
      Lean.Json.arr #[ntt]])]),
    ("owner_id", Lean.Json.mkObj [("contents", Lean.Json.mkObj [("value",
      Lean.Json.mkObj [("krate", "k")])])])]])

-- A `PartialEq` supertrait is a `BEq Self` instance field of the class, and a
-- `PartialEq` bound of an associated type a `BEq` instance field on that type,
-- each declared an instance.
#guard (((({ traits := ClassEmit.parseTraitDefs polyEqTraitJson } : ClassEmit.ClassHooks).renderClasses
  (fun _ => none)).splitOn
  "class Poly (Self : Type) where\n  [instBEq : BEq Self]\n  NttForm : Type\n  [instBEq_NttForm : BEq NttForm]\nattribute [instance_reducible, instance] Poly.instBEq\nattribute [instance_reducible, instance] Poly.instBEq_NttForm").length == 2)

/-- The `Alias` node of the projection `P::NttForm` of the trait `PolyRing` on
    the type parameter `P`. -/
def nttFormProjJson (param : String) : Lean.Json :=
  let defId (path : List String) : Lean.Json := Lean.Json.mkObj [("contents",
    Lean.Json.mkObj [("value", Lean.Json.mkObj [("krate", "k"), ("path",
      Lean.Json.arr (path.toArray.map fun s =>
        Lean.Json.mkObj [("data", Lean.Json.mkObj [("TypeNs", .str s)])]))])])]
  Lean.Json.mkObj [("kind", Lean.Json.mkObj [("Projection", Lean.Json.mkObj [
    ("impl_expr", Lean.Json.mkObj [("trait", Lean.Json.mkObj [("value", Lean.Json.mkObj [
      ("value", Lean.Json.mkObj [
        ("def_id", defId ["poly", "PolyRing"]),
        ("generic_args", Lean.Json.arr #[Lean.Json.mkObj [("Type", Lean.Json.mkObj [
          ("value", Lean.Json.mkObj [("Param", Lean.Json.mkObj [("index", 0),
            ("name", .str param)])])])]])])])])]),
    ("assoc_item", Lean.Json.mkObj [("def_id", defId ["poly", "PolyRing", "NttForm"])])])])]

-- A projection on `Self` is the class field; a projection on another type
-- parameter is the class field applied to it.
#guard ClassEmit.selfAssocName (nttFormProjJson "Self") == some "NttForm"
#guard ClassEmit.paramAssocType (nttFormProjJson "Self") == none
#guard ClassEmit.paramAssocType (nttFormProjJson "R") == some "(PolyRing.NttForm R)"
#guard match HaxAdapter.parseHaxType (ClassEmit.keepTypeParams (Lean.Json.mkObj
    [("value", Lean.Json.mkObj [("Alias", nttFormProjJson "R")])])) with
  | .typeVar "(PolyRing.NttForm R)" => true | _ => false

-- A trait that both the trait export and the crate export define is planned
-- and rendered once.
#guard (ClassEmit.plan ringTraitJson ringTraitJson).traits.map (·.name) == ["Ring"]
#guard (((ClassEmit.plan ringTraitJson ringTraitJson).renderClasses (fun _ => none)).splitOn
  "class Ring ").length == 2

open ClassEmit in
/-- `trait Declassify<T> { fn declassify(self) -> T; }` in the export form of a hax
    `Trait` item: a trait with a type parameter other than `Self`. -/
def declassifyTraitJson : Lean.Json :=
  let tParam : Lean.Json := Lean.Json.mkObj [("id", 2), ("value",
    Lean.Json.mkObj [("Param", Lean.Json.mkObj [("index", 1), ("name", "T")])])]
  let self : Lean.Json := Lean.Json.mkObj [("id", 1), ("value",
    Lean.Json.mkObj [("Param", Lean.Json.mkObj [("index", 0), ("name", "Self")])])]
  let generics := Lean.Json.mkObj [("params", Lean.Json.arr #[Lean.Json.mkObj [
    ("kind", Lean.Json.mkObj [("Type", Lean.Json.mkObj [])]),
    ("name", Lean.Json.mkObj [("Plain", Lean.Json.mkObj [("name", "T")])])]])]
  let decl := Lean.Json.mkObj [("ident", Lean.Json.arr #["declassify", .null]),
    ("kind", Lean.Json.mkObj [("RequiredFn", Lean.Json.arr #[
      Lean.Json.mkObj [("decl", Lean.Json.mkObj [("inputs", Lean.Json.arr #[self]),
        ("output", Lean.Json.mkObj [("Return", tParam)])])],
      Lean.Json.arr #[Lean.Json.arr #["self", .null]]])])]
  keepTypeParams (Lean.Json.arr #[Lean.Json.mkObj [
    ("kind", Lean.Json.mkObj [("Trait", Lean.Json.arr #["NotConst", "No", "Safe",
      Lean.Json.arr #["Declassify", .null], generics, Lean.Json.arr #[],
      Lean.Json.arr #[decl]])]),
    ("owner_id", Lean.Json.mkObj [("contents", Lean.Json.mkObj [("value",
      Lean.Json.mkObj [("krate", "k")])])])]])

/-- The plan of a crate with `trait Declassify<T>` and `impl Declassify<u8> for U8`. -/
def declassifyHooks : ClassEmit.ClassHooks :=
  { traits := ClassEmit.parseTraitDefs declassifyTraitJson
    instances := [{ trait := "Declassify", selfTy := .int, traitArgs := [.uint .w8],
                    fields := [("declassify", "Declassify_u8_declassify")] }] }

-- A type parameter of a trait is a parameter `(T : Type)` of its class after
-- `Self`, so a field whose type names it has no universe metavariable; an
-- instance applies the class to the trait's type arguments, and a bound
-- `K: Declassify<N>` of a generic function to its type arguments.
#guard declassifyHooks.traits.map (·.typeParams) == [["T"]]
#guard ((declassifyHooks.renderClasses (fun _ => none)).splitOn
  "class Declassify (Self : Type) (T : Type) where\n  declassify (self : Self) : T").length == 2
#guard declassifyHooks.renderInstance (fun _ => none) declassifyHooks.instances.head! ==
  "instance : Declassify Int Int where\n  declassify := Declassify_u8_declassify\n"
#guard ({ name := "f", typeParams := ["K", "N"], bounds := [("Declassify", "K")],
          boundArgs := [("Declassify", "K", [.typeVar "N"])] } : ClassEmit.GenericFn).binders ==
  "{K : Type} [Inhabited K] {N : Type} [Inhabited N] [Declassify K N]"

-- A generic struct renders at its type arguments; the default plan leaves the
-- lookup as it was.
#guard (ImpType.adt "P" [.typeVar "F"]).toLeanTypeStrSurface (ringHooks.wrapLookup opaqueInner)
  == "P_T F"
#guard (ImpType.adt "P" [.adt "Fe51" []]).toLeanTypeStrSurface
  (ringHooks.wrapLookup transparentInner) == "P_T (Array Int)"
#guard (ImpType.adt "P" [.typeVar "F"]).toLeanTypeStrSurface
  (({} : ClassEmit.ClassHooks).wrapLookup opaqueInner) == "P"

-- A generic function takes its type parameters and bounds as binders.
#guard ringHooks.addBinders "f" "def f (x : F) :=\nx\n"
  == "def f {F : Type} [Inhabited F] [Ring F] (x : F) :=\nx\n"
#guard ringHooks.addBinders "g" "def g (x : Int) :=\nx\n" == "def g (x : Int) :=\nx\n"

-- The instance names the `impl`'s definitions and fills its supertrait field by
-- instance resolution.
#guard ringHooks.renderInstance (fun _ => none) ringHooks.instances.head!
  == "instance : Ring Fe where\n  toBase := inferInstance\n  ZERO := Ring_ZERO\n  add := Ring_add\n"

-- The instance stands after the definitions it names and before the concrete
-- definition that calls the generic one; a cycle leaves the order to `mutual`.
#guard (ringHooks.orderBody (fun _ => none)
    [("user", "U", ["f"]), ("f", "F", ["add"]), ("Ring_add", "A", []),
     ("Ring_ZERO", "Z", [])]).map (·.map (·.take 1 |>.toString))
  == some ["F", "A", "Z", "i", "U"]
#guard (ringHooks.orderBody (fun _ => none)
    [("a", "A", ["b"]), ("b", "B", ["a"])]).isNone

/-- The typed literal of `fn demo<R: PolyRing>(a_hat: R::NttForm, s: R) -> R::NttForm`
    with its parameters bound to themselves, as the adapter reads it from an export
    rewritten by `keepTypeParams`. -/
def projParamDef : TExpr :=
  let nttTy : ImpType := .typeVar "(PolyRing.NttForm R)"
  .mk (.letBind "a_hat" (.mk (.var "a_hat") nttTy)
    (.mk (.letBind "s" (.mk (.var "s") (.typeVar "R")) (.mk (.var "a_hat") nttTy)) nttTy)) nttTy

-- A parameter typed by a type parameter or by an associated type of one is
-- annotated in the surface signature, the associated type as the class field
-- applied to the parameter.
#guard (toLeanDefTyped "demo" projParamDef projParamDef.erase).startsWith
  "def demo (a_hat : (PolyRing.NttForm R)) (s : R) :=\n"

/-- A read of the associated constant `Field::ZERO` whose `in_trait.impl` atom has
    the kind `atom`, as the `contents` of a hax expression node. -/
def assocConstReadJson (atom : String) : Lean.Json :=
  let seg (k v : String) : Lean.Json := Lean.Json.mkObj [("data", Lean.Json.mkObj [(k, .str v)])]
  Lean.Json.mkObj [("contents", Lean.Json.mkObj [("NamedConst", Lean.Json.mkObj [
    ("item", Lean.Json.mkObj [("value", Lean.Json.mkObj [
      ("def_id", Lean.Json.mkObj [("contents", Lean.Json.mkObj [("value", Lean.Json.mkObj [
        ("krate", "k"), ("path", Lean.Json.arr #[seg "TypeNs" "Field", seg "ValueNs" "ZERO"]),
        ("kind", "AssocConst")])])]),
      ("in_trait", Lean.Json.mkObj [("impl", Lean.Json.mkObj [(atom, Lean.Json.mkObj [])])])])])])])]

-- In the class mode a read of an associated constant through a trait bound is a
-- nullary call of the class constant; the default mode reads it as a variable, and
-- a read through a `Concrete` atom stays a variable in both modes.
#guard match HaxAdapter.parseHaxTExpr (assocConstReadJson "LocalBound")
    { localBoundConstCalls := true } with
  | .ok (.mk (.app "ZERO" []) _) => true | _ => false
#guard match HaxAdapter.parseHaxTExpr (assocConstReadJson "LocalBound") with
  | .ok (.mk (.var "ZERO") _) => true | _ => false
#guard match HaxAdapter.parseHaxTExpr (assocConstReadJson "Concrete")
    { localBoundConstCalls := true } with
  | .ok (.mk (.var "ZERO") _) => true | _ => false

/-- A read of `F::ZERO` through the bound `F: Field`, whose `in_trait` carries the
    trait reference with the type variable `F` as its self argument. -/
def boundConstReadJson : Lean.Json :=
  let seg (k v : String) : Lean.Json := Lean.Json.mkObj [("data", Lean.Json.mkObj [(k, .str v)])]
  let traitRef := Lean.Json.mkObj [("value", Lean.Json.mkObj [("value", Lean.Json.mkObj [
    ("def_id", Lean.Json.mkObj [("contents", Lean.Json.mkObj [("value", Lean.Json.mkObj [
      ("krate", "k"), ("path", Lean.Json.arr #[seg "TypeNs" "Field"]), ("kind", "Trait")])])]),
    ("generic_args", Lean.Json.arr #[Lean.Json.mkObj [("Type", Lean.Json.mkObj [
      ("value", Lean.Json.mkObj [("TypeVar", "F")])])]])])])]
  Lean.Json.mkObj [("contents", Lean.Json.mkObj [("NamedConst", Lean.Json.mkObj [
    ("item", Lean.Json.mkObj [("value", Lean.Json.mkObj [
      ("def_id", Lean.Json.mkObj [("contents", Lean.Json.mkObj [("value", Lean.Json.mkObj [
        ("krate", "k"), ("path", Lean.Json.arr #[seg "TypeNs" "Field", seg "ValueNs" "ZERO"]),
        ("kind", "AssocConst")])])]),
      ("in_trait", Lean.Json.mkObj [("trait", traitRef),
        ("impl", Lean.Json.mkObj [("LocalBound", Lean.Json.mkObj [])])])])])])])]

-- In the class mode such a read is the class item at the bound's type.
#guard match HaxAdapter.parseHaxTExpr boundConstReadJson { localBoundConstCalls := true } with
  | .ok (.mk (.app f []) _) => f == HaxAdapter.classItemHead "Field" "ZERO" "F" | _ => false

/-- `fun a => add a F::ZERO` over a type parameter `F`, with its parameter bound
    to itself. -/
def classItemReadDef : TExpr :=
  let fTy : ImpType := .typeVar "F"
  .mk (.letBind "a" (.mk (.var "a") fTy)
    (.mk (.app "add" [.mk (.var "a") fTy,
      .mk (.app (HaxAdapter.classItemHead "Field" "ZERO" "F") []) fTy]) fTy)) fTy

-- The surface text names the class item qualified at its type, and no
-- `clsitem` marker reaches it.
#guard ((toLeanDefTyped "f" classItemReadDef classItemReadDef.erase).splitOn
  "(Field.ZERO (Self := F))").length == 2
#guard ((toLeanDefTyped "f" classItemReadDef classItemReadDef.erase).splitOn "clsitem").length == 1
#guard ((toLean (.app (HaxAdapter.classItemHead "PolyRing" "N" "R") [])).splitOn "clsitem").length == 1

/-! ## A static trait method called through a trait bound

`trait KdfDeps { fn mac(key: &[u8], msg: &[u8]) -> Vec<u8>; }` and
`fn kdf<D: KdfDeps>(ck: &[u8]) -> Vec<u8> { D::mac(ck, ck) }`. The class field
`mac` does not mention `Self`, so its projection takes `Self` explicitly and the
call names it, `(KdfDeps.mac (Self := D)) ck ck`. -/

/-- The class of `trait KdfDeps`, as `ClassHooks.renderClasses` prints it. -/
class KdfDeps (Self : Type) where
  /-- The associated function `mac`, without a `self` receiver. -/
  mac (key : Array Int) (msg : Array Int) : Array Int

/-- The definition of `kdf` as the class mode prints it, with the call of the
    static method `mac` at the self type `D`. -/
def kdfStaticCall {D : Type} [Inhabited D] [KdfDeps D] (ck : Array Int) : Array Int :=
  (KdfDeps.mac (Self := D)) ck ck

/-- The plan for `KdfDeps` and `kdf`: `kdf` reads `mac` through its bound at `D`. -/
def kdfHooks : ClassEmit.ClassHooks :=
  { traits := [
      { name := "KdfDeps", krate := "k",
        methods := [("mac", [("key", .slice .int), ("msg", .slice .int)], .slice .int)] },
      { name := "Ring2", krate := "k",
        methods := [("add", [("self", .typeVar "Self")], .typeVar "Self")] }]
    exports := [("KdfDeps", ["mac"]), ("Ring2", ["add"])]
    genericFns := [
      { name := "kdf", typeParams := ["D"], bounds := [("KdfDeps", "D")],
        boundItems := [("KdfDeps", "mac", some "D"), ("Ring2", "add", some "D")] },
      { name := "kdf2", typeParams := ["D", "E"], bounds := [("KdfDeps", "D")],
        boundItems := [("KdfDeps", "mac", some "D"), ("KdfDeps", "mac", some "E")] }] }

-- `mac` is static and `add` takes `self`; only the call of `mac` gets a class head,
-- and a call at two self types is refused.
#guard kdfHooks.isStaticMethod "KdfDeps" "mac" && !kdfHooks.isStaticMethod "Ring2" "add"
#guard match kdfHooks.staticCallHeads "kdf" with
  | .ok hs => hs == [("mac", HaxAdapter.classItemHead "KdfDeps" "mac" "D")] | .error _ => false
#guard match kdfHooks.staticCallHeads "kdf2" with
  | .ok _ => false | .error _ => true
#guard kdfHooks.staticCallRefusals.map (·.1) == ["kdf2"]
#guard ((toLean (.app (HaxAdapter.classItemHead "KdfDeps" "mac" "D")
  [.var "ck", .var "ck"])).splitOn "(KdfDeps.mac (Self := D)) ck ck").length == 2

/-- The callee `ItemRef` of `D::mac` in `kdf`, as `keepTypeParams` leaves it: an
    `in_trait` whose `LocalBound` atom has the trait reference `KdfDeps<D>`. -/
def kdfMacItemRefJson : Lean.Json :=
  let seg (k v : String) : Lean.Json :=
    Lean.Json.mkObj [("data", Lean.Json.mkObj [(k, .str v)])]
  let defId (path : Array Lean.Json) : Lean.Json := Lean.Json.mkObj [("contents",
    Lean.Json.mkObj [("value", Lean.Json.mkObj [("krate", "k"), ("path", Lean.Json.arr path)])])]
  Lean.Json.mkObj [("def_id", defId #[seg "TypeNs" "KdfDeps", seg "ValueNs" "mac"]),
    ("in_trait", Lean.Json.mkObj [
      ("trait", Lean.Json.mkObj [("value", Lean.Json.mkObj [("value", Lean.Json.mkObj [
        ("def_id", defId #[seg "TypeNs" "KdfDeps"]),
        ("generic_args", Lean.Json.arr #[Lean.Json.mkObj [("Type", Lean.Json.mkObj [
          ("value", Lean.Json.mkObj [("TypeVar", "D")])])]])])])]),
      ("impl", Lean.Json.mkObj [("LocalBound", Lean.Json.mkObj [])])])]

-- The self type of the call is the first generic argument of the trait reference.
#guard (ClassEmit.localBoundSelfItems kdfMacItemRefJson).toList ==
  [("KdfDeps", "mac", some "D")]

/-! ## A generic function whose type parameter occurs only in its bound

`fn kdf_rk<D: KdfDeps>(rk: &[u8]) -> Vec<u8>` called as `kdf_rk::<D>(sk)`. No
parameter or result type of `kdf_rk` mentions `D`, so the call names it,
`(kdf_rk (D := D)) sk`; a type parameter that the signature mentions stays
implicit. -/

/-- A generic function whose type parameter occurs only in its class bound. -/
def kdfRkDemo {D : Type} [Inhabited D] [KdfDeps D] (rk : Array Int) : Array Int :=
  (KdfDeps.mac (Self := D)) rk rk

/-- A caller of `kdfRkDemo` naming its type argument, as the class mode prints it. -/
def kdfRkCaller {D : Type} [Inhabited D] [KdfDeps D] (sk : Array Int) : Array Int :=
  (kdfRkDemo (D := D)) sk

/-- The plan of `kdfHooks` with the generic functions `kdf_rk<D>` and `poly<F>`,
    called from `init` at `D` and from `twice` at `D` and at `E`. -/
def rkHooks : ClassEmit.ClassHooks :=
  { kdfHooks with
    genericFns := kdfHooks.genericFns ++ [
      { name := "kdf_rk", typeParams := ["D"], bounds := [("KdfDeps", "D")] },
      { name := "poly", typeParams := ["F"], bounds := [] }]
    typeArgCalls := [
      ("init", [("kdf_rk", [.typeVar "D"]), ("poly", [.typeVar "D"])]),
      ("twice", [("kdf_rk", [.typeVar "D"]), ("kdf_rk", [.typeVar "E"])])] }

/-- The type variables of the signatures of `kdf_rk` (none) and `poly` (`F`). -/
def rkSigVars (g : String) : List String := if g == "poly" then ["F"] else []

-- Only the type parameter the signature leaves out is named; a callee called at
-- two lists of type arguments is refused.
#guard match rkHooks.typeArgCallHeads (fun _ => none) rkSigVars "init" with
  | .ok hs => hs == [("kdf_rk", typeArgsHead "kdf_rk" [("D", "D")])] | .error _ => false
#guard match rkHooks.typeArgCallHeads (fun _ => none) rkSigVars "twice" with
  | .ok _ => false | .error _ => true
#guard (rkHooks.typeArgCallRefusals rkSigVars).map (·.1) == ["twice"]
#guard ((toLean (.app (typeArgsHead "kdf_rk" [("D", "D")]) [.var "sk"])).splitOn
  "(kdf_rk (D := D)) sk").length == 2

-- The signature's type variables are read off the typed literal.
#guard sigTypeVars [("g", .mk (.letBind "x" (.mk (.var "x") (.typeVar "F"))
  (.mk (.var "x") (.slice .int))) (.slice .int))] "g" == ["F"]

/-- The callee `ItemRef` of `kdf_rk::<D>`, as `keepTypeParams` leaves it. -/
def kdfRkItemRefJson : Lean.Json :=
  Lean.Json.mkObj [
    ("def_id", Lean.Json.mkObj [("contents", Lean.Json.mkObj [("value", Lean.Json.mkObj [
      ("krate", "k"), ("path", Lean.Json.arr #[Lean.Json.mkObj [("data",
        Lean.Json.mkObj [("ValueNs", "kdf_rk")])]])])])]),
    ("generic_args", Lean.Json.arr #[Lean.Json.mkObj [("Type", Lean.Json.mkObj [
      ("value", Lean.Json.mkObj [("TypeVar", "D")])])]]),
    ("in_trait", .null)]

#guard (ClassEmit.typeArgCallsOf kdfRkItemRefJson).toList == [("kdf_rk", [.typeVar "D"])]

/-! ## A generic `impl` method whose type parameter occurs only in its bound

`impl Sess { fn open<D: KdfDeps>(s: &[u8]) -> Vec<u8> }` called as
`Sess::open::<D>(s)` from a function generic over `D`. The adapter names the
method `Sess_open`; no parameter or result type mentions `D`, so the call names
it, `(Sess_open (D := D)) s`. A method of a trait `impl` resolved at a `Concrete`
reference takes the `impl`'s type arguments followed by the method's own. -/

/-- The method `open` of `impl Sess`, generic in `D` through its class bound only. -/
def Sess_open {D : Type} [Inhabited D] [KdfDeps D] (s : Array Int) : Array Int :=
  (KdfDeps.mac (Self := D)) s s

/-- A generic caller of `Sess::open::<D>`, as the class mode prints it. -/
def sessOpenCaller {D : Type} [Inhabited D] [KdfDeps D] (s : Array Int) : Array Int :=
  (Sess_open (D := D)) s

/-- The type argument `TypeVar v` of a hax `generic_args` list. -/
def typeVarArgJson (v : String) : Lean.Json :=
  Lean.Json.mkObj [("Type", Lean.Json.mkObj [("value", Lean.Json.mkObj [("TypeVar", v)])])]

/-- The `ItemRef` of the method `m` of the `impl` block with interning id `implId`
    at the type arguments `D`, with the `in_trait` field `inTrait`. -/
def implMethodRefJson (implId : Nat) (m : String) (inTrait : Lean.Json) : Lean.Json :=
  Lean.Json.mkObj [
    ("def_id", Lean.Json.mkObj [("contents", Lean.Json.mkObj [("value", Lean.Json.mkObj [
      ("krate", "k"),
      ("path", Lean.Json.arr #[Lean.Json.mkObj [("data", "Impl")],
        Lean.Json.mkObj [("data", Lean.Json.mkObj [("ValueNs", m)])]]),
      ("parent", Lean.Json.mkObj [("contents", Lean.Json.mkObj [("id", implId),
        ("value", Lean.Json.mkObj [("krate", "k"),
          ("kind", Lean.Json.mkObj [("Impl", Lean.Json.mkObj [("of_trait", false)])]),
          ("parent", .null)])])])])])]),
    ("generic_args", Lean.Json.arr #[typeVarArgJson "D"]),
    ("in_trait", inTrait)]

/-- The parse context with the inherent `impl Sess` (id 7) and the trait `impl`
    (id 9) whose method `m` the adapter names `Tr_m`. -/
def sessImplMap : HaxAdapter.ImplSelfTypeMap :=
  { impls := [(7, "Sess")], traitImplMethods := [(9, "m", "Tr_m")] }

-- The inherent method is named by its definition; without the map, by its leaf.
#guard (ClassEmit.typeArgCallsOf (implMethodRefJson 7 "open" .null) #[] sessImplMap).toList
  == [("Sess_open", [.typeVar "D"])]
#guard (ClassEmit.typeArgCallsOf (implMethodRefJson 7 "open" .null)).toList
  == [("open", [.typeVar "D"])]
-- A trait method at a `Concrete` `impl` of the crate: the `impl`'s argument `E`,
-- then the method's own `D`.
#guard (ClassEmit.typeArgCallsOf (implMethodRefJson 8 "m" (Lean.Json.mkObj [("impl",
    Lean.Json.mkObj [("Concrete", Lean.Json.mkObj [("value", Lean.Json.mkObj [
      ("def_id", Lean.Json.mkObj [("contents", Lean.Json.mkObj [("id", 9)])]),
      ("generic_args", Lean.Json.arr #[typeVarArgJson "E"])])])])]))
    #[] sessImplMap).toList
  == [("Tr_m", [.typeVar "E", .typeVar "D"])]

/-- The plan of `kdfHooks` with the generic method `Sess_open<D>`, called from
    `caller` at `D`. -/
def sessHooks : ClassEmit.ClassHooks :=
  { kdfHooks with
    genericFns := kdfHooks.genericFns ++ [
      { name := "Sess_open", typeParams := ["D"], bounds := [("KdfDeps", "D")] }]
    typeArgCalls := [("caller", [("Sess_open", [.typeVar "D"])])] }

#guard match sessHooks.typeArgCallHeads (fun _ => none) (fun _ => []) "caller" with
  | .ok hs => hs == [("Sess_open", typeArgsHead "Sess_open" [("D", "D")])] | .error _ => false
#guard ((toLean (.app (typeArgsHead "Sess_open" [("D", "D")]) [.var "s"])).splitOn
  "(Sess_open (D := D)) s").length == 2

/-! ## A Rust parameter named by a Lean keyword -/

#guard sanitizeName "until" == "«until»" && sanitizeName "from" == "«from»"

/-- A binder named `until`, escaped as `sanitizeName` prints it. -/
def untilBinderDemo («until» : Int) : Int := «until»

/-! ## A trait method with a `&mut self` receiver

`fn event(&mut self, tag: u32)`: the write-back of the crate's definitions returns
the updated receiver, so the class field has the result type `Self`. -/

#guard ClassEmit.writeBackResult [("self", .ref (.typeVar "Self") true), ("tag", .int)] .unit
  == .typeVar "Self"
#guard ClassEmit.writeBackResult [("x", .int)] .int == .int
#guard ClassEmit.writeBackResult [("a", .ref .int true), ("b", .ref .bool true)] .str
  == .tuple [.str, .int, .bool]

/-- The plan of `trait GhostDemo { fn event(&mut self, tag: u32); }`. -/
def ghostHooks : ClassEmit.ClassHooks :=
  { traits := [
      { name := "GhostDemo", krate := "k",
        methods := [("event", [("self", .ref (.typeVar "Self") true), ("tag", .int)], .unit)] }] }

#guard ((ghostHooks.renderClasses (fun _ => none)).splitOn
  "event (self : Self) (tag : Int) : Self").length == 2

/-- The class of `trait GhostDemo`, as `ClassHooks.renderClasses` prints it. -/
class GhostDemo (Self : Type) where
  /-- The method `event(&mut self, tag)`, returning the updated receiver. -/
  event (self : Self) (tag : Int) : Self

/-- A function threading a ghost state through one arm of a match, as the class
    mode prints it: both arms return the ghost at its type `G`. -/
def ghostDemoSend {G : Type} [GhostDemo G] (ghost : G) (o : Option Int) :
    (Int × Option Int) × G :=
  match o with
  | some n =>
    let ghost := GhostDemo.event ghost n
    ((n, none), ghost)
  | none => ((0, none), ghost)

/-! ## A `&mut self` setter writing an element of a `Vec` field

`fn set(&mut self, i: usize, val: u64) { self.cells[i] = val; }` on
`struct Trace { width: usize, height: usize, cells: Vec<u64> }`. For a `Vec`
field hax gives the place `self.cells[i]` as the overloaded call
`*IndexMut::index_mut(&mut (*self).cells, i)`. The parse lowers the write to an
assignment of `self` to a functional update of its `cells` field, which makes
`Trace_set` a write-back function: its body ends in `self`, and a call
`Trace_set(&mut t, …)` in statement position rebinds `t`. -/

open Lean in
/-- A hax expression node with the given `contents`. -/
def haxNode (contents : Json) : Json := Json.mkObj [("contents", contents)]

open Lean in
/-- A read of the local variable `n`. -/
def haxVarRef (n : String) : Json :=
  haxNode (Json.mkObj [("VarRef", Json.mkObj [("id", Json.mkObj [("name", Json.str n)])])])

open Lean in
/-- The place `self.cells[i]` as hax exports it for a `Vec` field:
    `*IndexMut::index_mut(&mut (*self).cells, i)`. -/
def traceCellPlaceJson : Json :=
  let selfDeref := haxNode (Json.mkObj [("Deref", Json.mkObj [("arg", haxVarRef "self")])])
  let cellsField := haxNode (Json.mkObj [("Field", Json.mkObj [
    ("field", mkDefIdJson "plonky3_hax"
      [defIdSeg "TypeNs" "air", defIdSeg "TypeNs" "Trace", defIdSeg "ValueNs" "cells"]),
    ("lhs", selfDeref)])])
  let borrowMut := haxNode (Json.mkObj [("Borrow", Json.mkObj [("arg", cellsField)])])
  let indexMutFn := haxNode (Json.mkObj [("GlobalName", Json.mkObj [
    ("item", Json.mkObj [("def_id", mkDefIdJson "core"
      [defIdSeg "TypeNs" "ops", defIdSeg "TypeNs" "index", defIdSeg "TypeNs" "IndexMut",
       defIdSeg "ValueNs" "index_mut"])])])])
  let call := haxNode (Json.mkObj [("Call", Json.mkObj [
    ("fun", indexMutFn), ("args", Json.arr #[borrowMut, haxVarRef "i"])])])
  haxNode (Json.mkObj [("Deref", Json.mkObj [("arg", call)])])

open Lean in
/-- The statement `self.cells[i] = val`. -/
def traceSetAssignJson : Json :=
  haxNode (Json.mkObj [("Assign", Json.mkObj [
    ("lhs", traceCellPlaceJson), ("rhs", haxVarRef "val")])])

/-- Field layout of `Trace`. -/
def traceFields : StructFieldNames := [("Trace", ["width", "height", "cells"])]

/-- The parse of `self.cells[i] = val` under `traceFields`. -/
def traceSetAssign : TExpr :=
  match HaxAdapter.parseHaxTExpr traceSetAssignJson { structFields := traceFields } with
  | .ok e => e
  | .error _ => .mk .unitVal .unit

-- The write is an assignment of `self`: `cells` (position 2 of 3) updated at `i`.
#guard traceSetAssign.erase == .assign "self" (.app "struct_update#Trace#2#3"
  [.var "self", .app "array_update"
    [.app ".cells" [.deref (.var "self")], .var "i", .var "val"]])

/-- `fn set(&mut self, i: usize, val: u64)`. -/
def traceSetSig : FnTypeInfo :=
  ⟨[("self", .ref (.adt "Trace" []) true), ("i", .int), ("val", .int)], .unit⟩

/-- `set`'s body: the assignment, then `()`. -/
def traceSetBody : TExpr := .mk (.seq traceSetAssign (.mk .unitVal .unit)) .unit

/-- The write-back table of an export holding `Trace_set` alone. -/
def traceWriteFns : List (String × List Nat × List String × Bool) :=
  mutWriteFns traceFields [("Trace_set", traceSetSig)] [("Trace_set", traceSetBody)]

#guard traceWriteFns == [("Trace_set", [0], ["self"], false)]

-- The definition returns the updated `self`.
#guard (tReturnMutParams ["self"] false traceSetBody).erase ==
  .seq (.assign "self" (.app "struct_update#Trace#2#3"
    [.var "self", .app "array_update"
      [.app ".cells" [.deref (.var "self")], .var "i", .var "val"]])) (.var "self")

/-- `t.set(0, v); t` — the caller: a statement-position call, then a read of `t`. -/
def traceSetCaller : TExpr :=
  .mk (.seq
    (.mk (.app "Trace_set" [.mk (.borrow (.mk (.var "t") (.adt "Trace" [])))
        (.ref (.adt "Trace" []) true),
      .mk (.lit (.int 0)) .int, .mk (.var "v") .int]) .unit)
    (.mk (.var "t") (.adt "Trace" []))) (.adt "Trace" [])

-- The call site rebinds `t` to the call's result.
#guard (tRebindMutCalls traceFields (mutWriteTable traceWriteFns) [] traceSetCaller).erase ==
  .seq (.assign "t" (.app "Trace_set" [.borrow (.var "t"), .lit (.int 0), .var "v"]))
    (.var "t")

/-! ## A `&mut self` method writing through a newtype's field

`struct Bytes(Vec<U8>)` is a newtype, and `fn push(&mut self, x: U8) { self.0.push(x) }`
passes the place `&mut (*self).0` to `Vec::push`. The newtype is emitted as an `abbrev` of
its inner type with the identity unwrap `«Bytes.0»`, so `tElideWritebackNewtypes` reads the
place as `&mut *self`: the builtin write rebinds `self`, `Bytes_push` becomes a write-back
function, and a caller `b.push(y)` rebinds `b`. Without the newtype in the map the
projection `.0` is kept and the call is reported. -/

namespace NewtypeWriteback

/-- The newtype `Bytes`. -/
def bytesTy : ImpType := .adt "Bytes" []

/-- The inner type of `Bytes`. -/
def bytesInner : ImpType := .slice (.uint .w8)

/-- The newtype map holding `Bytes`. -/
def bytesNewtypes : HaxAdapter.NewtypeMap := [("Bytes", bytesInner)]

/-- The place `&(*v).0`, or `&mut (*v).0` when `m`, with `v : &Bytes`. -/
def bytesInnerOf (v : String) (m : Bool) : TExpr :=
  .mk (.borrow (.mk (.app ".0" [.mk (.deref (.mk (.var v) (.ref bytesTy m))) bytesTy])
    bytesInner)) (.ref bytesInner m)

/-- `push`'s body: `self.0.push(x)`. -/
def bytesPushBody : TExpr :=
  .mk (.app "push" [bytesInnerOf "self" true, .mk (.var "x") (.uint .w8)]) .unit

/-- `extend_from_slice`'s body: `self.0.extend_from_slice(&x.0)`. -/
def bytesExtendBody : TExpr :=
  .mk (.app "extend_from_slice" [bytesInnerOf "self" true, bytesInnerOf "x" false]) .unit

/-- `fn push(&mut self, x: U8)`. -/
def bytesPushSig : FnTypeInfo := ⟨[("self", .ref bytesTy true), ("x", .uint .w8)], .unit⟩

/-- `fn extend_from_slice(&mut self, x: &Bytes)`. -/
def bytesExtendSig : FnTypeInfo :=
  ⟨[("self", .ref bytesTy true), ("x", .ref bytesTy false)], .unit⟩

/-- `b.push(y); b` — a caller of `Bytes_push`. -/
def bytesCaller : TExpr :=
  .mk (.seq
    (.mk (.app "Bytes_push" [.mk (.borrow (.mk (.var "b") bytesTy)) (.ref bytesTy true),
      .mk (.var "y") (.uint .w8)]) .unit)
    (.mk (.var "b") bytesTy)) bytesTy

/-- The signatures of the two methods. -/
def bytesSigs : List (String × FnTypeInfo) :=
  [("Bytes_push", bytesPushSig), ("Bytes_extend_from_slice", bytesExtendSig)]

/-- The two methods and the caller. -/
def bytesDefs : List (String × TExpr) :=
  [("Bytes_push", bytesPushBody), ("Bytes_extend_from_slice", bytesExtendBody),
   ("caller", bytesCaller)]

-- The projection `.0` of `self : &mut Bytes` is elided in the `&mut` argument only.
#guard (tElideWritebackNewtypes bytesNewtypes bytesExtendBody).erase ==
  .app "extend_from_slice"
    [.borrow (.deref (.var "self")), .borrow (.app ".0" [.deref (.var "x")])]

-- Before the elision the builtin `push` writes no variable and is reported; after it, none is.
#guard tDroppedMutCalls [] [] builtinWriteTable [] bytesPushBody == [("push", [0])]
#guard tDroppedMutCalls [] [] builtinWriteTable []
  (tElideWritebackNewtypes bytesNewtypes bytesPushBody) == []

-- Both methods are write-back functions of `self`, and nothing is reported.
#guard (writebackOf [] bytesNewtypes bytesSigs bytesDefs).writeFns ==
  [("Bytes_push", [0], ["self"], false), ("Bytes_extend_from_slice", [0], ["self"], false)]
#guard (writebackOf [] bytesNewtypes bytesSigs bytesDefs).dropped == []

-- The caller rebinds `b` to the call's result.
#guard
  let w := writebackOf [] bytesNewtypes bytesSigs bytesDefs
  (tRebindMutCalls [] w.writers w.tupWriters bytesCaller).erase ==
    .seq (.assign "b" (.app "Bytes_push" [.borrow (.var "b"), .var "y"])) (.var "b")

-- Without `Bytes` in the newtype map, no method is a write-back function and every call
-- through `&mut` is reported.
#guard (writebackOf [] [] bytesSigs bytesDefs).writeFns == []
#guard ((writebackOf [] [] bytesSigs bytesDefs).dropped.map (·.1)) ==
  ["Bytes_push", "Bytes_extend_from_slice", "caller"]

end NewtypeWriteback

/-! ## A `Vec` passed to a `&mut [T]` parameter

A `Vec` variable `v` passed where `&mut [T]` is expected, as in
`ntt(&mut coeffs, ω)` with `coeffs : Vec<u64>`, reaches hax as the deref
coercion `&mut *DerefMut::deref_mut(&mut v)`. The parse reads the argument as
the place `v`, so a write-back callee rebinds `v` and the dropped-write-back
check has nothing to report. A `deref_mut` feeding a callee outside the
write-back rewrite (`split_at_mut`, which splits the place in two), or bound to
a name, is still reported. -/

open Lean in
/-- A hax expression node with the given type and `contents`. -/
def haxNodeT (ty contents : Json) : Json :=
  Json.mkObj [("ty", ty), ("contents", contents)]

open Lean in
/-- The type `&mut t`. -/
def refMutTyJson (t : Json) : Json :=
  Json.mkObj [("Ref", Json.arr #[Json.mkObj [("kind", Json.str "ReErased")], t, Json.bool true])]

open Lean in
/-- The type `Vec<u64>`. -/
def vecTyJson : Json :=
  Json.mkObj [("Adt", Json.mkObj [
    ("def_id", mkDefIdJson "alloc" [defIdSeg "TypeNs" "vec", defIdSeg "TypeNs" "Vec"]),
    ("generic_args", Json.arr #[])])]

open Lean in
/-- The type `[u64]`. -/
def sliceTyJson : Json :=
  Json.mkObj [("Slice", Json.mkObj [
    ("generic_args", Json.arr #[Json.mkObj [("Type", Json.mkObj [("Uint", Json.str "U64")])]])])]

open Lean in
/-- The function item `krate::segs`. -/
def haxFnJson (krate : String) (segs : List Json) : Json :=
  haxNode (Json.mkObj [("GlobalName", Json.mkObj [
    ("item", Json.mkObj [("def_id", mkDefIdJson krate segs)])])])

open Lean in
/-- `&mut *DerefMut::deref_mut(&mut v)` for `v : Vec<u64>`, typed `&mut [u64]`. -/
def derefMutVecArgJson (v : String) : Json :=
  let borrowV := haxNodeT (refMutTyJson vecTyJson)
    (Json.mkObj [("Borrow", Json.mkObj [("arg", haxVarRef v)])])
  let derefMutFn := haxFnJson "core"
    [defIdSeg "TypeNs" "ops", defIdSeg "TypeNs" "deref", defIdSeg "TypeNs" "DerefMut",
     defIdSeg "ValueNs" "deref_mut"]
  let call := haxNodeT (refMutTyJson sliceTyJson)
    (Json.mkObj [("Call", Json.mkObj [("fun", derefMutFn), ("args", Json.arr #[borrowV])])])
  let deref := haxNodeT sliceTyJson (Json.mkObj [("Deref", Json.mkObj [("arg", call)])])
  haxNodeT (refMutTyJson sliceTyJson) (Json.mkObj [("Borrow", Json.mkObj [("arg", deref)])])

open Lean in
/-- The call `f(&mut *deref_mut(&mut v), x)` of the crate function `ntt::f`. -/
def derefMutCallJson (f v x : String) : Json :=
  haxNode (Json.mkObj [("Call", Json.mkObj [
    ("fun", haxFnJson "plonky3_hax" [defIdSeg "TypeNs" "ntt", defIdSeg "ValueNs" f]),
    ("args", Json.arr #[derefMutVecArgJson v, haxVarRef x])])])

/-- The typed parse of a hax expression, `()` on a parse error. -/
def parseT (j : Lean.Json) : TExpr :=
  match HaxAdapter.parseHaxTExpr j {} with
  | .ok e => e
  | .error _ => .mk .unitVal .unit

/-- `ntt(&mut coeffs, omega)` with `coeffs : Vec<u64>`. -/
def nttVecCall : TExpr := parseT (derefMutCallJson "ntt" "coeffs" "omega")

-- The `deref_mut` re-borrow is gone; the argument's root is `coeffs`.
#guard nttVecCall.erase ==
  .app "ntt" [.borrow (.deref (.borrow (.var "coeffs"))), .var "omega"]

/-- `fn ntt(vals: &mut [u64], omega: u64)`. -/
def nttSig : FnTypeInfo :=
  ⟨[("vals", .ref (.slice (.uint .w64)) true), ("omega", .uint .w64)], .unit⟩

-- In statement position the call rebinds `coeffs`, and nothing is dropped.
#guard (tRebindMutCalls [] [("ntt", 0)] [] nttVecCall).erase ==
  .assign "coeffs" (.app "ntt" [.borrow (.deref (.borrow (.var "coeffs"))), .var "omega"])
#guard tDroppedMutCalls [("ntt", nttSig)] [] [("ntt", 0)] [] nttVecCall == []

/-- `coeffs.split_at_mut(h)` with `coeffs : Vec<u64>`: the two halves are
    separate places, which the write-back rewrite does not thread. -/
def splitAtMutVecCall : TExpr := parseT (derefMutCallJson "split_at_mut" "coeffs" "h")

#guard tDroppedMutCalls [("ntt", nttSig)] [] [("ntt", 0)] [] splitAtMutVecCall ==
  [("split_at_mut", [0])]

/-- `let r: &mut [u64] = &mut coeffs; r`: the re-borrow bound to a name stays a
    `deref_mut` call, whose target a later write through `r` does not reach. -/
def derefMutLet : TExpr :=
  .mk (.letBind "r" (parseT (derefMutVecArgJson "coeffs")) (.mk (.var "r") .unknown)) .unknown

#guard tDroppedMutCalls [] [] [] [] derefMutLet == [("deref_mut", [0])]

/-! ## `swap` on a `&mut [T]` place

In `fn ntt(vals: &mut [u64], ω)`, the statement `vals.swap(i, j)` reaches hax as
the `core` slice method call `swap(&mut *vals, i, j)`. The parse reads it as the
assignment of `vals` to the array with cells `i` and `j` exchanged, guarded by
both indices being in range (`tSliceSwap`); the rewritten form passes no `&mut`
argument, and the definition returns the updated `vals`. A crate function of
the same name is left a call and reported. -/

open Lean in
/-- `&mut *v` for a variable `v : &mut [u64]`, typed `&mut [u64]`. -/
def reborrowSliceArgJson (v : String) : Json :=
  let var := haxNodeT (refMutTyJson sliceTyJson)
    (Json.mkObj [("VarRef", Json.mkObj [("id", Json.mkObj [("name", Json.str v)])])])
  let deref := haxNodeT sliceTyJson (Json.mkObj [("Deref", Json.mkObj [("arg", var)])])
  haxNodeT (refMutTyJson sliceTyJson) (Json.mkObj [("Borrow", Json.mkObj [("arg", deref)])])

open Lean in
/-- `v.swap(i, j)` for `v : &mut [u64]`: the call
    `core::slice::<impl [T]>::swap(&mut *v, i, j)`. -/
def sliceSwapCallJson (v i j : String) : Json :=
  let swapFn := haxFnJson "core"
    [defIdSeg "TypeNs" "slice", Json.mkObj [("data", Json.str "Impl")],
     defIdSeg "ValueNs" "swap"]
  haxNode (Json.mkObj [("Call", Json.mkObj [("fun", swapFn),
    ("args", Json.arr #[reborrowSliceArgJson v, haxVarRef i, haxVarRef j])])])

/-- `vals.swap(i, j)` with `vals : &mut [u64]`. -/
def sliceSwapCall : TExpr := parseT (sliceSwapCallJson "vals" "i" "j")

/-- The value of `vals` read through its reference. -/
def valsDeref : ImpExpr := .deref (.var "vals")

-- The call is the rebinding of `vals` to the swapped array.
#guard sliceSwapCall.erase ==
  .assign "vals" (.ifThenElse
    (.app "&&" [.app "Lt" [.var "i", .app "len" [valsDeref]],
                .app "Lt" [.var "j", .app "len" [valsDeref]]])
    (.app "array_update"
      [.app "array_update" [valsDeref, .var "i", .app "index" [valsDeref, .var "j"]],
       .var "j", .app "index" [valsDeref, .var "i"]])
    valsDeref)

-- Nothing is dropped, whether or not `swap` is in the write-back table.
#guard tDroppedMutCalls [("ntt", nttSig)] [] [("ntt", 0)] [] sliceSwapCall == []
#guard tDroppedMutCalls [] [] builtinWriteTable [] sliceSwapCall == []

-- The definition returns the updated `vals`.
#guard (tReturnMutParams ["vals"] false sliceSwapCall).erase ==
  .seq sliceSwapCall.erase (.var "vals")

/-- `swap(&mut coeffs, h)` for a crate function `ntt::swap`: not the slice method. -/
def crateSwapCall : TExpr := parseT (derefMutCallJson "swap" "coeffs" "h")

#guard tDroppedMutCalls [] [] [] [] crateSwapCall == [("swap", [0])]

/-! ## `reverse` and `Vec::remove` on a `&mut` place

`path.reverse()` with `path : Vec<u64>` reaches hax as the `core` slice method
call `reverse(&mut *deref_mut(&mut path))`; the parse reads it as the
assignment `path := slice_reverse path` (`tSliceReverse`). `self.cells.remove(i)` on
`Trace` reaches hax as `alloc::vec::Vec::remove(&mut (*self).cells, i)`; the
parse binds the pair `vec_remove (*self).cells i` of the removed element and the
shortened vector, rebinds `self` to `self` with `cells` set to the vector, and
returns the element (`tVecRemove`). Neither form passes a `&mut` argument. -/

open Lean in
/-- `path.reverse()` for `path : Vec<u64>`: the call
    `core::slice::<impl [T]>::reverse(&mut *deref_mut(&mut path))`. -/
def sliceReverseCallJson (v : String) : Json :=
  let revFn := haxFnJson "core"
    [defIdSeg "TypeNs" "slice", Json.mkObj [("data", Json.str "Impl")],
     defIdSeg "ValueNs" "reverse"]
  haxNode (Json.mkObj [("Call", Json.mkObj [("fun", revFn),
    ("args", Json.arr #[derefMutVecArgJson v])])])

/-- `path.reverse()` with `path : Vec<u64>`. -/
def sliceReverseCall : TExpr := parseT (sliceReverseCallJson "path")

-- The call is the rebinding of `path` to its reverse.
#guard sliceReverseCall.erase == .assign "path" (.app "slice_reverse" [.var "path"])

-- It renders as the runtime function, not as a `Deps` field.
#guard runtimeName "slice_reverse" == "Hax.slice_reverse" && isAlwaysBuiltin "slice_reverse"
#guard runtimeName "vec_remove" == "Hax.vec_remove" && isAlwaysBuiltin "vec_remove"
#guard runtimeName "range_incl_end" == "Hax.range_incl_end" && isAlwaysBuiltin "range_incl_end"

-- Nothing is dropped.
#guard tDroppedMutCalls [] [] [] [] sliceReverseCall == []

open Lean in
/-- `self.cells.remove(i)` on `Trace`: the call
    `alloc::vec::<impl Vec<T>>::remove(&mut (*self).cells, i)`. -/
def traceRemoveCallJson : Json :=
  let selfDeref := haxNode (Json.mkObj [("Deref", Json.mkObj [("arg", haxVarRef "self")])])
  let cellsField := haxNodeT vecTyJson (Json.mkObj [("Field", Json.mkObj [
    ("field", mkDefIdJson "plonky3_hax"
      [defIdSeg "TypeNs" "air", defIdSeg "TypeNs" "Trace", defIdSeg "ValueNs" "cells"]),
    ("lhs", selfDeref)])])
  let borrowMut := haxNodeT (refMutTyJson vecTyJson)
    (Json.mkObj [("Borrow", Json.mkObj [("arg", cellsField)])])
  let removeFn := haxFnJson "alloc"
    [defIdSeg "TypeNs" "vec", Json.mkObj [("data", Json.str "Impl")],
     defIdSeg "ValueNs" "remove"]
  haxNode (Json.mkObj [("Call", Json.mkObj [("fun", removeFn),
    ("args", Json.arr #[borrowMut, haxVarRef "i"])])])

/-- The parse of `self.cells.remove(i)` under `traceFields`. -/
def traceRemoveCall : TExpr :=
  match HaxAdapter.parseHaxTExpr traceRemoveCallJson { structFields := traceFields } with
  | .ok e => e
  | .error _ => .mk .unitVal .unit

-- The write to `self` is kept and the value is the removed element.
#guard traceRemoveCall.erase ==
  .letBind "_removed" (.app "vec_remove" [.app ".cells" [.deref (.var "self")], .var "i"])
    (.seq (.assign "self" (.app "struct_update#Trace#2#3"
        [.var "self", .proj (.var "_removed") 1]))
      (.proj (.var "_removed") 0))

-- Nothing is dropped.
#guard tDroppedMutCalls [] traceFields [] [] traceRemoveCall == []

/-- `fn take(&mut self, i: usize) -> u64 { self.cells.remove(i) }`. -/
def traceTakeSig : FnTypeInfo :=
  ⟨[("self", .ref (.adt "Trace" []) true), ("i", .int)], .uint .w64⟩

-- `take` is a write-back function of `self` with a value result.
#guard mutWriteFns traceFields [("Trace_take", traceTakeSig)]
  [("Trace_take", traceRemoveCall)] == [("Trace_take", [0], ["self"], true)]

/-- `alloc::vec::Vec::remove` applied to a `Vec` variable `v`. -/
def vecRemoveVarCall : TExpr :=
  let vTy : ImpType := .adt "Vec" [.uint .w64]
  let v : TExpr := .mk (.var "v") vTy
  let arg : TExpr := .mk (.borrow v) (.ref vTy true)
  match HaxAdapter.tVecRemove [] arg (.mk (.var "i") .int) with
  | some k => .mk k (.uint .w64)
  | none => .mk .unitVal .unit

-- `v` is rebound to the vector without the element, which is the value.
#guard vecRemoveVarCall.erase ==
  .letBind "_removed" (.app "vec_remove" [.var "v", .var "i"])
    (.seq (.assign "v" (.proj (.var "_removed") 1)) (.proj (.var "_removed") 0))

/-! ## A write to a field of a `Vec` element of a `&mut` parameter

`state.stash[si].leaf = new_leaf` on `struct Oram { stash: Vec<Entry>, depth }`,
with `Entry { id, leaf }` and a second struct `Pos { id, leaf }` declaring the
same field names. hax gives the place as the field `leaf` of
`*index_mut(&mut (*state).stash, si)`. The parse resolves `leaf` through the
element's type `Entry` and lowers the write to an assignment of `state`: the
`stash` field updated at `si` by the element with `leaf` replaced
(`tElemFieldPlaceAssign`). A place no arm lowers, such as `state.a.b` where no
struct declares the fields `a` and `b`, is refused by the parse. -/

/-- Field layouts of `Oram`, `Entry` and `Pos`. -/
def oramFields : StructFieldNames :=
  [("Oram", ["stash", "depth"]), ("Entry", ["id", "leaf"]), ("Pos", ["id", "leaf"])]

open Lean in
/-- The type `types::Entry`. -/
def entryTyJson : Json :=
  Json.mkObj [("Adt", Json.mkObj [
    ("def_id", mkDefIdJson "pathoram_hax" [defIdSeg "TypeNs" "types", defIdSeg "TypeNs" "Entry"]),
    ("generic_args", Json.arr #[])])]

open Lean in
/-- The field `f` of `Oram`/`Entry`, as the `field` of a hax `Field` node. -/
def oramFieldIdJson (s f : String) : Json :=
  mkDefIdJson "pathoram_hax" [defIdSeg "TypeNs" "types", defIdSeg "TypeNs" s, defIdSeg "ValueNs" f]

open Lean in
/-- The statement `state.stash[si].leaf = v`. -/
def stashLeafAssignJson : Json :=
  let stateDeref := haxNode (Json.mkObj [("Deref", Json.mkObj [("arg", haxVarRef "state")])])
  let stashField := haxNodeT vecTyJson (Json.mkObj [("Field", Json.mkObj [
    ("field", oramFieldIdJson "Oram" "stash"), ("lhs", stateDeref)])])
  let borrowMut := haxNodeT (refMutTyJson vecTyJson)
    (Json.mkObj [("Borrow", Json.mkObj [("arg", stashField)])])
  let indexMutFn := haxFnJson "core"
    [defIdSeg "TypeNs" "ops", defIdSeg "TypeNs" "index", defIdSeg "TypeNs" "IndexMut",
     defIdSeg "ValueNs" "index_mut"]
  let call := haxNodeT (refMutTyJson entryTyJson) (Json.mkObj [("Call", Json.mkObj [
    ("fun", indexMutFn), ("args", Json.arr #[borrowMut, haxVarRef "si"])])])
  let elem := haxNodeT entryTyJson (Json.mkObj [("Deref", Json.mkObj [("arg", call)])])
  let place := haxNode (Json.mkObj [("Field", Json.mkObj [
    ("field", oramFieldIdJson "Entry" "leaf"), ("lhs", elem)])])
  haxNode (Json.mkObj [("Assign", Json.mkObj [("lhs", place), ("rhs", haxVarRef "v")])])

/-- The parse of `state.stash[si].leaf = v` under `oramFields`. -/
def stashLeafAssign : Except String TExpr :=
  HaxAdapter.parseHaxTExpr stashLeafAssignJson { structFields := oramFields }

/-- The place `state.stash[si]`, read from the field `stash` of `state`. -/
def stashElem : ImpExpr := .app "index" [.app ".stash" [.deref (.var "state")], .var "si"]

-- The write is kept: `state` is rebound with element `si` of `stash` updated at
-- `leaf` (position 1 of `Entry`'s 2 fields).
#guard match stashLeafAssign with
  | .ok e => e.erase == .assign "state" (.app "struct_update#Oram#0#2"
      [.var "state", .app "array_update"
        [.app ".stash" [.deref (.var "state")], .var "si",
         .app "struct_update#Entry#1#2" [stashElem, .var "v"]]])
  | .error _ => false

open Lean in
/-- The statement `state.a.b = v`, with fields `a` and `b` that no struct of
    `oramFields` declares. -/
def nestedFieldAssignJson : Json :=
  let stateDeref := haxNode (Json.mkObj [("Deref", Json.mkObj [("arg", haxVarRef "state")])])
  let aField := haxNode (Json.mkObj [("Field", Json.mkObj [
    ("field", oramFieldIdJson "Oram" "a"), ("lhs", stateDeref)])])
  let bField := haxNode (Json.mkObj [("Field", Json.mkObj [
    ("field", oramFieldIdJson "A" "b"), ("lhs", aField)])])
  haxNode (Json.mkObj [("Assign", Json.mkObj [("lhs", bField), ("rhs", haxVarRef "v")])])

-- The parse refuses the write rather than drop it.
#guard match HaxAdapter.parseHaxTExpr nestedFieldAssignJson { structFields := oramFields } with
  | .ok _ => false
  | .error _ => true

/-! ## Assignment places lowered by `tPlaceAssign`

The places the specific arms of the parse do not cover and the general lowering
`tPlaceAssign` does: a compound assignment to an element of an element
(`shares[0][i] ^= v`, Picnic), the same through the `index_mut` of a `Vec` of
arrays (`result[j][k] ^= v`, SoftSpoken), and a field whose name two structs
declare, written through a `&mut` parameter (`state.root_key = v`, resolved
by the type of `*state`). -/

open Lean in
/-- The binary operator node `op(lhs, rhs)` as the `op`, `lhs`, `rhs` of an
    `AssignOp`. -/
def assignOpJson (op : String) (lhs rhs : Json) : Json :=
  haxNode (Json.mkObj [("AssignOp", Json.mkObj [("op", Json.str op), ("lhs", lhs), ("rhs", rhs)])])

open Lean in
/-- `a[i]` for hax expressions `a` and `i`. -/
def haxIndexJson (a i : Json) : Json :=
  haxNode (Json.mkObj [("Index", Json.mkObj [("lhs", a), ("index", i)])])

/-- The typed parse of a hax expression under `oramFields`, `()` on a parse
    error. -/
def parseOram (j : Lean.Json) : TExpr :=
  match HaxAdapter.parseHaxTExpr j { structFields := oramFields } with
  | .ok e => e
  | .error _ => .mk .unitVal .unit

/-- `shares[0][i] ^= v`. -/
def sharesXorAssign : TExpr :=
  parseOram (assignOpJson "BitXorAssign"
    (haxIndexJson (haxIndexJson (haxVarRef "shares") (haxVarRef "z")) (haxVarRef "i"))
    (haxVarRef "v"))

/-- The element `shares[z][i]`. -/
def sharesElem : ImpExpr := .app "index" [.app "index" [.var "shares", .var "z"], .var "i"]

-- `shares` is rebound with row `z` updated at `i` by the combined value.
#guard match sharesXorAssign.erase with
  | .assign "shares" (.app "array_update" [.var "shares", .var "z",
      .app "array_update" [.app "index" [.var "shares", .var "z"], .var "i",
        .app _ [e, .var "v"]]]) => e == sharesElem
  | _ => false

open Lean in
/-- `(*index_mut(&mut result, j))[k] ^= v` for `result : Vec<[u8; n]>`. -/
def vecRowXorAssign : TExpr :=
  let borrowRes := haxNodeT (refMutTyJson vecTyJson)
    (Json.mkObj [("Borrow", Json.mkObj [("arg", haxVarRef "result")])])
  let indexMutFn := haxFnJson "core"
    [defIdSeg "TypeNs" "ops", defIdSeg "TypeNs" "index", defIdSeg "TypeNs" "IndexMut",
     defIdSeg "ValueNs" "index_mut"]
  let call := haxNode (Json.mkObj [("Call", Json.mkObj [
    ("fun", indexMutFn), ("args", Json.arr #[borrowRes, haxVarRef "j"])])])
  let row := haxNode (Json.mkObj [("Deref", Json.mkObj [("arg", call)])])
  parseOram (assignOpJson "BitXorAssign" (haxIndexJson row (haxVarRef "k")) (haxVarRef "v"))

-- `result` is rebound with row `j` updated at `k`.
#guard match vecRowXorAssign.erase with
  | .assign "result" (.app "array_update" [.var "result", .var "j",
      .app "array_update" [.app "index" [.var "result", .var "j"], .var "k", _]]) => true
  | _ => false

/-- Field layouts with the field `root_key` declared by two structs. -/
def ratchetFields : StructFieldNames :=
  [("State", ["root_key", "epoch"]), ("Keys", ["root_key"])]

open Lean in
/-- The type `types::State`. -/
def stateTyJson : Json :=
  Json.mkObj [("Adt", Json.mkObj [
    ("def_id", mkDefIdJson "spqr" [defIdSeg "TypeNs" "types", defIdSeg "TypeNs" "State"]),
    ("generic_args", Json.arr #[])])]

open Lean in
/-- `state.root_key = v` for `state : &mut State`: the field of `*state`. -/
def rootKeyAssign : TExpr :=
  let stateDeref := haxNodeT stateTyJson (Json.mkObj [("Deref", Json.mkObj [("arg", haxVarRef "state")])])
  let field := haxNode (Json.mkObj [("Field", Json.mkObj [
    ("field", mkDefIdJson "spqr" [defIdSeg "TypeNs" "types", defIdSeg "TypeNs" "State",
      defIdSeg "ValueNs" "root_key"]),
    ("lhs", stateDeref)])])
  match HaxAdapter.parseHaxTExpr
      (haxNode (Json.mkObj [("Assign", Json.mkObj [("lhs", field), ("rhs", haxVarRef "v")])]))
      { structFields := ratchetFields } with
  | .ok e => e
  | .error _ => .mk .unitVal .unit

-- `state` is rebound with field 0 of `State` replaced.
#guard rootKeyAssign.erase ==
  .assign "state" (.app "struct_update#State#0#2" [.deref (.var "state"), .var "v"])

/-! ## `&mut` calls brought into the write-back fragment

* A call with a value result and a `&mut` argument stored into an element
  (`tmp[i] = wots_chain(…, adrs)`, SLH-DSA) or returned as a block's tail
  (`blake2b_finalize(&mut state)`, Argon2) is bound by a `let`
  (`tHoistMutCalls`), a tuple-form call site. Such a call in an argument
  position of another call (a typestate method chain) is bound in front of the
  statement when the arguments to its left neither read what it writes nor
  pass a `&mut` argument.
* A callee outside the export with one `&mut` argument, a variable or a field
  of a variable, and result `()` (`jade_sha256(&mut out, input)`, the FFI
  hash; `sho.hasher.update(x)`, a trait method in zkgroup) is a single-form
  write-back function (`externalWriteTable`); an element place is not.
* A `&mut state.h` argument whose field name two structs declare (Classic
  McEliece) is resolved by the type of `state` (`tQualifyWritebackFields`). -/

/-- The type `[u8; 32]`. -/
def bytes32 : ImpType := .array (.uint .w8) 32

/-- `tmp = array_update tmp i (chain(x, &mut adrs))` with a value result. -/
def chainIntoElem : TExpr :=
  let adrsTy : ImpType := .adt "Adrs" []
  let call : TExpr := .mk (.app "chain"
    [.mk (.var "x") bytes32, .mk (.borrow (.mk (.var "adrs") adrsTy)) (.ref adrsTy true)]) bytes32
  .mk (.assign "tmp" (.mk (.app "array_update"
    [.mk (.var "tmp") .unknown, .mk (.var "i") .int, call]) .unknown)) .unit

-- The call is bound first; the element write stores the bound value.
#guard (tHoistMutCalls [] chainIntoElem).erase ==
  .letBind "_mutcall" (.app "chain" [.var "x", .borrow (.var "adrs")])
    (.assign "tmp" (.app "array_update" [.var "tmp", .var "i", .var "_mutcall"]))

-- With `chain` a tuple-form write-back function of its `&mut` argument, nothing
-- is dropped once the call is bound.
#guard tDroppedMutCalls [] [] [] [("chain", [1], true)] (tHoistMutCalls [] chainIntoElem) == []
#guard tDroppedMutCalls [] [] [] [("chain", [1], true)] chainIntoElem == [("chain", [1])]

/-- `let s := init; finalize(&mut s)`: a value call as the tail of a block. -/
def finalizeTail : TExpr :=
  let sTy : ImpType := .adt "St" []
  .mk (.letBind "s" (.mk (.var "init") sTy)
    (.mk (.app "finalize" [.mk (.borrow (.mk (.var "s") sTy)) (.ref sTy true)]) bytes32)) bytes32

-- The tail call is bound by a `let` whose body is the bound value.
#guard (tHoistMutCalls [] finalizeTail).erase ==
  .letBind "s" (.var "init")
    (.letBind "_mutcall" (.app "finalize" [.borrow (.var "s")]) (.var "_mutcall"))
#guard tDroppedMutCalls [] [] [] [("finalize", [0], true)] (tHoistMutCalls [] finalizeTail) == []

/-- The reborrowed `&mut` parameter `&mut *ghost`. -/
def ghostReborrow : TExpr :=
  let gTy : ImpType := .adt "G" []
  .mk (.borrow (.mk (.deref (.mk (.var "ghost") (.ref gTy true))) gTy)) (.ref gTy true)

/-- `init.send(&mut *ghost).recv(&mut *ghost, bs).into_signature()`: two value
    calls with a `&mut` argument, each in an argument position of the next. -/
def sendRecvChain : TExpr :=
  let send : TExpr :=
    .mk (.app "send" [.mk (.var "init") (.adt "Init" []), ghostReborrow]) (.adt "Awaiting" [])
  let recv : TExpr :=
    .mk (.app "recv" [send, ghostReborrow, .mk (.var "bs") .unknown]) (.adt "Done" [])
  .mk (.app "into_signature" [recv]) (.adt "Sig" [])

-- Both calls are bound in front of the statement, in evaluation order.
#guard (tHoistMutCalls [] sendRecvChain).erase ==
  .letBind "_mutcall_arg0" (.app "send" [.var "init", .borrow (.deref (.var "ghost"))])
    (.letBind "_mutcall_arg1"
      (.app "recv" [.var "_mutcall_arg0", .borrow (.deref (.var "ghost")), .var "bs"])
      (.app "into_signature" [.var "_mutcall_arg1"]))
#guard tDroppedMutCalls [] [] [] [("send", [1], true), ("recv", [1], true)]
  (tHoistMutCalls [] sendRecvChain) == []
#guard tDroppedMutCalls [] [] [] [("send", [1], true), ("recv", [1], true)] sendRecvChain ==
  [("recv", [1]), ("send", [1])]

/-- The arms of the `match` that `c?` denotes: `Break(residual)` returns
    `from_residual(residual)`, `Continue(val)` yields `val`. -/
def tryArms (ty : ImpType) : List (ImpPat × TExpr) :=
  [(.ctorPat "Break" [.varPat "residual"],
      .mk (.earlyReturn (.mk (.app "from_residual" [.mk (.var "residual") .unknown]) .unknown))
        ty),
    (.ctorPat "Continue" [.varPat "val"], .mk (.var "val") ty)]

/-- `c?` as the export carries it: a `match` on `branch(c)`. -/
def tryOf (c : TExpr) (ty : ImpType) : TExpr :=
  .mk (.match_ (.mk (.app "branch" [c]) .unknown) (tryArms ty)) ty

/-- The erased arms of `tryArms`. -/
def tryArmsE : List (ImpPat × ImpExpr) :=
  [(.ctorPat "Break" [.varPat "residual"], .earlyReturn (.app "from_residual" [.var "residual"])),
    (.ctorPat "Continue" [.varPat "val"], .var "val")]

/-- `let est = init.send(&mut *ghost)?.recv(&mut *ghost, bs)?; into_isk(est)`:
    the typestate chain of `sendRecvChain` with a `?` after each transition,
    the first call in the scrutinee of a `match` in an argument position of the
    second, the second in the scrutinee of the `let` value. -/
def sendRecvTryChain : TExpr :=
  let send : TExpr :=
    .mk (.app "send" [.mk (.var "init") (.adt "Init" []), ghostReborrow]) .unknown
  let recv : TExpr :=
    .mk (.app "recv" [tryOf send (.adt "Awaiting" []), ghostReborrow, .mk (.var "bs") .unknown])
      .unknown
  .mk (.letBind "est" (tryOf recv (.adt "Done" []))
    (.mk (.app "into_isk" [.mk (.var "est") (.adt "Done" [])]) bytes32)) bytes32

-- Both calls are bound in front of the `let`, in evaluation order; each `match`
-- stays in place with the bound value as the operand of `branch`.
#guard (tHoistMutCalls [] sendRecvTryChain).erase ==
  .letBind "_mutcall_arg0" (.app "send" [.var "init", .borrow (.deref (.var "ghost"))])
    (.letBind "_mutcall_arg1"
      (.app "recv" [.match_ (.app "branch" [.var "_mutcall_arg0"]) tryArmsE,
        .borrow (.deref (.var "ghost")), .var "bs"])
      (.letBind "est" (.match_ (.app "branch" [.var "_mutcall_arg1"]) tryArmsE)
        (.app "into_isk" [.var "est"])))
#guard tDroppedMutCalls [] [] [] [("send", [1], true), ("recv", [1], true)]
  (tHoistMutCalls [] sendRecvTryChain) == []
#guard tDroppedMutCalls [] [] [] [("send", [1], true), ("recv", [1], true)] sendRecvTryChain ==
  [("recv", [1]), ("send", [1])]

/-- `squeeze(&mut s)?` as the tail of a block: the `match` is in tail position. -/
def squeezeTryTail : TExpr :=
  let sTy : ImpType := .adt "St" []
  tryOf (.mk (.app "squeeze" [.mk (.borrow (.mk (.var "s") sTy)) (.ref sTy true)]) .unknown)
    bytes32

#guard (tHoistMutCalls [] squeezeTryTail).erase ==
  .letBind "_mutcall_arg0" (.app "squeeze" [.borrow (.var "s")])
    (.match_ (.app "branch" [.var "_mutcall_arg0"]) tryArmsE)
#guard tDroppedMutCalls [] [] [] [("squeeze", [0], true)] (tHoistMutCalls [] squeezeTryTail) == []

/-- `let y = combine(s, squeeze(&mut s)?); y`: the argument left of the `?`
    reads `s`, which the call in its scrutinee writes. -/
def readThenWriteTry : TExpr :=
  let sTy : ImpType := .adt "St" []
  let call : TExpr :=
    .mk (.app "squeeze" [.mk (.borrow (.mk (.var "s") sTy)) (.ref sTy true)]) .unknown
  .mk (.letBind "y" (.mk (.app "combine" [.mk (.var "s") sTy, tryOf call bytes32]) .unknown)
    (.mk (.var "y") .unknown)) .unknown

-- Hoisting would read `s` after the write: the call stays and is reported.
#guard (tHoistMutCalls [] readThenWriteTry).erase == readThenWriteTry.erase
#guard tDroppedMutCalls [] [] [] [("squeeze", [0], true)] (tHoistMutCalls [] readThenWriteTry) ==
  [("squeeze", [0])]

/-- `let y = from_bytes(&squeeze(&mut s)); y`: a value call under `&` in an
    argument position of a `let` value. -/
def squeezeUnderBorrow : TExpr :=
  let sTy : ImpType := .adt "St" []
  let call : TExpr :=
    .mk (.app "squeeze" [.mk (.borrow (.mk (.var "s") sTy)) (.ref sTy true)]) bytes32
  .mk (.letBind "y" (.mk (.app "from_bytes" [.mk (.borrow call) (.ref bytes32 false)]) .unknown)
    (.mk (.var "y") .unknown)) .unknown

#guard (tHoistMutCalls [] squeezeUnderBorrow).erase ==
  .letBind "_mutcall_arg0" (.app "squeeze" [.borrow (.var "s")])
    (.letBind "y" (.app "from_bytes" [.borrow (.var "_mutcall_arg0")]) (.var "y"))

/-- `let y = combine(s, squeeze(&mut s)); y`: the argument left of the call
    reads `s`, which the call writes. -/
def readThenWrite : TExpr :=
  let sTy : ImpType := .adt "St" []
  let call : TExpr :=
    .mk (.app "squeeze" [.mk (.borrow (.mk (.var "s") sTy)) (.ref sTy true)]) bytes32
  .mk (.letBind "y" (.mk (.app "combine" [.mk (.var "s") sTy, call]) .unknown)
    (.mk (.var "y") .unknown)) .unknown

-- Hoisting would read `s` after the write: the call stays and is reported.
#guard (tHoistMutCalls [] readThenWrite).erase == readThenWrite.erase
#guard tDroppedMutCalls [] [] [] [("squeeze", [0], true)] (tHoistMutCalls [] readThenWrite) ==
  [("squeeze", [0])]

/-- `jade_sha256(&mut out, input); out` with `jade_sha256` outside the export. -/
def ffiHashCall : TExpr :=
  .mk (.seq
    (.mk (.app "jade_sha256" [.mk (.borrow (.mk (.var "out") bytes32)) (.ref bytes32 true),
      .mk (.var "input") .unknown]) .unit)
    (.mk (.var "out") bytes32)) bytes32

-- `jade_sha256` is a single-form write-back function of position 0.
#guard externalWriteTable [("sha256", ffiHashCall)] == [("jade_sha256", 0)]

-- The call rebinds `out`, is typed as `out`, and nothing is dropped.
#guard (tRebindMutCalls [] [("jade_sha256", 0)] []
    (tRetypeExtWriters [("jade_sha256", 0)] ffiHashCall)).erase ==
  .seq (.assign "out" (.app "jade_sha256" [.borrow (.var "out"), .var "input"])) (.var "out")
#guard match tRetypeExtWriters [("jade_sha256", 0)] ffiHashCall with
  | .mk (.seq (.mk (.app _ _) ty) _) _ => ty == bytes32
  | _ => false
#guard tDroppedMutCalls [] [] [("jade_sha256", 0)] [] ffiHashCall == []

/-- The struct `Sho` with its fields. -/
def shoFields : StructFieldNames := [("Sho", ["hasher", "mode"])]

/-- `sho.hasher.update(x); sho` with the trait method `update` outside the
    export, called on the field place `sho.hasher` (zkgroup, `sho_absorb`). -/
def shoAbsorb : TExpr :=
  let shoTy : ImpType := .adt "Sho" []
  let hTy : ImpType := .adt "Hasher" []
  let place : TExpr := .mk (.app ".hasher" [.mk (.var "sho") shoTy]) hTy
  .mk (.seq
    (.mk (.app "update" [.mk (.borrow place) (.ref hTy true), .mk (.var "x") .unknown]) .unit)
    (.mk (.var "sho") shoTy)) shoTy

-- `update` is a single-form write-back function of position 0.
#guard externalWriteTable [("sho_absorb", shoAbsorb)] == [("update", 0)]

-- The call is typed as the field and rebinds `sho` by a field update; nothing
-- is dropped.
#guard (tRebindMutCalls shoFields [("update", 0)] []
    (tRetypeExtWriters [("update", 0)] shoAbsorb)).erase ==
  .seq (.assign "sho" (.app "struct_update#Sho#0#2"
    [.var "sho", .app "update" [.borrow (.app ".hasher" [.var "sho"]), .var "x"]])) (.var "sho")
#guard match tRetypeExtWriters [("update", 0)] shoAbsorb with
  | .mk (.seq (.mk (.app _ _) ty) _) _ => ty == .adt "Hasher" []
  | _ => false
#guard tDroppedMutCalls [] shoFields [("update", 0)] [] shoAbsorb == []

/-! ### External callees with a value result

`self.keys.insert(h, k);` (Bertie, `KeySchedule::set` of `TLSkeyscheduler`) calls
`HashMap::insert`, which has no definition in the export, returns the key's
previous value and writes through its receiver, the field place `self.keys`.
`externalTupleWriteTable` makes it a tuple-form write-back function; the field
place is read into a local, the call writes the local back from `_wb.1` and
drops `_wb.0`, and `self` is rebound to its field update. The map type
`HashMap<K, V>` is the entry sequence `Vec<(K, V)>`. -/

/-- The struct `TLSkeyscheduler`. -/
def ksTy : ImpType := .adt "TLSkeyscheduler" []

/-- The entry sequence of a `HashMap<i64, i64>`. -/
def ksMapTy : ImpType := .adt "Vec" [.tuple [.int, .int]]

/-- The fields of `TLSkeyscheduler`. -/
def ksFields : StructFieldNames := [("TLSkeyscheduler", ["keys"])]

/-- `fn set(&mut self, h, k)`. -/
def ksSetSig : FnTypeInfo := ⟨[("self", .ref ksTy true), ("h", .int), ("k", .int)], .unit⟩

/-- `self.keys.insert(h, k);` -/
def ksSetBody : TExpr :=
  let self : TExpr := .mk (.var "self") (.ref ksTy true)
  let place : TExpr := .mk (.app ".keys" [.mk (.deref self) ksTy]) ksMapTy
  .mk (.seq (.mk (.app "HashMap_insert" [.mk (.borrow place) (.ref ksMapTy true),
      .mk (.var "h") .unknown, .mk (.var "k") .unknown]) (.option .int))
    (.mk .unitVal .unit)) .unit

-- `std::collections::HashMap<K, V, S>` is `Vec<(K, V)>`; another `HashMap` is kept.
#guard HaxAdapter.hashMapAsEntries "std" "HashMap" [.int, .int, .adt "RandomState" []] ==
  ksMapTy
#guard HaxAdapter.hashMapAsEntries "mycrate" "HashMap" [.int] == .adt "HashMap" [.int]

-- The call heads of `HashMap::insert` and `Option::take`; `Vec::insert` and
-- `Iterator::take` keep their short names.
#guard HaxAdapter.stdMethodHead "std" ["collections", "hash", "map", "Impl", "insert"]
  "insert" == some "HashMap_insert"
#guard HaxAdapter.stdMethodHead "core" ["option", "Impl", "take"] "take" == some "Option_take"
#guard HaxAdapter.stdMethodHead "alloc" ["vec", "Impl", "insert"] "insert" == none
#guard HaxAdapter.stdMethodHead "core" ["iter", "traits", "iterator", "Iterator", "take"]
  "take" == none

-- `HashMap_insert` is a tuple-form write-back function of position 0 with a value.
#guard externalTupleWriteTable [("set", ksSetBody)] == [("HashMap_insert", [0], true)]
#guard externalWriteTable [("set", ksSetBody)] == []

-- Without the tuple entry the call is dropped; with it, after localization, it is not.
#guard tDroppedMutCalls [("set", ksSetSig)] ksFields [] [] ksSetBody ==
  [("HashMap_insert", [0])]
#guard (externalTupleWriteback ksFields [("set", ksSetBody)]).2.map
    (fun (_, te) =>
      tDroppedMutCalls [("set", ksSetSig)] ksFields [] [("HashMap_insert", [0], true)] te) ==
  [[]]

-- The call site: the field read into `_wbfld0`, written back from `_wb.1`, and `self`
-- rebound to its field update.
#guard (let w := externalTupleWriteback ksFields [("set", ksSetBody)]
    w.2.map fun (n, te) => (n, (tRebindMutCalls ksFields [] w.1 te).erase)) ==
  [("set", .seq (.letBind "_wbfld0" (.app ".keys" [.deref (.var "self")])
    (.letBind "_wb" (.app "HashMap_insert" [.borrow (.var "_wbfld0"), .var "h", .var "k"])
      (.seq (.assign "_wbfld0" (.proj (.var "_wb") 1))
        (.assign "self" (.app "struct_update#TLSkeyscheduler#0#1"
          [.var "self", .var "_wbfld0"]))))) .unitVal)]

-- The call is typed as the pair of its result and the map.
#guard (externalTupleWriteback ksFields [("set", ksSetBody)]).2.all fun (_, te) =>
  match te with
  | .mk (.seq (.mk (.letBind _ _ (.mk (.seq (.mk (.app _ _) ty) _) _)) _) _) _ =>
    ty == .tuple [.option .int, ksMapTy]
  | _ => false

-- `set` writes back `self`.
#guard (let w := externalTupleWriteback ksFields [("set", ksSetBody)]
    mutWriteFnsExt ksFields [("set", ksSetSig)] w.2 [] w.1) == [("set", [0], ["self"], false)]

/-- `let s = self.keys.take(); s`: `Option::take` on a field place, as a `let` value. -/
def takeField : TExpr :=
  let self : TExpr := .mk (.var "self") (.ref ksTy true)
  let place : TExpr := .mk (.app ".keys" [.mk (.deref self) ksTy]) (.option .int)
  .mk (.letBind "s" (.mk (.app "Option_take" [.mk (.borrow place) (.ref (.option .int) true)])
    (.option .int)) (.mk (.var "s") (.option .int))) (.option .int)

-- `Option_take` is a tuple-form entry; the call is not dropped and rebinds `self`.
#guard (let w := externalTupleWriteback ksFields [("w", takeField)]
    (w.1, w.2.map fun (_, te) => tDroppedMutCalls [] ksFields [] w.1 te,
      w.2.map fun (_, te) => tAssignedVars (tRebindMutCalls ksFields [] w.1 te))) ==
  ([("Option_take", [0], true)], [[]], [["_wbfld0", "self"]])

/-! ### User-defined callees with a `&mut` parameter beside a value result

Bertie's key schedule passes `ks: &mut TLSkeyscheduler` to functions that
return a `Result` (`derive_app_keys(…, ks)`, `&mut` at position 4). A callee
that writes its `&mut` parameter is a tuple-form write-back function at any
parameter position and with several `&mut` parameters; a callee that only
reads it (`derive_aead_key_iv`) has nothing to write back
(`mutReadOnlyTable`). An external callee with result `()` and two `&mut`
arguments (`rng.fill_bytes(&mut buf)`) is a tuple-form entry without a value.
A write-back call in a branch of a `let`-bound `if` (`let h = if … { k } else
{ &no_psk(ks, ha) }`) is bound in the branch (`tHoistMutCalls`) and the
written variable threaded out of the join (`tThreadLetJoins`). -/

/-- The key schedule `KS`. -/
def wbKsTy : ImpType := .adt "KS" []

/-- `&mut KS`. -/
def wbKsMut : ImpType := .ref wbKsTy true

/-- The variable `n` at type `t`. -/
def wbVar (n : String) (t : ImpType) : TExpr := .mk (.var n) t

/-- `fn derive(h: i64, ks: &mut KS) -> i64`. -/
def wbDeriveSig : FnTypeInfo := ⟨[("h", .int), ("ks", wbKsMut)], .int⟩

/-- `*ks = upd(ks, h); h`. -/
def wbDeriveBody : TExpr :=
  .mk (.seq (.mk (.assign "ks" (.mk (.app "upd" [wbVar "ks" wbKsMut, wbVar "h" .int]) wbKsTy))
    .unit) (wbVar "h" .int)) .int

/-- `let r = derive(3, &mut ks); r`. -/
def wbDeriveCaller : TExpr :=
  .mk (.letBind "r" (.mk (.app "derive" [.mk (.lit (.int 3)) .int,
    .mk (.borrow (wbVar "ks" wbKsTy)) wbKsMut]) .int) (wbVar "r" .int)) .int

-- `derive` writes back its parameter at position 1 beside its value; the caller binds
-- the pair, rebinds `ks` from component 1 and `r` from component 0.
#guard mutWriteFns [] [("derive", wbDeriveSig)] [("derive", wbDeriveBody)] ==
  [("derive", [1], ["ks"], true)]
#guard (tRebindMutCalls [] [] [("derive", [1], true)] wbDeriveCaller).erase ==
  .letBind "_wb" (.app "derive" [.lit (.int 3), .borrow (.var "ks")])
    (.seq (.assign "ks" (.proj (.var "_wb") 1))
      (.letBind "r" (.proj (.var "_wb") 0) (.var "r")))
#guard tDroppedMutCalls [("derive", wbDeriveSig)] [] [] [("derive", [1], true)]
  wbDeriveCaller == []

/-- `&mut i64`. -/
def wbIntMut : ImpType := .ref .int true

/-- `fn swap2(a: &mut i64, b: &mut i64) -> i64`. -/
def wbSwapSig : FnTypeInfo := ⟨[("a", wbIntMut), ("b", wbIntMut)], .int⟩

/-- `*a = *b; *b = 0; 1`. -/
def wbSwapBody : TExpr :=
  .mk (.seq (.mk (.assign "a" (wbVar "b" .int)) .unit)
    (.mk (.seq (.mk (.assign "b" (.mk (.lit (.int 0)) .int)) .unit)
      (.mk (.lit (.int 1)) .int)) .int)) .int

/-- `let r = swap2(&mut x, &mut y); r`. -/
def wbSwapCaller : TExpr :=
  .mk (.letBind "r" (.mk (.app "swap2" [.mk (.borrow (wbVar "x" .int)) wbIntMut,
    .mk (.borrow (wbVar "y" .int)) wbIntMut]) .int) (wbVar "r" .int)) .int

-- Both `&mut` parameters are written back beside the value: `x` from component 1,
-- `y` from component 2.
#guard mutWriteFns [] [("swap2", wbSwapSig)] [("swap2", wbSwapBody)] ==
  [("swap2", [0, 1], ["a", "b"], true)]
#guard (tRebindMutCalls [] [] [("swap2", [0, 1], true)] wbSwapCaller).erase ==
  .letBind "_wb" (.app "swap2" [.borrow (.var "x"), .borrow (.var "y")])
    (.seq (.assign "x" (.proj (.var "_wb") 1))
      (.seq (.assign "y" (.proj (.var "_wb") 2))
        (.letBind "r" (.proj (.var "_wb") 0) (.var "r"))))
#guard tDroppedMutCalls [("swap2", wbSwapSig)] [] [] [("swap2", [0, 1], true)]
  wbSwapCaller == []

/-- `fn rd(h: i64, ks: &mut KS) -> i64 { get(&*ks, h) }`: `ks` is only read. -/
def wbReadBody : TExpr :=
  .mk (.letBind "ks" (wbVar "ks" wbKsMut)
    (.mk (.app "get" [wbVar "ks" (.ref wbKsTy false), wbVar "h" .int]) .int)) .int

/-- `let k2 = ks; get(&*k2, h)`: the reference moves into a local. -/
def wbMoveBody : TExpr :=
  .mk (.letBind "k2" (wbVar "ks" wbKsMut)
    (.mk (.app "get" [wbVar "k2" (.ref wbKsTy false), wbVar "h" .int]) .int)) .int

/-- `let r = rd(1, &mut ks); r`. -/
def wbReadCaller : TExpr :=
  .mk (.letBind "r" (.mk (.app "rd" [.mk (.lit (.int 1)) .int,
    .mk (.borrow (wbVar "ks" wbKsTy)) wbKsMut]) .int) (wbVar "r" .int)) .int

/-- `ch(h, ks) = rd(h, ks)`: passes `ks` on to the read-only parameter of `rd`. -/
def wbChainBody : TExpr :=
  .mk (.app "rd" [wbVar "h" .int, wbVar "ks" wbKsMut]) .int

-- `rd` writes nothing back, and its parameter at position 1 is read-only; a moved
-- reference is not. `ch` is read-only through `rd`, one round later. A call of `rd`
-- is a dropped call only without the read-only table.
#guard mutWriteFns [] [("rd", wbDeriveSig)] [("rd", wbReadBody)] == []
#guard mutReadOnlyTable [("rd", wbDeriveSig)] [] [("rd", wbReadBody)] [] []
  (mutWriteCandidates [("rd", wbDeriveSig)]) == [("rd", [1])]
#guard mutReadOnlyTable [("rd", wbDeriveSig)] [] [("rd", wbMoveBody)] [] []
  (mutWriteCandidates [("rd", wbDeriveSig)]) == []
#guard mutReadOnlyTable [("rd", wbDeriveSig), ("ch", wbDeriveSig)] []
  [("ch", wbChainBody), ("rd", wbReadBody)] [] []
  (mutWriteCandidates [("rd", wbDeriveSig), ("ch", wbDeriveSig)]) == [("rd", [1]), ("ch", [1])]
#guard tDroppedMutCalls [("rd", wbDeriveSig)] [] [] [] wbReadCaller == [("rd", [1])]
#guard tDroppedMutCalls [("rd", wbDeriveSig)] [] [] [] wbReadCaller [("rd", [1])] == []

/-- The generator type `Rng`. -/
def wbRngTy : ImpType := .adt "Rng" []

/-- `[u8; 32]`, as an array of integers. -/
def wbBufTy : ImpType := .array .int 32

/-- `rng.fill_bytes(&mut buf);` with `rng: &mut Rng`. -/
def wbFillCall : TExpr :=
  .mk (.seq (.mk (.app "fill_bytes" [wbVar "rng" (.ref wbRngTy true),
    .mk (.borrow (wbVar "buf" wbBufTy)) (.ref wbBufTy true)]) .unit) (.mk .unitVal .unit)) .unit

-- `fill_bytes` is a tuple-form entry of positions 0 and 1 without a value; the call
-- rebinds `rng` and `buf` and has the type of the pair of their new values.
#guard externalTupleWriteTable [("f", wbFillCall)] == [("fill_bytes", [0, 1], false)]
#guard externalWriteTable [("f", wbFillCall)] == []
#guard (let w := externalTupleWriteback [] [("f", wbFillCall)]
    w.2.map fun (_, te) => ((tRebindMutCalls [] [] w.1 te).erase,
      tDroppedMutCalls [] [] [] w.1 te)) ==
  [(.letBind "_wb" (.app "fill_bytes" [.var "rng", .borrow (.var "buf")])
      (.seq (.assign "rng" (.proj (.var "_wb") 0))
        (.seq (.assign "buf" (.proj (.var "_wb") 1)) .unitVal)), [])]
#guard match (externalTupleWriteback [] [("f", wbFillCall)]).2 with
  | [(_, .mk (.seq (.mk (.app _ _) ty) _) _)] => ty == ImpType.tuple [wbRngTy, wbBufTy]
  | _ => false

/-- `fn np(ks: &mut KS) -> i64`. -/
def wbNoPskSig : FnTypeInfo := ⟨[("ks", wbKsMut)], .int⟩

/-- `let h = if c { k } else { &np(&mut ks) }; use(h, ks)`. -/
def wbBranchCall : TExpr :=
  .mk (.letBind "h" (.mk (.ifThenElse (wbVar "c" .bool) (wbVar "k" .int)
      (.mk (.borrow (.mk (.app "np" [.mk (.borrow (wbVar "ks" wbKsTy)) wbKsMut]) .int))
        (.ref .int false))) .int)
    (.mk (.app "use" [wbVar "h" .int, wbVar "ks" wbKsTy]) .int)) .int

-- The call in the branch is dropped as written and bound in its branch after the
-- hoist; the rebound `ks` leaves the join in `_mtup` beside the value of `h`.
#guard tDroppedMutCalls [("np", wbNoPskSig)] [] [] [("np", [0], true)] wbBranchCall ==
  [("np", [0])]
#guard tDroppedMutCalls [("np", wbNoPskSig)] [] [] [("np", [0], true)]
  (tHoistMutCalls [("np", wbNoPskSig)] wbBranchCall) == []
#guard (tThreadLetJoins true (tRebindMutCalls [] [] [("np", [0], true)]
    (tHoistMutCalls [("np", wbNoPskSig)] wbBranchCall))).erase ==
  .letBind "_mtup"
    (.ifThenElse (.var "c") (.tuple [.var "k", .var "ks"])
      (.letBind "_wb" (.app "np" [.borrow (.var "ks")])
        (.seq (.assign "ks" (.proj (.var "_wb") 1))
          (.letBind "_mutcall" (.proj (.var "_wb") 0)
            (.tuple [.borrow (.var "_mutcall"), .var "ks"])))))
    (.letBind "h" (.proj (.var "_mtup") 0)
      (.letBind "ks" (.proj (.var "_mtup") 1)
        (.app "use" [.var "h", .var "ks"])))

/-- `update(&mut a[i], x)`: an element place, which no write-back covers. -/
def elemExtWrite : TExpr :=
  let hTy : ImpType := .adt "Hasher" []
  let place : TExpr :=
    .mk (.app "index_mut" [.mk (.var "a") (.array hTy 4), .mk (.var "i") .int]) hTy
  .mk (.app "update" [.mk (.borrow place) (.ref hTy true), .mk (.var "x") .unknown]) .unit

-- An element place stays refused: `update` is not an external writer.
#guard externalWriteTable [("absorb_elem", elemExtWrite)] == []

/-- Two structs declaring a field `h`. -/
def shaFields : StructFieldNames := [("Sha", ["h", "buf"]), ("Toy", ["h"])]

/-- `compress(&mut state.h, block)` with `state : Sha`. -/
def compressField : TExpr :=
  let shaTy : ImpType := .adt "Sha" []
  let place : TExpr := .mk (.app ".h" [.mk (.var "state") shaTy]) (.array (.uint .w32) 8)
  .mk (.app "compress" [.mk (.borrow place) (.ref (.array (.uint .w32) 8) true),
    .mk (.var "block") .unknown]) .unit

-- By name the field does not resolve, so the call is reported.
#guard tDroppedMutCalls [] shaFields [("compress", 0)] [] compressField == [("compress", [0])]

-- Qualified by the type of `state`, the call rebinds `state`, and the
-- projection is renamed `Sha.h`.
#guard tDroppedMutCalls [] shaFields [("compress", 0)] []
    (tQualifyWritebackFields shaFields compressField) == []
#guard (tUnqualifyFieldHeads (tRebindMutCalls shaFields [("compress", 0)] []
    (tQualifyWritebackFields shaFields compressField))).erase ==
  .assign "state" (.app "struct_update#Sha#0#2" [.var "state",
    .app "compress" [.borrow (.app "Sha.h" [.var "state"]), .var "block"]])

/-! ## A `Vec` element compound assignment, a `return` in a write-back function,
    and a trait method named like a local function

* `data[k] ^= v` for `data : Vec<u8>` (SoftSpoken `xor_reduce`): the place
  `*index_mut(&mut data, k)` is read as `index data k` typed `u8`, not with the
  call's type `&mut u8`, so the combined value `BitXor#8(data[k], v)` passes no
  `&mut` argument.
* `return e` in a value-returning write-back function (`hkdf_sha256_expand`,
  which returns `Err` early) returns `(e, okm)`, as its tail does
  (`tReturnMutParamsAtReturns`).
* `ops.finish_login()` on `ops : O` with `O: OpaqueLoginOps`, in a crate that
  also defines a function `finish_login` (OPAQUE): the trait method is named
  `OpaqueLoginOps_finish_login`, so the call does not reach the function. -/

open Lean in
/-- `data[k] ^= v` for `data : Vec<u8>`, with the `index_mut` call typed
    `&mut u8`. -/
def vecByteXorAssign : TExpr :=
  let u8Ty := Json.mkObj [("Uint", Json.str "U8")]
  let borrowData := haxNodeT (refMutTyJson vecTyJson)
    (Json.mkObj [("Borrow", Json.mkObj [("arg", haxVarRef "data")])])
  let indexMutFn := haxFnJson "core"
    [defIdSeg "TypeNs" "ops", defIdSeg "TypeNs" "index", defIdSeg "TypeNs" "IndexMut",
     defIdSeg "ValueNs" "index_mut"]
  let call := haxNodeT (refMutTyJson u8Ty) (Json.mkObj [("Call", Json.mkObj [
    ("fun", indexMutFn), ("args", Json.arr #[borrowData, haxVarRef "k"])])])
  let elem := haxNodeT u8Ty (Json.mkObj [("Deref", Json.mkObj [("arg", call)])])
  parseOram (assignOpJson "BitXorAssign" elem (haxVarRef "v"))

-- The write rebinds `data`, and no call passes a `&mut` argument.
#guard match vecByteXorAssign.erase with
  | .assign "data" (.app "array_update" [.var "data", .var "k", _]) => true
  | _ => false
#guard tDroppedMutCalls [] [] [] [] vecByteXorAssign == []

/-- `if bad { return err }; tail` in a function writing back `okm`. -/
def earlyErrBody : TExpr :=
  .mk (.seq
    (.mk (.ifThenElse (.mk (.var "bad") .bool)
      (.mk (.earlyReturn (.mk (.var "err") .unknown)) .unknown) (.mk .unitVal .unit)) .unit)
    (.mk (.var "ok") .unknown)) .unknown

-- Both exits carry `okm`: the `return` by `tReturnMutParamsAtReturns`, the tail
-- by `tReturnMutParams`.
#guard (tReturnMutParams ["okm"] true (tReturnMutParamsAtReturns ["okm"] true earlyErrBody)).erase
  == .seq (.ifThenElse (.var "bad") (.earlyReturn (.tuple [.var "err", .var "okm"])) .unitVal)
      (.tuple [.var "ok", .var "okm"])

open Lean in
/-- The `DefId` of the method `finish_login` declared by the trait
    `typestate_fsm::OpaqueLoginOps`. -/
def traitMethodDefIdJson : Json :=
  let segs := [defIdSeg "TypeNs" "typestate_fsm", defIdSeg "TypeNs" "OpaqueLoginOps",
    defIdSeg "ValueNs" "finish_login"]
  let parent := Json.mkObj [("contents", Json.mkObj [("value", Json.mkObj [
    ("krate", Json.str "opaque_hax"), ("kind", Json.str "Trait"),
    ("path", Json.arr (segs.take 2).toArray)])])]
  Json.mkObj [("krate", Json.str "opaque_hax"), ("kind", Json.str "AssocFn"),
    ("path", Json.arr segs.toArray), ("parent", parent)]

-- With a local function `finish_login`, the trait method is qualified by its
-- trait; without one, it keeps its short name.
#guard HaxAdapter.extractDefIdName traitMethodDefIdJson []
    { krates := ["opaque_hax"], fnNames := ["finish_login"] } == "OpaqueLoginOps_finish_login"
#guard HaxAdapter.extractDefIdName traitMethodDefIdJson []
    { krates := ["opaque_hax"], fnNames := [] } == "finish_login"

/-! ## Enum variants named like structs, write-back tuple bindings, tail loops
    of a different accumulator shape, and builtin writes of a parameter

* `LoginOutcome::Aborted(Aborted)` (OPAQUE typestate): the variant is written
  `LoginOutcome::Aborted`, which renders as the constructor
  `LoginOutcome.Aborted`, not the struct `Aborted`.
* `let v := _wb.2; let r := _wb.1` after a tuple-form call (SLH-DSA
  `let sig = wots_sign(…, &mut wots_adrs)`) binds the components out of order;
  it is not collapsed to the pattern `let (v, r) := call`, which would swap
  them.
* A `while` loop, or a `for` loop carrying more accumulators, at the tail of a
  `for` body with one accumulator (SoftSpoken `xor_reduce`,
  `pprf_reconstruct`): the tail returns the outer accumulator.
* A parameter written only by `copy_from_slice` into a range of it
  (`hkdf_sha256_expand`'s `okm`): with the builtin table in the write-back
  analysis its function is a write-back function. -/

open Lean in
/-- `LoginOutcome::Aborted(Aborted)`: the variant of the enum
    `typestate_fsm::LoginOutcome` applied to a value of the struct `Aborted`. -/
def abortedVariantJson : Json :=
  let segs := [defIdSeg "TypeNs" "typestate_fsm", defIdSeg "TypeNs" "LoginOutcome"]
  let parent := Json.mkObj [("contents", Json.mkObj [("value", Json.mkObj [
    ("krate", Json.str "opaque_hax"), ("kind", Json.str "Enum"),
    ("path", Json.arr segs.toArray)])])]
  let variant := Json.mkObj [("krate", Json.str "opaque_hax"), ("kind", Json.str "Variant"),
    ("path", Json.arr (segs ++ [defIdSeg "TypeNs" "Aborted"]).toArray), ("parent", parent)]
  let abortedTy := Json.mkObj [("Adt", Json.mkObj [
    ("def_id", mkDefIdJson "opaque_hax" [defIdSeg "TypeNs" "typestate_fsm",
      defIdSeg "TypeNs" "Aborted"]),
    ("generic_args", Json.arr #[])])]
  let inner := haxNodeT abortedTy (Json.mkObj [("VarRef", Json.mkObj [
    ("id", Json.mkObj [("name", Json.str "a")])])])
  haxNode (Json.mkObj [("Adt", Json.mkObj [("info", Json.mkObj [("variant", variant)]),
    ("fields", Json.arr #[Json.mkObj [("value", inner)]])])])

-- The construction's head is the qualified variant.
#guard (parseT abortedVariantJson).erase == .app "LoginOutcome::Aborted" [.var "a"]

/-- The write-back binding chain `let v := _wb.2; let r := _wb.0; body`. -/
def wbChain : ImpExpr :=
  .letBind "v" (.app "::proj::.2" [.var "_wb"]) (.letBind "r" (.proj (.var "_wb") 0) (.var "body"))

-- Out of order: no tuple pattern. In order: the pattern `(r, v)`.
#guard (extractTupleDestr "_wb" wbChain).isNone
#guard extractTupleDestr "_wb"
    (.letBind "r" (.proj (.var "_wb") 0) (.letBind "v" (.app "::proj::.2" [.var "_wb"]) (.var "b")))
  == some (["r", "v"], .var "b")

-- A tail `while` loop is followed by the outer accumulator.
#guard wrapTailFoldForOuterAccs ["data"] (.whileFold (.lit (.bool true)) (.var "w")) ==
  .seq (.whileFold (.lit (.bool true)) (.var "w")) (.var "data")

/-- A `for` loop carrying `sib_idx` and `leaves`. -/
def twoAccFold : ImpExpr :=
  .forFold "i" (.lit (.int 0)) (.var "q")
    (.seq (.seq (.letBind "sib_idx" (.app "Add" [.var "sib_idx", .lit (.int 1)]) (.var "sib_idx"))
        .unitVal)
      (.seq (.letBind "leaves" (.app "array_update" [.var "leaves", .var "i", .var "s"])
        (.var "leaves")) .unitVal))

-- At the tail of a `for` body carrying `leaves` alone, it is destructured and
-- `leaves` is returned.
#guard match wrapTailFoldForOuterAccs ["leaves"] twoAccFold with
  | .letBind "_innerTuple" _ _ => true
  | _ => false

/-- `fn fill(okm: &mut [u8], src: &[u8], n: usize)`. -/
def fillSig : FnTypeInfo :=
  ⟨[("okm", .ref (.slice (.uint .w8)) true), ("src", .unknown), ("n", .int)], .unit⟩

/-- `okm[0..n].copy_from_slice(src)`. -/
def fillBody : TExpr :=
  let okm : TExpr := .mk (.var "okm") (.ref (.slice (.uint .w8)) true)
  let range : TExpr := .mk (.app "Range" [.mk (.lit (.int 0)) .int, .mk (.var "n") .int]) .unknown
  let place : TExpr := .mk (.app "index_mut" [.mk (.borrow (.mk (.deref okm) .unknown)) .unknown,
    range]) .unknown
  .mk (.app "copy_from_slice" [.mk (.borrow (.mk (.deref place) .unknown))
    (.ref (.slice (.uint .w8)) true), .mk (.var "src") .unknown]) .unit

-- With the builtin table, `fill` writes back `okm`; without it, it does not.
#guard mutWriteFnsExt [] [("fill", fillSig)] [("fill", fillBody)] builtinWriteTable ==
  [("fill", [0], ["okm"], false)]
#guard mutWriteFns [] [("fill", fillSig)] [("fill", fillBody)] == []

/-! ### Unit structs

A struct the crate defines with no fields (`pub struct HkdfOutputTooLong;`) is
emitted as a fieldless `structure HkdfOutputTooLong_T` and the definition
`HkdfOutputTooLong : HkdfOutputTooLong_T`, never as an `opaque` type with its
value a `Deps` field. The struct parser reads the `Unit` variant data and the
empty `Tuple` variant data as a struct with no fields. -/

section UnitStructs

open Lean

/-- A hax `Struct` item named `name` whose variant data is `variantData`. -/
def structItemJson (name : String) (variantData : Json) : Json :=
  Json.mkObj [("kind", Json.mkObj [("Struct", Json.arr
    #[Json.arr #[Json.str name, Json.null], Json.null, variantData])])]

/-- `pub struct HkdfOutputTooLong;`. -/
def unitStructJson : Json :=
  structItemJson "HkdfOutputTooLong" (Json.mkObj [("Unit", Json.arr #[Json.null, Json.null])])

/-- `pub struct Empty();`. -/
def emptyTupleStructJson : Json :=
  structItemJson "Empty" (Json.mkObj [("Tuple", Json.arr #[Json.arr #[], Json.null])])

#guard (HaxAdapter.parseStructDefsFromJson (Json.arr #[unitStructJson, emptyTupleStructJson])).map
  (fun si => (si.name, si.fields.length)) == [("HkdfOutputTooLong", 0), ("Empty", 0)]

/-- The unit struct `HkdfOutputTooLong` as a type. -/
def unitStructTy : ImpType := .adt "HkdfOutputTooLong" []

/-- `fn expand(n: usize) -> Result<(), HkdfOutputTooLong> { Err(HkdfOutputTooLong) }`
    after the adapter: the construction is the nullary call of the struct's
    name. -/
def unitStructErrFn : TExpr :=
  .mk (.letBind "n" (.mk (.var "n") .int)
    (.mk (.app "Err" [.mk (.app "HkdfOutputTooLong" []) unitStructTy])
      (.result .unit unitStructTy))) (.result .unit unitStructTy)

/-- The emitted file of a crate defining the unit struct and `expand`. -/
def unitStructFile : String :=
  toLeanCertifiedFileTyped [("expand", unitStructErrFn)] "Test"
    [("HkdfOutputTooLong", [])] []

#guard ((unitStructFile.splitOn
  "structure HkdfOutputTooLong_T where\n  deriving Inhabited, BEq, Repr\n").length) == 2
#guard ((unitStructFile.splitOn
  "def HkdfOutputTooLong : HkdfOutputTooLong_T := {}").length) == 2
-- No `opaque` for the crate-defined type, and no `Deps` field for its value.
#guard ((unitStructFile.splitOn "opaque HkdfOutputTooLong").length) == 1
#guard ((unitStructFile.splitOn "\n  HkdfOutputTooLong :").length) == 1
-- A type the crate does not define stays `opaque` (with its `inhabitant` beside it).
#guard ((toLeanCertifiedFileTyped [("expand", unitStructErrFn)] "Test" [] []).splitOn
  ("opaque HkdfOutputTooLong_T.impl : (α : Type) × α := ⟨PUnit, ⟨⟩⟩\n" ++
    "def HkdfOutputTooLong_T : Type := HkdfOutputTooLong_T.impl.1\n")).length == 2

/-! ### Tuple structs

A tuple struct with exactly one field is a newtype. A tuple struct with several
fields is a struct with the positional fields `0`, `1`, …, all of them kept;
its constructor binds them as `«0»`, `«1»`, …. -/

/-- A positional field `idx` of type `u32`. -/
def tupleFieldJson (idx : String) : Json :=
  Json.mkObj [("ident", Json.arr #[Json.str idx, Json.null]),
    ("ty", Json.mkObj [("value", Json.mkObj [("Uint", Json.str "U32")])])]

/-- `pub struct W(u32);`. -/
def newtypeStructJson : Json :=
  structItemJson "W" (Json.mkObj [("Tuple",
    Json.arr #[Json.arr #[tupleFieldJson "0"], Json.null])])

/-- `pub struct Pair(u32, u32);`. -/
def pairStructJson : Json :=
  structItemJson "Pair" (Json.mkObj [("Tuple",
    Json.arr #[Json.arr #[tupleFieldJson "0", tupleFieldJson "1"], Json.null])])

-- The one-field tuple struct is a newtype and not a struct.
#guard (HaxAdapter.buildNewtypeMap (Json.arr #[newtypeStructJson])).map (·.1) == ["W"]
#guard (HaxAdapter.parseStructDefsFromJson (Json.arr #[newtypeStructJson])).isEmpty
-- The two-field tuple struct is a struct with both fields and not a newtype.
#guard (HaxAdapter.buildNewtypeMap (Json.arr #[pairStructJson])).isEmpty
#guard (HaxAdapter.parseStructDefsFromJson (Json.arr #[pairStructJson])).map
  (fun si => (si.name, si.fields.map (·.name))) == [("Pair", ["0", "1"])]

/-- The struct metadata of `Pair`. -/
def pairMeta : StructMeta :=
  (HaxAdapter.parseStructDefsFromJson (Json.arr #[pairStructJson])).map fun si =>
    (si.name, si.fields.map fun fi => (fi.name, fi.typeTag, fi.impType))

/-- `fn swap(p: Pair) -> Pair { Pair(p.1, p.0) }`. -/
def pairSwapFn : TExpr :=
  let pairTy : ImpType := .adt "Pair" []
  let p : TExpr := .mk (.var "p") pairTy
  .mk (.letBind "p" p
    (.mk (.app "Pair" [.mk (.app ".1" [p]) (.uint .w32), .mk (.app ".0" [p]) (.uint .w32)])
      pairTy)) pairTy

/-- The emitted file of a crate defining `Pair` and `swap`. -/
def pairFile : String :=
  toLeanCertifiedFileTyped [("swap", pairSwapFn)] "Test" pairMeta []

#guard ((pairFile.splitOn "def Pair («0» : ").length) == 2
#guard ((pairFile.splitOn " := («0», «1»)").length) == 2
#guard ((pairFile.splitOn "opaque Pair").length) == 1
-- Both positional projections are emitted, at the first and second component.
#guard ((pairFile.splitOn "0» (x : Pair_T) := x.1\n").length) == 2
#guard ((pairFile.splitOn "1» (x : Pair_T) := x.2\n").length) == 2

/-- `fn zero() -> i64 { 0 }`, a function without a struct. -/
def zeroFn : TExpr := .mk (.lit (.int 0)) .int

/-- `fn digest(x: u32) -> u32 { hash(x) }`, a call of the unresolved method `hash`. -/
def digestFn : TExpr :=
  let x : TExpr := .mk (.var "x") (.uint .w32)
  .mk (.letBind "x" x (.mk (.app "hash" [x]) (.uint .w32))) (.uint .w32)

/-- The functions `swap`, `zero` and `digest` over `Pair`. -/
def pairZeroDigestDefs : List (String × TExpr) :=
  [("swap", pairSwapFn), ("zero", zeroFn), ("digest", digestFn)]

/-- The emitted file of `pairZeroDigestDefs` under the two printer flags. -/
def pairFileFlags (structTuples traitHeads : Bool) : String :=
  toLeanCertifiedFileTyped pairZeroDigestDefs "Test" pairMeta []
    (structTuples := structTuples) (traitHeads := traitHeads)

-- With both flags off, the file has neither the struct-as-tuple literals nor the
-- `Deps` heads, and it is the file printed without the flags.
#guard pairFileFlags false false == toLeanCertifiedFileTyped pairZeroDigestDefs "Test" pairMeta []
#guard ((pairFileFlags false false).splitOn "_texprS").length == 1
#guard ((pairFileFlags false false).splitOn "_impExprS").length == 1
#guard ((pairFileFlags false false).splitOn "_depsHeads").length == 1
#guard ((pairFile.splitOn "_texprS").length) == 1
-- `--struct-tuples`: the struct function `swap` has its rewritten literals, with
-- both refinement premises true; `zero` and `digest`, without a struct, have none.
#guard ((pairFileFlags true false).splitOn "def swap_texprS : TExpr :=").length == 2
#guard ((pairFileFlags true false).splitOn
  "def swap_impExprS : ImpExpr :=\n  (.letBind \"p\" (.var \"p\") (.tuple [(.proj (.var \"p\") 1), (.proj (.var \"p\") 0)]))").length == 2
#guard ((pairFileFlags true false).splitOn "example : swap_texprS.erase = swap_impExprS := rfl").length == 2
#guard ((pairFileFlags true false).splitOn
  "reserved name \"struct#t\": noVarRef = true, spineStructOk = true").length == 2
#guard ((pairFileFlags true false).splitOn "zero_texprS").length == 1
#guard ((pairFileFlags true false).splitOn "digest_texprS").length == 1
#guard ((pairFileFlags true false).splitOn "_depsHeads").length == 1
-- `--trait-heads`: one literal listing the `Deps` head `hash`.
#guard ((pairFileFlags false true).splitOn
  "def Test_depsHeads : List String :=\n  [\"hash\"]\n").length == 2
#guard ((pairFileFlags false true).splitOn "_texprS").length == 1

/-! ### Declassification heads

`fn open(acc: U8, r: &U8) -> bool { acc.declassify() == r.declassify_ref() }`, with
`U8` a local secret newtype, calls the inherent methods `U8_declassify` and
`U8_declassify_ref`; `digest` calls `hash`, which is not a declassification. -/

/-- `fn open(acc: U8, r: &U8) -> bool { acc.declassify() == r.declassify_ref() }`. -/
def declassifyOpenFn : TExpr :=
  let u8 : ImpType := .adt "U8" []
  let acc : TExpr := .mk (.var "acc") u8
  let r : TExpr := .mk (.var "r") u8
  .mk (.letBind "acc" acc (.mk (.letBind "r" r
    (.mk (.app "Eq" [.mk (.app "U8_declassify" [acc]) (.uint .w8),
      .mk (.app "U8_declassify_ref" [r]) (.uint .w8)]) .bool)) .bool)) .bool

/-- The functions `open` and `digest`. -/
def declassifyDefs : List (String × TExpr) :=
  [("open", declassifyOpenFn), ("digest", digestFn)]

/-- The emitted file of `declassifyDefs` with and without `--keep-declassify`. -/
def declassifyFile (keep : Bool) : String :=
  toLeanCertifiedFileTyped declassifyDefs "Test" [] [] (keepDeclassify := keep)

-- Without the flag the file is the file printed without it, and the literals keep the
-- method heads and contain no head `declassify`.
#guard declassifyFile false == toLeanCertifiedFileTyped declassifyDefs "Test" [] []
#guard ((declassifyFile false).splitOn ".app \"declassify\" [").length == 1
#guard ((declassifyFile false).splitOn ".app \"U8_declassify\" [").length == 3
#guard ((declassifyFile false).splitOn ".app \"U8_declassify_ref\" [").length == 3
-- `--keep-declassify`: the two declassifications of `open` carry the head `declassify` with
-- their one argument, in the `ImpExpr` literal and in the `TExpr` literal; the call of `hash`
-- is unchanged, and so is every part of the file before the literals.
#guard ((declassifyFile true).splitOn
  "(.app \"Eq\" [(.app \"declassify\" [(.var \"acc\")]), (.app \"declassify\" [(.var \"r\")])])").length == 2
#guard ((declassifyFile true).splitOn ".app \"declassify\" [").length == 5
#guard ((declassifyFile true).splitOn ".app \"U8_declassify").length == 1
#guard ((declassifyFile true).splitOn "(.app \"hash\" [(.var \"x\")])").length == 2
#guard ((declassifyFile true).splitOn "def open_impExpr").head? ==
  ((declassifyFile false).splitOn "def open_impExpr").head?
end UnitStructs

namespace QuestionMark

/-- Rust's `let x = o?; Some(x + 1)` as the adapter reads it: a `match_` whose
    `None` arm is an early return, bound by a `letBind`. -/
def questionLet : ImpExpr :=
  .letBind "x" (.match_ (.var "o")
      [(.somePat (.varPat "p"), .var "p"), (.nonePat, .earlyReturn (.app "None" []))])
    (.app "Some" [.app "add" [.var "x", .lit (.int 1)]])

/-- `questionLet` after the pipeline and the match-arm wrap. -/
def questionLetOut : ImpExpr := wrapMatchArmsCF (pipeline questionLet)

-- The `Some` arm of a `match_` bound by a `letBind` stays unwrapped, and the
-- `None` arm is a `cfBreak`, the function-level early return.
#guard questionLetOut ==
  .letBind "x" (.match_ (.var "o")
      [(.somePat (.varPat "p"), .var "p"), (.nonePat, .cfBreak (.app "None" []))])
    (.app "Some" [.app "add" [.var "x", .lit (.int 1)]])

-- On `o = Some 4` the body runs on the payload: the result is `Some 5`.
#guard ((denote' defaultBuiltins 10 questionLetOut).run
    (Env.empty.extend "o" (.option (some (.int 4))))).1 ==
  .val (.option (some (.int 5)))

-- On `o = None` the function exits with `None` (a function-level `cfBreak`).
#guard ((denote' defaultBuiltins 10 questionLetOut).run
    (Env.empty.extend "o" (.option none))).1 ==
  .val (.controlFlow true (.option none))

-- The renderer binds the payload in the `Some` arm and returns `none` from the
-- `None` arm.
#guard toLean (stripFunctionTailCfBreak questionLetOut) 1 [] ==
  "  match o with\n  | some (p) =>\n    let x := p\n    some (Hax.add x (1 : Int))\n  | none => none"

end QuestionMark

namespace QuestionMarkExport

/-! Rust's `?` as hax 0.4.2 exports it, `match Try::branch(c) { Break(r) =>
return from_residual(r), Continue(v) => v }`, is read by `parseHaxTExpr` as the
form of namespace `QuestionMark` (`HaxAdapter.tReadMatch`); a `?` in an argument
position is bound by a `let` in front of the application
(`HaxAdapter.tFloatEarlyExitArgs`). -/

open Lean Hax.HaxAdapter

/-- A `DefId` of `krate` with the path segments `segs`, each `(namespace, name)`. -/
def defIdJ (krate : String) (segs : List (String × String)) : Json :=
  Json.mkObj [("contents", Json.mkObj [("value", Json.mkObj [("krate", Json.str krate),
    ("path", Json.arr (segs.map fun (ns, n) =>
      Json.mkObj [("data", Json.mkObj [(ns, Json.str n)])]).toArray)])])]

/-- A type JSON of the kind `kind`. -/
def tyJ (kind : Json) : Json := Json.mkObj [("value", kind)]

/-- The type JSON of the ADT `krate::name<args>`. -/
def adtJ (krate name : String) (args : List Json) : Json :=
  tyJ (Json.mkObj [("Adt", Json.mkObj [("value", Json.mkObj [
    ("def_id", defIdJ krate [("TypeNs", name)]),
    ("generic_args", Json.arr (args.map fun t => Json.mkObj [("Type", t)]).toArray)])])])

/-- `u32`. -/
def u32J : Json := tyJ (Json.mkObj [("Uint", Json.str "U32")])

/-- `Option<t>`. -/
def optJ (t : Json) : Json := adtJ "core" "Option" [t]

/-- `Result<t, e>`. -/
def resJ (t e : Json) : Json := adtJ "core" "Result" [t, e]

/-- `core::convert::Infallible`. -/
def infJ : Json := adtJ "core" "Infallible" []

/-- An expression node of type `ty`. -/
def nodeJ (ty contents : Json) : Json := Json.mkObj [("ty", ty), ("contents", contents)]

/-- The local variable `n` of type `ty`. -/
def varJ (ty : Json) (n : String) : Json :=
  nodeJ ty (Json.mkObj [("VarRef", Json.mkObj [("id", Json.mkObj [("name", Json.str n)])])])

/-- A call of the function `krate::segs` on `args`, of type `ty`. -/
def callJ (ty : Json) (krate : String) (segs : List (String × String)) (args : List Json) :
    Json :=
  nodeJ ty (Json.mkObj [("Call", Json.mkObj [
    ("fun", nodeJ (tyJ (Json.str "Never")) (Json.mkObj [("GlobalName", Json.mkObj [
      ("item", Json.mkObj [("value", Json.mkObj [("def_id", defIdJ krate segs)])])])])),
    ("args", Json.arr args.toArray)])])

/-- The binding pattern of `n`. -/
def bindPatJ (n : String) : Json :=
  Json.mkObj [("contents", Json.mkObj [("Binding", Json.mkObj [
    ("var", Json.mkObj [("name", Json.str n)])])])]

/-- The pattern `ControlFlow::v(sub)`. -/
def cfPatJ (v : String) (sub : Json) : Json :=
  Json.mkObj [("contents", Json.mkObj [("Variant", Json.mkObj [
    ("info", Json.mkObj [("variant", defIdJ "core" [("TypeNs", "ControlFlow"), ("TypeNs", v)])]),
    ("subpatterns", Json.arr #[Json.mkObj [("pattern", sub)]])])])]

/-- The export of `c?`: `c` has the residual type `resTy` under `Try` and the
    value type `vTy`, and the function returns `retTy`. -/
def tryJ (c resTy vTy retTy : Json) : Json :=
  nodeJ vTy (Json.mkObj [("Match", Json.mkObj [
    ("scrutinee", callJ (adtJ "core" "ControlFlow" [resTy, vTy]) "core"
      [("TypeNs", "ops"), ("TypeNs", "Try"), ("ValueNs", "branch")] [c]),
    ("arms", Json.arr #[
      Json.mkObj [("pattern", cfPatJ "Break" (bindPatJ "residual")),
        ("body", nodeJ vTy (Json.mkObj [("NeverToAny", Json.mkObj [("source",
          nodeJ (tyJ (Json.str "Never")) (Json.mkObj [("Return", Json.mkObj [("value",
            callJ retTy "core" [("TypeNs", "ops"), ("TypeNs", "FromResidual"),
              ("ValueNs", "from_residual")] [varJ resTy "residual"])])]))])]))],
      Json.mkObj [("pattern", cfPatJ "Continue" (bindPatJ "val")),
        ("body", varJ vTy "val")]])])])

/-- `o?` on `o : Option<u32>` in a function returning `Option<u32>`. -/
def optTry : Json := tryJ (varJ (optJ u32J) "o") (optJ infJ) u32J (optJ u32J)

/-- `r?` on `r : Result<u32, E>` in a function returning `Result<u32, E>`. -/
def resTrySame : Json :=
  tryJ (varJ (resJ u32J (adtJ "k" "E" [])) "r") (resJ infJ (adtJ "k" "E" [])) u32J
    (resJ u32J (adtJ "k" "E" []))

/-- `r?` on `r : Result<u32, E>` in a function returning `Result<u32, F>`. -/
def resTryFrom : Json :=
  tryJ (varJ (resJ u32J (adtJ "k" "E" [])) "r") (resJ infJ (adtJ "k" "E" [])) u32J
    (resJ u32J (adtJ "k" "F" []))

/-- `g(o?, x)`: the `?` in an argument position. -/
def argTry : Json :=
  callJ u32J "k" [("ValueNs", "g")] [optTry, varJ u32J "x"]

/-- `{ let y = g(o?, x); y }`. -/
def letArgTry : Json :=
  nodeJ u32J (Json.mkObj [("Block", Json.mkObj [
    ("stmts", Json.arr #[Json.mkObj [("kind", Json.mkObj [("Let", Json.mkObj [
      ("pattern", bindPatJ "y"), ("initializer", argTry)])])]]),
    ("expr", varJ u32J "y")])])

/-- `g(o?)?`: a `?` whose operand holds a `?` in an argument position. -/
def nestedTry : Json :=
  tryJ (callJ (optJ u32J) "k" [("ValueNs", "g")] [optTry]) (optJ infJ) u32J (optJ u32J)

/-- `h(f(x), o?)`: a call to the left of a `?` argument. -/
def orderTry : Json :=
  callJ u32J "k" [("ValueNs", "h")] [callJ u32J "k" [("ValueNs", "f")] [varJ u32J "x"], optTry]

/-- The form of `o?`: `match o | some val => val | none => return None`. -/
def optTryForm : ImpExpr :=
  .match_ (.var "o") [(.somePat (.varPat "val"), .var "val"),
    (.nonePat, .earlyReturn (.app "None" []))]

/-- Whether the erasure of `parseHaxTExpr j` is `e`. -/
def parsesTo (j : Json) (e : ImpExpr) : Bool :=
  match parseHaxTExpr j with | .ok t => t.erase == e | .error _ => false

/-- `o?` on an `Option` is a `match` on `o` whose `None` arm returns `None`. -/
def optionTryParses : Bool := parsesTo optTry optTryForm

/-- `r?` on a `Result` whose error type the function returns is a `match` on
    `r` whose `Err` arm returns `Err(residual)`. -/
def resultTryParses : Bool := parsesTo resTrySame
  (.match_ (.var "r") [(.okPat (.varPat "val"), .var "val"),
    (.errPat (.varPat "residual"), .earlyReturn (.app "Err" [.var "residual"]))])

/-- `r?` on a `Result` with another error type returns `Err(from(residual))`. -/
def resultTryFromParses : Bool := parsesTo resTryFrom
  (.match_ (.var "r") [(.okPat (.varPat "val"), .var "val"),
    (.errPat (.varPat "residual"), .earlyReturn (.app "Err" [.app "from" [.var "residual"]]))])

/-- `g(o?, x)` binds the `match` by a `let` in front of the call. -/
def argTryParses : Bool := parsesTo argTry
  (.letBind "_try_o" optTryForm (.app "g" [.var "_try_o", .var "x"]))

/-- In `let y = g(o?, x)` the `let` of the `match` precedes the statement. -/
def letArgTryParses : Bool := parsesTo letArgTry
  (.letBind "_try_o" optTryForm (.letBind "y" (.app "g" [.var "_try_o", .var "x"]) (.var "y")))

/-- In `g(o?)?` the inner `match` is bound in front of the outer one. -/
def nestedTryParses : Bool := parsesTo nestedTry
  (.letBind "_try_o" optTryForm (.match_ (.app "g" [.var "_try_o"])
    [(.somePat (.varPat "val"), .var "val"), (.nonePat, .earlyReturn (.app "None" []))]))

/-- In `h(f(x), o?)` the call `f(x)` is bound before the `match`, keeping the
    order of evaluation. -/
def orderTryParses : Bool := parsesTo orderTry
  (.letBind "_try_arg0" (.app "f" [.var "x"]) (.letBind "_try_o" optTryForm
    (.app "h" [.var "_try_arg0", .var "_try_o"])))

/-- On the `TExpr` path the returned `None` has the function's return type
    `Option<u32>` and the `match` the value type `u32`. -/
def optionTryTyped : Bool :=
  match parseHaxTExpr optTry with
  | .ok (.mk (.match_ _ [_, (_, .mk (.earlyReturn (.mk _ nty)) _)]) mty) =>
    nty == ImpType.adt "Option" [.uint .w32] && mty == ImpType.uint .w32
  | _ => false

#guard optionTryParses
#guard resultTryParses
#guard resultTryFromParses
#guard argTryParses
#guard letArgTryParses
#guard nestedTryParses
#guard orderTryParses
#guard optionTryTyped

end QuestionMarkExport

namespace QuestionMarkStmt

/-! A `?` in statement position, `g(x)?;` on `g : u8 -> Result<(), u8>` in a function
returning `Result<u8, u8>`, returns from the function on `Err`: the renderer puts the
rest of the body into the `Ok` arm of the `match` and returns the `Err` value from
the other arm (the CF-guard `match` of `seqToLean`). -/

open Lean Hax.HaxAdapter Hax.EmitterRegressions.QuestionMarkExport

/-- `u8`. -/
def u8J : Json := tyJ (Json.mkObj [("Uint", Json.str "U8")])

/-- `()`. -/
def unitJ : Json := tyJ (Json.mkObj [("Tuple", Json.mkObj [])])

/-- `Result<u8, u8>`, the return type of `f`. -/
def retJ : Json := resJ u8J u8J

/-- The expression statement `e;`. -/
def exprStmtJ (e : Json) : Json :=
  Json.mkObj [("kind", Json.mkObj [("Expr", Json.mkObj [("expr", e)])])]

/-- The block `{ stmts; tail }` of type `ty`; no tail when `tail` is `null`. -/
def blockJ (ty : Json) (stmts : List Json) (tail : Json) : Json :=
  nodeJ ty (Json.mkObj [("Block", Json.mkObj [
    ("stmts", Json.arr stmts.toArray), ("expr", tail)])])

/-- `g(x)?`, with `g : u8 -> Result<(), u8>`. -/
def gTry : Json :=
  tryJ (callJ (resJ unitJ u8J) "k" [("ValueNs", "g")] [varJ u8J "x"]) (resJ infJ u8J) unitJ retJ

/-- `Ok(1)` of type `Result<u8, u8>`. -/
def ok1J : Json :=
  nodeJ retJ (Json.mkObj [("Adt", Json.mkObj [
    ("info", Json.mkObj [("variant", defIdJ "core" [("TypeNs", "Result"), ("TypeNs", "Ok")])]),
    ("fields", Json.arr #[Json.mkObj [("value", nodeJ u8J (Json.mkObj [("Literal",
      Json.mkObj [("lit", Json.mkObj [("node",
        Json.mkObj [("Int", Json.arr #[Json.str "1", Json.str "U8"])])])])]))]])])])

/-- The body of `fn f(x: u8) -> Result<u8, u8> { g(x)?; Ok(1) }`. -/
def topBody : Json := blockJ retJ [exprStmtJ gTry] ok1J

/-- The body of `fn f(x: u8) -> Result<u8, u8> { { g(x)?; } Ok(1) }`. -/
def nestedBody : Json :=
  blockJ retJ [exprStmtJ (blockJ unitJ [exprStmtJ gTry] .null)] ok1J

/-- The rendered body of a function whose body is `j`, after the typed pipeline. -/
def rendered (j : Json) : Option String :=
  match parseHaxTExpr j with
  | .ok t => some (toLean (stripFunctionTailCfBreak (tPipelineFull [] t).erase) 1 [])
  | .error _ => none

-- `{ g(x)?; Ok(1) }`: the `Ok` arm continues with `Ok(1)`, the `Err` arm returns.
#guard rendered topBody == some ("  match g x with\n  | Except.ok (_) => Except.ok (1 : Int)\n" ++
  "  | Except.error (residual) => Except.error residual")

-- `{ { g(x)?; } Ok(1) }`: the `?` of the inner block returns from the function as well.
#guard rendered nestedBody == some ("  match g x with\n" ++
  "  | Except.ok (_) =>     Except.ok (1 : Int)\n" ++
  "  | Except.error (residual) => Except.error residual")

/-- `h(x)?`, with `h : u8 -> Result<(), u8>`. -/
def hTry : Json :=
  tryJ (callJ (resJ unitJ u8J) "k" [("ValueNs", "h")] [varJ u8J "x"]) (resJ infJ u8J) unitJ retJ

/-- The body of `fn f(x: u8) -> Result<u8, u8> { g(x)?; h(x)?; Ok(1) }`. -/
def twoBody : Json := blockJ retJ [exprStmtJ gTry, exprStmtJ hTry] ok1J

/-- The body of `fn f(x: u8) -> Result<u8, u8> { g(x)?; { h(x)?; } Ok(1) }`. -/
def laterNestedBody : Json :=
  blockJ retJ [exprStmtJ gTry, exprStmtJ (blockJ unitJ [exprStmtJ hTry] .null)] ok1J

/-- Whether the rendered body of `j` fuses each of its `?` with the rest of the
    block: one `match` on each of `g x` and `h x`, an `Err` return from each and no
    `let _ :=` binding. The rest after `g(x)?` holds the later `?`, whose arm binds
    `residual` again; the binder is local to that arm (`freeVarsScoped`). -/
def fusesBoth (j : Json) : Bool :=
  match rendered j with
  | some s => (s.splitOn "match g x with").length == 2 && (s.splitOn "match h x with").length == 2
      && (s.splitOn "Except.error (residual) => Except.error residual").length == 3
      && (s.splitOn "let _ :=").length == 1
  | none => false

-- `{ g(x)?; h(x)?; Ok(1) }` and `{ g(x)?; { h(x)?; } Ok(1) }`: both `?` return.
#guard fusesBoth twoBody
#guard fusesBoth laterNestedBody

end QuestionMarkStmt

namespace NestedNewtype

/-! A newtype over a newtype, `struct HandshakeData(Bytes); struct Bytes(Vec<u8>);`,
whose names take the `_T` alias (each is the head of a constructor call): the alias of
the outer newtype names the inner one by its alias `Bytes_T`, and the inner alias is
declared first. -/

/-- The emitted file of `fn wrap(x: Vec<u8>) -> HandshakeData { HandshakeData(Bytes(x)) }`. -/
def file : String :=
  let bytes : ImpType := .adt "Bytes" []
  let hd : ImpType := .adt "HandshakeData" []
  let arr : ImpType := .adt "Vec" [.uint .w8]
  toLeanCertifiedFileTyped
    [("wrap", .mk (.letBind "x" (.mk (.var "x") arr)
      (.mk (.app "HandshakeData" [.mk (.app "Bytes" [.mk (.var "x") arr]) bytes]) hd)) hd)]
    "Test" (newtypes := [("HandshakeData", bytes), ("Bytes", arr)])

#guard (file.splitOn "abbrev HandshakeData_T := Bytes_T\n").length == 2
#guard (((file.splitOn "abbrev HandshakeData_T").head?.getD "").splitOn
  "abbrev Bytes_T := Array (Int)\n").length == 2

/-- The file of `file` with the alias `type Random = Bytes;` beside it. -/
def aliasFile : String :=
  let bytes : ImpType := .adt "Bytes" []
  let hd : ImpType := .adt "HandshakeData" []
  let arr : ImpType := .adt "Vec" [.uint .w8]
  toLeanCertifiedFileTyped
    [("wrap", .mk (.letBind "x" (.mk (.var "x") arr)
      (.mk (.app "HandshakeData" [.mk (.app "Bytes" [.mk (.var "x") arr]) bytes]) hd)) hd)]
    "Test" (newtypes := [("HandshakeData", bytes), ("Bytes", arr)])
    (aliasMeta := [{ name := "Random", body := bytes }])

-- A plain alias of a newtype that takes the `_T` alias names it by that alias,
-- declared before it.
#guard (aliasFile.splitOn "abbrev Random := Bytes_T\n").length == 2
#guard (((aliasFile.splitOn "abbrev Random").head?.getD "").splitOn
  "abbrev Bytes_T :=").length == 2

end NestedNewtype

namespace InfallibleResult

/-! A function returning `Result<Algorithm, u8>` whose body is a bare `Ok(…)`, with a
parameter of an enum type, `fn hmac_algorithm(self: HashAlgorithm) -> Result<Algorithm,
u8> { Ok(Algorithm::Sha256) }`, carries its result type, so the error type of
`Except.ok` is known. -/

/-- The typed literal of `hmac_algorithm`, its parameter bound to itself. -/
def hmacAlgDef : TExpr :=
  let res : ImpType := .result (.adt "Algorithm" []) .int
  .mk (.letBind "self" (.mk (.var "self") (.adt "HashAlgorithm" []))
    (.mk (.app "Ok" [.mk (.app "Algorithm::Sha256" []) (.adt "Algorithm" [])]) res)) res

#guard toLeanDefTyped "hmac_algorithm" hmacAlgDef hmacAlgDef.erase ==
  "def hmac_algorithm (self : HashAlgorithm) : Except (Int) (Algorithm) :=\n" ++
  "Except.ok (Algorithm.Sha256)\n"

end InfallibleResult

-- A binder named like a Lean keyword is quoted: `let rec = …` binds `«rec»`.
#guard sanitizeName "rec" == "«rec»"
#guard toLean (.letBind "rec" (.lit (.int 1)) (.var "rec")) 1 [] ==
  "  let «rec» := (1 : Int)\n  «rec»"

namespace OpaqueVariant

/-! A variant of a type the crate does not define, `Algorithm::Sha256` of the opaque
`Algorithm`, is a constant `opaque Algorithm.Sha256 : Algorithm`; a variant with a
payload takes the argument types of its construction. -/

/-- The emitted file of
    `fn pick(b: bool) -> Algorithm { if b { Algorithm::Sha256 } else { Algorithm::Custom(b) } }`. -/
def file : String :=
  let alg : ImpType := .adt "Algorithm" []
  toLeanCertifiedFileTyped
    [("pick", .mk (.letBind "b" (.mk (.var "b") .bool) (.mk (.ifThenElse (.mk (.var "b") .bool)
      (.mk (.app "Algorithm::Sha256" []) alg)
      (.mk (.app "Algorithm::Custom" [.mk (.var "b") .bool]) alg)) alg)) alg)] "Test"

#guard (file.splitOn ("opaque Algorithm.impl : (α : Type) × α := ⟨PUnit, ⟨⟩⟩\n" ++
  "def Algorithm : Type := Algorithm.impl.1\n")).length == 2
#guard (file.splitOn
  "opaque Algorithm.Sha256 : Algorithm\nopaque Algorithm.Custom : Bool → Algorithm\n").length == 2
-- The constants precede the definition that uses them.
#guard (((file.splitOn "def pick ").head?.getD "").splitOn "opaque Algorithm.Custom").length == 2
-- The emitted file declares no axiom.
#guard (file.splitOn "\naxiom ").length == 1

end OpaqueVariant

namespace TupleWriterDeps

/-! The `Deps` field of a tuple-form external write-back callee, `HashMap_insert` in
`self.keys.insert(h, k)`, has the result type of its processed call sites: the pair of
its Rust result `Option<V>` and the written map, which the call sites project
(`_wb.2`). -/

/-- The map `Vec<(i64, i64)>`. -/
def mapTy : ImpType := .adt "Vec" [.tuple [.int, .int]]

/-- `HashMap_insert(m, h, k)` at the type `ty`. -/
def insertCall (ty : ImpType) : TExpr :=
  .mk (.app "HashMap_insert" [.mk (.var "m") mapTy, .mk (.var "h") .int, .mk (.var "k") .int]) ty

/-- The raw body: the call at its Rust result type. -/
def rawBody : TExpr :=
  .mk (.letBind "m" (.mk (.var "m") mapTy) (insertCall (.option .int))) (.option .int)

/-- The processed body: the call bound to `_wb` at the pair type, the map projected. -/
def procBody : TExpr :=
  .mk (.letBind "m" (.mk (.var "m") mapTy)
    (.mk (.letBind "_wb" (insertCall (.tuple [.option .int, mapTy]))
      (.mk (.proj (.mk (.var "_wb") (.tuple [.option .int, mapTy])) 1) mapTy)) mapTy)) mapTy

/-- The `Deps` preamble of the two bodies. -/
def preamble : String :=
  (generatePreambleTyped [("set", rawBody)] "Test" (procTdefs := [("set", procBody)])).1

#guard (preamble.splitOn ("HashMap_insert (a : Array (Int × Int)) (b : Int) (c : Int) : " ++
  "Option (Int) × (Array (Int × Int))\n")).length == 2

end TupleWriterDeps

namespace AssocFieldType

/-! A struct field typed by an associated type of a type parameter
(`state: C::NttForm`) has the type the trait's `impl` blocks of the export give
the associated type (`HaxAdapter.resolveAssocFieldType`), when they give exactly
one; otherwise the field has the opaque type `<Trait>_<Item>`
(`HaxAdapter.assocOpaqueName`). -/

open Lean

/-- The type JSON of the local struct `name`. -/
def adtTyJson (name : String) : Json :=
  Json.mkObj [("value", Json.mkObj [("Adt", Json.mkObj [("value", Json.mkObj [
    ("def_id", Json.mkObj [("contents", Json.mkObj [("value", Json.mkObj [
      ("krate", "k"), ("path", Json.arr #[Json.mkObj [("data",
        Json.mkObj [("TypeNs", .str name)])]])])])]),
    ("generic_args", Json.arr #[])])])])]

/-- `impl PolyRing for _ { type NttForm = <name>; }`. -/
def polyRingImplJson (name : String) : Json :=
  Json.mkObj [("kind", Json.mkObj [("Impl", Json.mkObj [
    ("of_trait", Json.mkObj [("value", Json.mkObj [("def_id", Json.mkObj [("contents",
      Json.mkObj [("value", Json.mkObj [("krate", "k"), ("path", Json.arr
        #[Json.mkObj [("data", Json.mkObj [("TypeNs", "poly")])],
          Json.mkObj [("data", Json.mkObj [("TypeNs", "PolyRing")])]])])])])])]),
    ("items", Json.arr #[Json.mkObj [("ident", Json.arr #[Json.str "NttForm", Json.null]),
      ("kind", Json.mkObj [("Type", Json.mkObj [("ty", adtTyJson name)])])]])])])]

/-- `pub struct Awaiting<C: PolyRing> { state: C::NttForm }`. -/
def awaitingStructJson : Json :=
  structItemJson "Awaiting" (Json.mkObj [("Struct", Json.mkObj [("fields", Json.arr
    #[Json.mkObj [("ident", Json.arr #[Json.str "state", Json.null]),
      ("ty", Json.mkObj [("value", Json.mkObj [("Alias", nttFormProjJson "C")])])]])])])

/-- The type tag and type of the field `state` of `Awaiting` in an export with
    the items `impls` beside the struct. -/
def stateField (impls : List Json) : Option (String × ImpType) := do
  let si ← (HaxAdapter.parseStructDefsFromJson (Json.arr (#[awaitingStructJson] ++ impls.toArray))).head?
  let fi ← si.fields.head?
  pure (fi.typeTag, fi.impType)

-- One `impl` gives `NttForm` the type `Inner`: the field has the struct type `Inner`.
#guard match stateField [polyRingImplJson "Inner"] with
  | some ("Inner", .adt "Inner" _) => true
  | _ => false

-- Two `impl` blocks with different types: the field has the opaque type
-- `PolyRing_NttForm` of the projection.
#guard match stateField [polyRingImplJson "Inner", polyRingImplJson "Other"] with
  | some ("array", .adt "PolyRing_NttForm" []) => true
  | _ => false

-- No `impl`: the field has the opaque type `PolyRing_NttForm`.
#guard match stateField [] with
  | some ("array", .adt "PolyRing_NttForm" []) => true
  | _ => false

-- The projection on any type parameter is the one opaque type.
#guard match HaxAdapter.parseHaxType
    (Json.mkObj [("value", Json.mkObj [("Alias", nttFormProjJson "D")])]) with
  | .adt "PolyRing_NttForm" [] => true | _ => false

-- The opaque type is printed by its name in a struct field and in a signature,
-- and is collected for the declaration of the opaque type `PolyRing_NttForm`.
#guard typeTagToLean [] "array" (.adt "PolyRing_NttForm" []) == "PolyRing_NttForm"
#guard (ImpType.adt "Option" [.adt "PolyRing_NttForm" []]).toLeanTypeStrSurface
  == "Option (PolyRing_NttForm)"
#guard (ImpType.ref (.adt "PolyRing_NttForm" []) false).collectOpaqueAdtNames
  == ["PolyRing_NttForm"]

end AssocFieldType

namespace MatchArmMutation

/-- The body of Rust's
    `for col in 0..w { let p = f(col); match p { Some(x) => out.push(x),
    None => { failed = true; out.push(d()); } } }` after local mutation: the
    loop state `out` and `failed` is rebound only inside the arms of a `match`
    at the tail of the body. -/
def pushMatchBody : ImpExpr :=
  .letBind "p" (.app "f" [.var "col"])
    (.match_ (.var "p")
      [(.somePat (.varPat "x"),
          .seq (.letBind "out" (.app "push" [.var "out", .var "x"]) (.var "out")) .unitVal),
       (.nonePat,
          .seq (.seq (.letBind "failed" (.lit (.bool true)) (.var "failed")) .unitVal)
            (.seq (.seq (.letBind "out" (.app "push" [.var "out", .app "d" []])
              (.var "out")) .unitVal) .unitVal))])

#guard extractAccumulators pushMatchBody == ["out", "failed"]

/-- The loop over `pushMatchBody`. -/
def pushMatchLoop : ImpExpr :=
  .seq (.forFold "col" (.lit (.int 0)) (.var "w") pushMatchBody)
    (.tuple [.var "out", .var "failed"])

-- The fold carries both variables and each arm returns both.
#guard ((toLean pushMatchLoop 1 []).splitOn
  "Hax.foldRange (0 : Int) w (out, failed) fun col (out, failed) =>").length == 2
#guard ((toLean pushMatchLoop 1 []).splitOn "(out, failed)\n").length == 3

/-- The same `match` as a statement outside a loop, followed by a read of
    both variables. -/
def pushMatchStmt : ImpExpr :=
  .letBind "p" (.app "f" [.var "col"])
    (.seq (match pushMatchBody with
        | .letBind _ _ m => m
        | e => e)
      (.tuple [.var "out", .var "failed"]))

-- The match returns the tuple of the variables its arms rebind, and the
-- tuple is rebound.
#guard ((toLean pushMatchStmt 1 []).splitOn "let (out, failed) :=").length == 2

/-- A match used as a value whose arm is a block `{ let t = g(v); t }`: `t`
    is local to the arm, not a rebind. -/
def valueArm : ImpExpr :=
  .letBind "y" (.match_ (.var "o")
      [(.somePat (.varPat "v"), .letBind "t" (.app "g" [.var "v"]) (.var "t")),
       (.nonePat, .lit (.int 0))])
    (.seq (.letBind "acc" (.app "add" [.var "acc", .var "y"]) (.var "acc")) .unitVal)

#guard extractAccumulators valueArm == ["acc"]

end MatchArmMutation

section IteratorLoops

/-! Rust's `for p in it { body }` arrives as
`match into_iter(it) { iter => loop { match next(&mut iter) { None => break, Some(p) => body } } }`.
The adapter reads the iterator shapes below as counted loops over positions. -/

open Hax.HaxAdapter (reconstructForLoopsTExpr)

/-- The desugared `for p in it { body }`. -/
def forIn (it : ImpExpr) (p : ImpPat) (body : ImpExpr) : ImpExpr :=
  .match_ (.app "into_iter" [it])
    [(.varPat "iter", .whileLoop (.lit (.bool true))
      (.match_ (.app "next" [.var "iter"])
        [(.nonePat, .break_ none), (.somePat p, body)]))]

/-- `for (i, x) in a.iter().enumerate() { acc = f(acc, i, x) }`. -/
def enumerateLoop : ImpExpr :=
  forIn (.app "enumerate" [.app "iter" [.var "a"]]) (.tuplePat [.varPat "i", .varPat "x"])
    (.assign "acc" (.app "f" [.var "acc", .var "i", .var "x"]))

-- The counter is `i`; `x` is element `i` of `a`.
#guard (reconstructForLoopsTExpr (TExpr.ofImpExpr enumerateLoop)).erase ==
  .forLoop "i" (.lit (.int 0)) (.app "len" [.var "a"])
    (.letBind "x" (.app "index" [.var "a", .var "i"])
      (.assign "acc" (.app "f" [.var "acc", .var "i", .var "x"])))

/-- `for (x, y) in a.iter().zip(b.iter()) { acc = f(acc, x, y) }`. -/
def zipLoop : ImpExpr :=
  forIn (.app "zip" [.app "iter" [.var "a"], .app "iter" [.var "b"]])
    (.tuplePat [.varPat "x", .varPat "y"])
    (.assign "acc" (.app "f" [.var "acc", .var "x", .var "y"]))

-- The loop stops at the shorter collection.
#guard (reconstructForLoopsTExpr (TExpr.ofImpExpr zipLoop)).erase ==
  .forLoop "_ci" (.lit (.int 0)) (.app "min" [.app "len" [.var "a"], .app "len" [.var "b"]])
    (.letBind "x" (.app "index" [.var "a", .var "_ci"])
      (.letBind "y" (.app "index" [.var "b", .var "_ci"])
        (.assign "acc" (.app "f" [.var "acc", .var "x", .var "y"]))))

/-- `for &b in a.iter() { acc = f(acc, b) }`; the `&b` pattern arrives as `b`. -/
def derefPatLoop : ImpExpr :=
  forIn (.app "iter" [.var "a"]) (.varPat "b")
    (.assign "acc" (.app "f" [.var "acc", .var "b"]))

#guard (reconstructForLoopsTExpr (TExpr.ofImpExpr derefPatLoop)).erase ==
  .forLoop "_ci" (.lit (.int 0)) (.app "len" [.app "iter" [.var "a"]])
    (.letBind "b" (.app "index" [.app "iter" [.var "a"], .var "_ci"])
      (.assign "acc" (.app "f" [.var "acc", .var "b"])))

/-- `for x in a.iter_mut() { *x = g(*x); *x ^= k }`. -/
def iterMutLoop : ImpExpr :=
  forIn (.app "iter_mut" [.borrow (.var "a")]) (.varPat "x")
    (.seq (.assign "x" (.app "g" [.deref (.var "x")]))
      (.app "BitXorAssign" [.deref (.var "x"), .var "k"]))

-- Each write of `x` is followed by its write-back to position `_ci_x` of `a`.
#guard (reconstructForLoopsTExpr (TExpr.ofImpExpr iterMutLoop)).erase ==
  .forLoop "_ci_x" (.lit (.int 0)) (.app "len" [.borrow (.var "a")])
    (.letBind "x" (.app "index" [.borrow (.var "a"), .var "_ci_x"])
      (.seq
        (.seq (.assign "x" (.app "g" [.deref (.var "x")]))
          (.assign "a" (.app "array_update" [.var "a", .var "_ci_x", .var "x"])))
        (.seq (.app "BitXorAssign" [.deref (.var "x"), .var "k"])
          (.assign "a" (.app "array_update" [.var "a", .var "_ci_x", .var "x"])))))

/-- `for (x, y) in a.iter_mut().zip(b.iter()) { *x ^= *y }`. -/
def iterMutZipLoop : ImpExpr :=
  forIn (.app "zip" [.app "iter_mut" [.var "a"], .app "iter" [.var "b"]])
    (.tuplePat [.varPat "x", .varPat "y"])
    (.app "BitXorAssign" [.deref (.var "x"), .deref (.var "y")])

#guard (reconstructForLoopsTExpr (TExpr.ofImpExpr iterMutZipLoop)).erase ==
  .forLoop "_ci_x" (.lit (.int 0)) (.app "min" [.app "len" [.var "a"], .app "len" [.var "b"]])
    (.letBind "x" (.app "index" [.var "a", .var "_ci_x"])
      (.letBind "y" (.app "index" [.var "b", .var "_ci_x"])
        (.seq (.app "BitXorAssign" [.deref (.var "x"), .deref (.var "y")])
          (.assign "a" (.app "array_update" [.var "a", .var "_ci_x", .var "x"])))))

end IteratorLoops

/-! ### Contract obligations under the Rust type invariants

The surface encoding reads `[u64; 4]` as `Array Int`, so a `Contract`
obligation over it quantifies under the invariant of the Rust type: size 4 and
every limb in `[0, 2^64)`. A method without a trait `requires` clause still has
its `_pre_of_requires` obligation, with the trait precondition `True`. -/

section ContractInvariants

open ContractEmit

/-- The environment of a crate with the newtype `Fp([u64; 4])`. -/
def fpEnv : TyEnv := { newtypes := [("Fp", .array (.uint .w64) 4)] }

#guard tyInv {} (.array (.uint .w64) 4) "x" ==
  some "(x.size = 4 ∧ ∀ e0 ∈ x, (0 ≤ e0 ∧ e0 < 2 ^ 64))"
#guard tyInv fpEnv (.adt "Fp" []) "x" == tyInv {} (.array (.uint .w64) 4) "x"
#guard tyInv {} (.sint .w8) "y" == some "(-(2 ^ 7) ≤ y ∧ y < 2 ^ 7)"
#guard tyInv {} .bool "b" == none

/-- `trait CtField { fn is_zero(&self) -> u8; }` with no clause on the trait. -/
def ctFieldDef : ClassEmit.TraitDef :=
  { name := "CtField", krate := "k",
    methods := [("is_zero", [("self", .typeVar "Self")], .uint .w8)] }

#guard match renderTraitContract (fun _ => none) {} ctFieldDef [] with
  | .ok s => (s.splitOn
      "  is_zero_pre_of_requires : ∀ (self : Self), (CtField.CtField_inv (Self := Self) self) → (CtField.is_zero_pre (Self := Self) self)").length == 2
  | .error _ => false
#guard match renderTraitContract (fun _ => none) {} ctFieldDef [] with
  | .ok s => (s.splitOn
      "  is_zero_sound : ∀ (self : Self), (CtField.CtField_inv (Self := Self) self) → (CtField.is_zero_pre (Self := Self) self) → ").length == 2
  | .error _ => false

-- The instance fills the invariant field from its `impl`'s self type.
#guard match instanceContractFields fpEnv ctFieldDef (.adt "Fp" []) [] with
  | .ok fs => fs.head? ==
      some ("CtField_inv", "fun x => (x.size = 4 ∧ ∀ e0 ∈ x, (0 ≤ e0 ∧ e0 < 2 ^ 64))")
  | .error _ => false

-- The class of a trait with contract methods carries the invariant field.
#guard ((({ traits := [ctFieldDef], contractMethods := [("CtField", ["is_zero"])] } :
    ClassEmit.ClassHooks).renderClasses (fun _ => none)).splitOn
  "  CtField_inv (x : Self) : Prop\n  is_zero_pre (self : Self) : Prop").length == 2

-- The soundness obligation concludes the postcondition field and the invariant
-- of the result's Rust type.
#guard match renderTraitContract (fun _ => none) {} ctFieldDef [] with
  | .ok s => (s.splitOn
      "→ ((CtField.is_zero_post (Self := Self) self (CtField.is_zero (Self := Self) self)) ∧ (0 ≤ (CtField.is_zero (Self := Self) self) ∧ (CtField.is_zero (Self := Self) self) < 2 ^ 8))").length == 2
  | .error _ => false

/-- The contract of `fn neg(x: Fp) -> Fp` with an `ensures` clause. -/
def negContract : FnContract :=
  { fn := "neg", params := [("x", .adt "Fp" [])],
    ensures := some { params := [("x", .adt "Fp" []), ("result", .adt "Fp" [])], body := "True" },
    ensArgs := ["x", "out"], outInvs := [("out", .adt "Fp" [])] }

-- A function contract quantifies under the argument's invariant and concludes
-- the `ensures` clause and the result's invariant.
#guard ((renderFnContract (fun _ => none) {} fpEnv negContract).splitOn
  "∀ (x : Fp), (x.size = 4 ∧ ∀ e0 ∈ x, (0 ≤ e0 ∧ e0 < 2 ^ 64)) → let out := (neg x); ((neg_ensures x out) ∧ (out.size = 4 ∧ ∀ e0 ∈ out, (0 ≤ e0 ∧ e0 < 2 ^ 64)))").length == 2

end ContractInvariants

/-! ## Standard-library constants and conversions

An integer limit of `core` (`u64::MAX`, `i8::MIN`, …) is read as its value, and
`as_slice` on an array as the array; neither reaches the `Deps` class. A
constant `MAX` of another crate, and `as_slice` on a value that is not an
array, are left as they are. -/

open Lean in
/-- The integer type `{kind: tag}`, as `{"Uint": "U64"}` or `{"Int": "I8"}`. -/
def intTyJson (kind tag : String) : Json := Json.mkObj [(kind, Json.str tag)]

open Lean in
/-- A read of the associated constant `c` of an inherent `impl` in the module
    `num` of `krate`, at the type `ty`, by a node with the kind `node`
    (`NamedConst` or `GlobalName`). -/
def numConstReadJson (node krate c : String) (ty : Json) : Json :=
  haxNodeT ty (Json.mkObj [(node, Json.mkObj [("item", Json.mkObj [
    ("def_id", mkDefIdJson krate
      [defIdSeg "TypeNs" "num", Json.mkObj [("data", Json.str "Impl")],
       defIdSeg "ValueNs" c])])])])

#guard (parseT (numConstReadJson "NamedConst" "core" "MAX" (intTyJson "Uint" "U64"))).erase
  == .lit (.int (2 ^ 64 - 1))
#guard (parseT (numConstReadJson "NamedConst" "core" "MAX" (intTyJson "Uint" "Usize"))).erase
  == .lit (.int (2 ^ 64 - 1))
#guard (parseT (numConstReadJson "NamedConst" "core" "MIN" (intTyJson "Uint" "U8"))).erase
  == .lit (.int 0)
#guard (parseT (numConstReadJson "NamedConst" "core" "MIN" (intTyJson "Int" "I8"))).erase
  == .lit (.int (-128))
#guard (parseT (numConstReadJson "GlobalName" "core" "MAX" (intTyJson "Int" "I128"))).erase
  == .lit (.int (2 ^ 127 - 1))
#guard (parseT (numConstReadJson "NamedConst" "k" "MAX" (intTyJson "Uint" "U64"))).erase
  == .var "MAX"

open Lean in
/-- The type `[u8; N]`. -/
def byteArrayTyJson : Json :=
  Json.mkObj [("Array", Json.mkObj [
    ("generic_args", Json.arr #[Json.mkObj [("Type", intTyJson "Uint" "U8")]])])]

open Lean in
/-- `&x` for a variable `x : t`, typed `&t`. -/
def borrowVarJson (t : Json) (x : String) : Json :=
  haxNodeT (Json.mkObj [("Ref", Json.arr #[Json.mkObj [("kind", Json.str "ReErased")], t,
      Json.bool false])])
    (Json.mkObj [("Borrow", Json.mkObj [("arg", haxNodeT t
      (Json.mkObj [("VarRef", Json.mkObj [("id", Json.mkObj [("name", Json.str x)])])]))])])

open Lean in
/-- `x.as_slice()` for `x : t`: the call `core::array::<impl [T; N]>::as_slice(&x)`. -/
def asSliceCallJson (t : Json) (x : String) : Json :=
  let asSliceFn := haxFnJson "core"
    [defIdSeg "TypeNs" "array", Json.mkObj [("data", Json.str "Impl")],
     defIdSeg "ValueNs" "as_slice"]
  haxNode (Json.mkObj [("Call", Json.mkObj [("fun", asSliceFn),
    ("args", Json.arr #[borrowVarJson t x])])])

-- On an array the call is its argument.
#guard (parseT (asSliceCallJson byteArrayTyJson "x")).erase
  == (parseT (borrowVarJson byteArrayTyJson "x")).erase
-- On a slice the call is kept.
#guard match (parseT (asSliceCallJson sliceTyJson "x")).erase with
  | .app "as_slice" [_] => true | _ => false

/-! ## Qualified heads of nominal trait methods

A call of a method declared by a trait, not resolved to a trait `impl` of the
extracted crate, takes the head `krate::Trait::method` when the crate is in
`nominalKrates`, and when the crate is neither `primeir_hax` nor in
`HaxAdapter.builtinKrates` and the bare method name is a builtin head
(`HaxAdapter.builtinHeads`, `HaxAdapter.traitCallHead_not_mem_builtinHeads`). A
trait method of `core`, `std` or `alloc`, such as `core::ops::Mul::mul` on an
integer, keeps its head (`HaxAdapter.traitCallHead_builtinKrate`), and so does a
method whose name is not a builtin head. For the crates of `nominalKrates` the
file printer prints the qualified heads in the literals only: the surface
definitions and the `Deps` class are those of the unqualified input. A qualified
head of any other crate is a `Deps` field. -/

open Lean in
/-- The callee `krate::Trait::m`, a method declared by the trait `Trait`, called
    through a trait bound, as a hax `GlobalName` node. -/
def traitMethodFnJson (krate trait m : String) : Json :=
  haxNode (Json.mkObj [("GlobalName", Json.mkObj [
    ("item", Json.mkObj [("value", Json.mkObj [
      ("def_id", Json.mkObj [("contents", Json.mkObj [("value", Json.mkObj [
        ("krate", Json.str krate),
        ("path", Json.arr #[defIdSeg "TypeNs" trait, defIdSeg "ValueNs" m]),
        ("kind", Json.str "AssocFn"),
        ("parent", Json.mkObj [("contents", Json.mkObj [("value", Json.mkObj [
          ("kind", Json.str "Trait")])])])])])]),
      ("in_trait", Json.mkObj [("impl", Json.mkObj [("LocalBound", Json.mkObj [])])])])])])])

open Lean in
/-- The call `krate::Trait::m(a, b)`. -/
def traitMethodCallJson (krate trait m : String) : Json :=
  haxNode (Json.mkObj [("Call", Json.mkObj [
    ("fun", traitMethodFnJson krate trait m),
    ("args", Json.arr #[haxVarRef "a", haxVarRef "b"])])])

/-- The app head of the typed parse of `j` under the nominal crates `ks`. -/
def nominalCallHead (ks : List String) (j : Lean.Json) : Option String :=
  match HaxAdapter.parseHaxTExpr j { nominalKrates := ks } with
  | .ok (.mk (.app f _) _) => some f
  | _ => none

-- `Field::mul` of `primeir_hax` on a type parameter carries its trait and crate.
#guard nominalCallHead ["primeir_hax"] (traitMethodCallJson "primeir_hax" "Field" "mul")
  == some "primeir_hax::Field::mul"
-- Without nominal crates the `primeir_hax` head is the bare method name.
#guard nominalCallHead [] (traitMethodCallJson "primeir_hax" "Field" "mul") == some "mul"
-- A trait method of another crate named like a builtin carries its trait and
-- crate; one with any other name keeps its bare name.
#guard nominalCallHead [] (traitMethodCallJson "simplestot" "OTCrypto" "mul")
  == some "simplestot::OTCrypto::mul"
#guard nominalCallHead [] (traitMethodCallJson "simplestot" "OTCrypto" "hash") == some "hash"
#guard nominalCallHead [] (traitMethodCallJson "simplestot" "OTCrypto" "exp") == some "exp"
-- The integer `mul` (`core::ops::Mul::mul`) and the comparisons keep their heads.
#guard nominalCallHead ["primeir_hax"] (traitMethodCallJson "core" "Mul" "mul") == some "mul"
#guard nominalCallHead [] (traitMethodCallJson "core" "Mul" "mul") == some "mul"
#guard nominalCallHead [] (traitMethodCallJson "core" "PartialEq" "eq") == some "eq"
-- `builtinHeads` contains every name the printer keeps out of `Deps`
-- (`builtinTable`) and every head `runtimeName` maps to a runtime function.
#guard builtinTable.all fun (_, ns) => ns.all HaxAdapter.builtinHeads.contains
#guard ["add", "sub", "mul", "div", "rem", "neg", "Add", "Sub", "Mul", "Div", "Rem", "Neg",
    "eq", "Eq", "ne", "Ne", "not", "Not", "and", "And", "or", "Or", "lt", "le", "gt", "ge",
    "Lt", "Le", "Gt", "Ge", "shl", "shr", "bitand", "bitor", "bitxor", "bitnot", "Shl", "Shr",
    "BitAnd", "BitOr", "BitXor", "index", "&&", "||", "Some", "None", "Ok", "Err",
    "array_lit", "repeat", "push", "len", "rotate_right", "rotate_left", "wrapping_add",
    "wrapping_sub", "wrapping_mul", "array_update", "slice_update", "slice_reverse",
    "vec_remove", "range_incl_end", "literal", "str_opaque", "copy_from_slice",
    "extend_from_slice", "index_mut", "RangeTo", "RangeFrom", "Range", "from", "into_iter",
    "iter", "map", "collect", "flat_map", "zip", "into_vec", "next", "enumerate",
    "with_capacity", "from_elem", "truncate", "is_empty", "deref", "deref_mut", "clone",
    "to_vec", "_assign", "count_ones", "assert_failed", "cast"].all
  HaxAdapter.builtinHeads.contains
-- Under the trait-to-class emission only the listed crates are qualified.
#guard (match HaxAdapter.parseHaxTExpr (traitMethodCallJson "simplestot" "OTCrypto" "mul")
    { localBoundConstCalls := true, nominalKrates := ["primeir_hax"] } with
  | .ok (.mk (.app f _) _) => f == "mul" | _ => false)

/-- `fn f<C: OTCrypto>(a: u64, b: u64) -> u64 { C::mul(a, b) }`, with the head the
    adapter gives the call. -/
def otCryptoMulFn : TExpr :=
  let h := (nominalCallHead [] (traitMethodCallJson "simplestot" "OTCrypto" "mul")).getD ""
  .mk (.letBind "a" (.mk (.var "a") (.uint .w64))
    (.mk (.letBind "b" (.mk (.var "b") (.uint .w64))
      (.mk (.app h [.mk (.var "a") (.uint .w64), .mk (.var "b") (.uint .w64)]) (.uint .w64)))
      (.uint .w64))) (.uint .w64)

-- The printed `C::mul(a, b)` calls the `Deps` field `OTCrypto_mul` of the trait
-- method (`HaxAdapter.surfaceTraitHead`), the literals keep the qualified head,
-- and the runtime `Hax.mul` occurs nowhere in the file.
#guard ((toLeanCertifiedFileTyped [("f", otCryptoMulFn)] "Test" [] [] []).splitOn
  "class TestDeps where\n  OTCrypto_mul (a : Int) (b : Int) : Int\n").length == 2
#guard ((toLeanCertifiedFileTyped [("f", otCryptoMulFn)] "Test" [] [] []).splitOn
  ":=\nOTCrypto_mul a b\n").length == 2
#guard ((toLeanCertifiedFileTyped [("f", otCryptoMulFn)] "Test" [] [] []).splitOn
  "(.app \"simplestot::OTCrypto::mul\"").length == 3
#guard ((toLeanCertifiedFileTyped [("f", otCryptoMulFn)] "Test" [] [] []).splitOn
  "Hax.mul").length == 1
-- Unqualifying inverts the qualification and leaves other heads alone.
#guard HaxAdapter.unqualifyNominalHead ["primeir_hax"] "primeir_hax::Field::mul" == "mul"
#guard HaxAdapter.unqualifyNominalHead ["primeir_hax"] "RangeInclusive::new"
  == "RangeInclusive::new"

/-- `fn f<F: Field>(a: F, b: F) -> F { a.mul(b) }` with the qualified head. -/
def qualifiedMulFn : TExpr :=
  .mk (.letBind "a" (.mk (.var "a") typeParamTy)
    (.mk (.letBind "b" (.mk (.var "b") typeParamTy)
      (.mk (.app "primeir_hax::Field::mul"
        [.mk (.var "a") typeParamTy, .mk (.var "b") typeParamTy]) typeParamTy))
      typeParamTy)) typeParamTy

-- The file printed from the qualified head is the file of the bare head with the
-- head qualified in the two literals only.
#guard toLeanCertifiedFileTyped [("f", qualifiedMulFn)] "Test" [] [] []
    (nominalKrates := ["primeir_hax"]) ==
  (toLeanCertifiedFileTyped [("f", mulFnTypeParam)] "Test" [] [] []).replace
    "\"mul\"" "\"primeir_hax::Field::mul\""

/-! ## Width tags of the checked arithmetic operators

`+`, `-`, `*`, `/`, `%` on an integer operand carry the tag of the operand type
(`Add#32`, `Mul#64`, `Sub#i8`, `Add#size`), in a binary node and in a compound
assignment; on an operand of unknown type the operator keeps its name. The
tagged head prints as the untagged operator. -/

open Lean in
/-- A read of the local variable `n` of type `ty`. -/
def haxVarRefT (ty : Json) (n : String) : Json :=
  haxNodeT ty (Json.mkObj [("VarRef", Json.mkObj [("id", Json.mkObj [("name", Json.str n)])])])

open Lean in
/-- `a op b` for variables `a`, `b` of type `ty`. -/
def binaryJson (op : String) (ty : Json) : Json :=
  haxNodeT ty (Json.mkObj [("Binary", Json.mkObj [("op", Json.str op),
    ("lhs", haxVarRefT ty "a"), ("rhs", haxVarRefT ty "b")])])

open Lean in
/-- `a + b` for variables `a`, `b` with no type. -/
def untypedAddJson : Json :=
  haxNode (Json.mkObj [("Binary", Json.mkObj [("op", Json.str "Add"),
    ("lhs", haxVarRef "a"), ("rhs", haxVarRef "b")])])

-- A `u32` addition, a `u64` multiplication, a signed subtraction, a `usize` addition.
#guard (parseT (binaryJson "Add" (intTyJson "Uint" "U32"))).erase
  == .app "Add#32" [.var "a", .var "b"]
#guard (parseT (binaryJson "Mul" (intTyJson "Uint" "U64"))).erase
  == .app "Mul#64" [.var "a", .var "b"]
#guard (parseT (binaryJson "Sub" (intTyJson "Int" "I8"))).erase
  == .app "Sub#i8" [.var "a", .var "b"]
#guard (parseT (binaryJson "Add" (intTyJson "Uint" "Usize"))).erase
  == .app "Add#size" [.var "a", .var "b"]
-- Unsigned and signed division and remainder.
#guard (parseT (binaryJson "Div" (intTyJson "Uint" "U16"))).erase
  == .app "Div#16" [.var "a", .var "b"]
#guard (parseT (binaryJson "Rem" (intTyJson "Int" "I32"))).erase
  == .app "Rem#i32" [.var "a", .var "b"]
-- An operand with no type keeps the operator untagged.
#guard (parseT untypedAddJson).erase == .app "Add" [.var "a", .var "b"]
-- The compound assignment `a += b` at `u32`.
#guard (parseT (assignOpJson "AddAssign" (haxVarRefT (intTyJson "Uint" "U32") "a")
    (haxVarRefT (intTyJson "Uint" "U32") "b"))).erase
  == .assign "a" (.app "Add#32" [.var "a", .var "b"])

-- The tagged heads print as the untagged operators.
#guard runtimeName "Add#32" == "Hax.add" && runtimeName "Sub#size" == "Hax.sub"
  && runtimeName "Mul#64" == "Hax.mul" && runtimeName "Div#8" == "Hax.div"
  && runtimeName "Rem#128" == "Hax.rem" && runtimeName "Add#i32" == "Hax.add"
  && runtimeName "Div#i32" == "Hax.div_iw 32"
#guard arithBase "Add#32" == "Add" && arithBase "Div#16" == "Div"
  && arithBase "Div#i32" == "Div#i32" && arithBase "mul#dep" == "mul#dep"
  && arithBase "BitXor#8" == "BitXor#8"

/-- `fn f(a: u32, b: u32) -> u32 { a + b }` with the addition named `head`. -/
def addFnU32 (head : String) : TExpr :=
  let u32 : ImpType := .uint .w32
  .mk (.letBind "a" (.mk (.var "a") u32)
    (.mk (.letBind "b" (.mk (.var "b") u32)
      (.mk (.app head [.mk (.var "a") u32, .mk (.var "b") u32]) u32)) u32)) u32

-- The file printed from the tagged head is the file of the untagged head with
-- the head tagged in the literals only.
#guard toLeanCertifiedFileTyped [("f", addFnU32 "Add#32")] "Test" [] [] [] ==
  (toLeanCertifiedFileTyped [("f", addFnU32 "Add")] "Test" [] [] []).replace
    "\"Add\"" "\"Add#32\""

/-! ## No `_mtup` join and no `::proj::` marker in the literal of an `if`-join

`ifJoinBody vs` initialises the variables `vs`, assigns all of them in the
then-branch of a statement-`if` on `c`, and returns them. After the
branch-mutation rewrite and the pipeline, the emitted literal holds neither
the join temporary `_mtup` nor a `::proj::` marker. -/

/-- `let vs := 0; if c { vs := 1 }; vs`, the tail the single variable passed to
    `f` or the tuple of the variables. -/
def ifJoinBody (vs : List String) : TExpr :=
  vs.foldr (fun v acc => .mk (.letBind v (.mk (.lit (.int 0)) .unknown) acc) .unknown)
    (.mk (.seq
      (.mk (.ifThenElse (.mk (.var "c") .unknown)
        (vs.foldr (fun v acc =>
            .mk (.seq (.mk (.assign v (.mk (.lit (.int 1)) .unknown)) .unit) acc) .unit)
          (.mk .unitVal .unit))
        (.mk .unitVal .unit)) .unit)
      (match vs with
       | [v] => .mk (.app "f" [.mk (.var v) .unknown]) .unknown
       | _ => .mk (.tuple (vs.map fun v => .mk (.var v) .unknown)) .unknown)) .unknown)

#guard (emitLiteralBodies [] [] [] [] []
    ([["x"], ["x", "y"], ["x", "y", "z"]].map fun vs =>
      ("f", tPipelineFull [] (tThreadMut true (ifJoinBody vs))))).all fun (_, e) =>
  let s := toLeanImpExpr e
  !(s.contains "_mtup") && !(s.contains "::proj::")

/-! ## Projection of a borrowed tuple, functional record update, and a trait
    method called through a bound beside its only `impl`

* A parameter `aggnonce: &([u8; 33], [u8; 33])` (MuSig2) carries the type
  `&(A, B)`; its projection `aggnonce.1` renders through the pointee's arity.
* `Session { send_ck: v, ..self }` (Double Ratchet) lists only the written
  fields; the constructor takes every field in declaration order, the others
  read from the base.
* `crypto.ghash_multiply(h, x)` with `crypto: C`, `C: GcmCrypto` (AES-GCM) is a
  `Deps` field named `GcmCrypto_ghash_multiply`, because the crate also defines
  a function `ghash_multiply`; the only `impl GcmCrypto for RealGcm` then names
  its method `GcmCrypto_RealGcm_ghash_multiply`. -/

/-- A variable of type `&(A, B)`, projected at component `1`. -/
def refPairProjTyped : TExpr :=
  .mk (.proj (.mk (.var "t") (.ref (.tuple [.unknown, .unknown]) false)) 1) .unknown

#guard toLean (markNamedProj refPairProjTyped).erase == "t.2"

open Lean in
/-- `S { b: v, ..s }`, with the base in the form `fru`. -/
def fruAdtJson (fru : Json) : Json :=
  haxNode (Json.mkObj [("Adt", Json.mkObj [
    ("info", Json.mkObj [("variant", mkDefIdJson "k" [defIdSeg "TypeNs" "S"])]),
    ("fields", Json.arr #[Json.mkObj [
      ("field", mkDefIdJson "k" [defIdSeg "TypeNs" "S", defIdSeg "ValueNs" "b"]),
      ("value", haxVarRef "v")]]),
    ("base", fru)])])

open Lean in
/-- The base `s` of a functional record update, as hax 0.4 exports it. -/
def fruBase04 : Json :=
  Json.mkObj [("Base", Json.mkObj [("base", haxVarRef "s"), ("field_types", Json.arr #[])])]

open Lean in
/-- The base `s` of a functional record update, as hax 0.3 exports it. -/
def fruBase03 : Json :=
  Json.mkObj [("base", haxVarRef "s"), ("field_types", Json.arr #[])]

/-- The constructor of `S { a, b, c }` with `b := v` and `a`, `c` read from `s`. -/
def fruExpected : ImpExpr :=
  .app "S" [.app ".a" [.var "s"], .var "v", .app ".c" [.var "s"]]

#guard (HaxAdapter.parseHaxTExpr (fruAdtJson fruBase04)
    { structFields := [("S", ["a", "b", "c"])] }).toOption.map TExpr.erase == some fruExpected
#guard (HaxAdapter.parseHaxTExpr (fruAdtJson fruBase03)
    { structFields := [("S", ["a", "b", "c"])] }).toOption.map TExpr.erase == some fruExpected

open Lean in
/-- A `DefId` in the `{contents: {value}}` form of a resolved export. -/
def resolvedDefId (segs : List Json) : Json :=
  Json.mkObj [("contents", Json.mkObj [("value", mkDefIdJson "k" segs)])]

open Lean in
/-- The callee of `crypto.ghash_multiply(h, x)` with `crypto: C`, `C: GcmCrypto`. -/
def boundGhashGlobalName : Json :=
  Json.mkObj [("item", Json.mkObj [("value", Json.mkObj [
    ("def_id", mkDefIdJson "k"
      [defIdSeg "TypeNs" "gcm", defIdSeg "TypeNs" "GcmCrypto", defIdSeg "ValueNs" "ghash_multiply"]),
    ("in_trait", Json.mkObj [("impl", Json.mkObj [("LocalBound", Json.mkObj [])])])])])]

#guard HaxAdapter.boundTraitMethodCall? boundGhashGlobalName == some ("GcmCrypto", "ghash_multiply")

open Lean in
/-- An export with the function `ghash_multiply`, the only `impl GcmCrypto for
    RealGcm` (interning id `7`) with the method `ghash_multiply(self, ..)`, and,
    when `bound`, a function calling the trait method through a bound. -/
def ghashExport (bound : Bool) : Json :=
  let fnItem (n : String) (body : Json) : Json := Json.mkObj [
    ("def_id", mkDefIdJson "k" [defIdSeg "TypeNs" "gcm", defIdSeg "ValueNs" n]),
    ("kind", Json.mkObj [("Fn", Json.mkObj [("body", body)])])]
  let selfParam := Json.mkObj [("pat", haxNode (Json.mkObj [("Binding", Json.mkObj [
    ("var", Json.mkObj [("name", Json.str "self")])])]))]
  let implItem := Json.mkObj [
    ("owner_id", Json.mkObj [("contents", Json.mkObj [
      ("id", (7 : Json)), ("value", Json.mkObj [("is_local", Json.bool true)])])]),
    ("kind", Json.mkObj [("Impl", Json.mkObj [
      ("of_trait", Json.mkObj [("value", Json.mkObj [("def_id",
        resolvedDefId [defIdSeg "TypeNs" "gcm", defIdSeg "TypeNs" "GcmCrypto"])])]),
      ("self_ty", Json.mkObj [("value", Json.mkObj [("Adt", Json.mkObj [("value",
        Json.mkObj [("def_id", resolvedDefId [defIdSeg "TypeNs" "RealGcm"])])])])]),
      ("items", Json.arr #[Json.mkObj [
        ("ident", Json.arr #[Json.str "ghash_multiply"]),
        ("kind", Json.mkObj [("Fn", Json.mkObj [("params", Json.arr #[selfParam])])])]])])])]
  let call := haxNode (Json.mkObj [("Call", Json.mkObj [
    ("fun", haxNode (Json.mkObj [("GlobalName", boundGhashGlobalName)])),
    ("args", Json.arr #[haxVarRef "crypto"])])])
  Json.arr (#[fnItem "ghash_multiply" (haxVarRef "h"), implItem]
    ++ (if bound then #[fnItem "gcm_ghash_step" call] else #[]))

#guard HaxAdapter.buildTraitImplMethodMap (ghashExport true)
  == [(7, "ghash_multiply", "GcmCrypto_RealGcm_ghash_multiply")]
#guard HaxAdapter.buildTraitImplMethodMap (ghashExport false)
  == [(7, "ghash_multiply", "GcmCrypto_ghash_multiply")]

/-! ## Call signatures from declared parameters

The signature `extractCallSignaturesFromFile` records for a call to a `Fn` item
of the export names its parameters after the item's `params`, and takes the
declared type of a parameter whose argument type is unknown. A call to a
function the export does not define keeps the positional names `arg{i}`.
`fnDefParams?` reads the `params` of the item body when the definition has no
`params` field. -/

open Lean in
/-- A function parameter `name : bool` as hax exports it. -/
def boolParamJson (name : String) : Json :=
  Json.mkObj [("pat", haxNode (Json.mkObj [("Binding", Json.mkObj [
      ("var", Json.mkObj [("name", Json.str name)])])])),
    ("ty", Json.mkObj [("value", Json.str "Bool")])]

open Lean in
/-- A top-level `Fn` item `nm` of crate `k` with parameters `params` and body
    expression `body`, in the hax 0.4 item-body form. -/
def fnItemWithParams (nm : String) (params : Array Json) (body : Json) : Json :=
  Json.mkObj [
    ("def_id", resolvedDefId [defIdSeg "ValueNs" nm]),
    ("kind", Json.mkObj [("Fn", Json.mkObj [
      ("ident", Json.arr #[Json.str nm]),
      ("def", Json.mkObj [("params", Json.arr params),
        ("body", Json.mkObj [("expr", body), ("params", Json.arr params)])])])])]

open Lean in
/-- A call of the function `nm` of crate `k` on a `bool` argument and an
    argument of unknown type (`Never`). -/
def callTwoJson (nm : String) : Json :=
  haxNodeT (Json.mkObj [("value", Json.str "Bool")]) (Json.mkObj [("Call", Json.mkObj [
    ("fun", haxNode (Json.mkObj [("GlobalName", Json.mkObj [("item", Json.mkObj [
      ("value", Json.mkObj [("def_id", resolvedDefId [defIdSeg "ValueNs" nm])])])])])),
    ("args", Json.arr #[haxVarRefT (Json.mkObj [("value", Json.str "Bool")]) "x",
      haxVarRefT (Json.mkObj [("value", Json.str "Never")]) "y"])])])

open Lean in
/-- An export defining `f (a k : bool)` and `g`, whose body calls `f` and the
    function `h` the export does not define. -/
def declaredParamsExport : Json :=
  Json.arr #[fnItemWithParams "f" #[boolParamJson "a", boolParamJson "k"] (haxVarRef "a"),
    fnItemWithParams "g" #[] (haxNode (Json.mkObj [("Tuple", Json.arr #[
      callTwoJson "f", callTwoJson "h"])]))]

#guard (HaxAdapter.extractCallSignaturesFromFile declaredParamsExport).map (fun (n, ti) =>
    (n, ti.paramTypes.map fun (p, t) => (p, t.isUnknown)))
  == [("f", [("a", false), ("k", false)]), ("h", [("arg0", false), ("arg1", true)])]

#guard (HaxAdapter.fnDefParams? (Lean.Json.mkObj [("body", Lean.Json.mkObj [
    ("expr", haxVarRef "a"), ("params", Lean.Json.arr #[boolParamJson "a"])])])).map (·.size)
  == some 1

/-! ## Associated types in signatures

A projection `C::NttForm` in the type of a function parameter and of a call
argument is read at the type the trait `impl` blocks of the export give
`NttForm` (`HaxAdapter.resolveAssocTypes`), when they give exactly one; with
no or two such `impl` blocks it is the opaque type `PolyRing_NttForm`
(`HaxAdapter.assocOpaqueName`). The call-site types
are those the `Deps` class of the typed path is printed from
(`collectTAppCalls`). -/

open Lean in
/-- The projection type `C::NttForm`. -/
def nttFormTyJson : Json :=
  Json.mkObj [("value", Json.mkObj [("Alias", nttFormProjJson "C")])]

open Lean in
/-- A function parameter `name : C::NttForm`. -/
def nttFormParamJson (name : String) : Json :=
  Json.mkObj [("pat", haxNode (Json.mkObj [("Binding", Json.mkObj [
      ("var", Json.mkObj [("name", Json.str name)])])])),
    ("ty", nttFormTyJson)]

open Lean in
/-- A call `h(s)` of a function the export does not define, on the variable
    `s : C::NttForm`. -/
def callNttFormJson : Json :=
  haxNodeT (Json.mkObj [("value", Json.str "Bool")]) (Json.mkObj [("Call", Json.mkObj [
    ("fun", haxNode (Json.mkObj [("GlobalName", Json.mkObj [("item", Json.mkObj [
      ("value", Json.mkObj [("def_id", resolvedDefId [defIdSeg "ValueNs" "h"])])])])])),
    ("args", Json.arr #[haxVarRefT nttFormTyJson "s"])])])

/-- An export defining `g (s : C::NttForm)`, whose body is `h(s)`, beside the
    items `impls`. -/
def assocSigExport (impls : List Lean.Json) : Lean.Json :=
  .arr (#[fnItemWithParams "g" #[nttFormParamJson "s"] callNttFormJson] ++ impls.toArray)

/-- The argument types of the call of `h` recorded by
    `extractCallSignaturesFromFile`. -/
def assocCallSigArgs (impls : List Lean.Json) : Option (List ImpType) :=
  ((HaxAdapter.extractCallSignaturesFromFile (assocSigExport impls)).lookup "h").map
    (·.paramTypes.map (·.2))

/-- The parameter types of `g` and the argument types of its call of `h` on
    the typed path (`parseHaxFileWithTExpr`). -/
def assocTypedSig (impls : List Lean.Json) : Option (List ImpType × List ImpType) :=
  match HaxAdapter.parseHaxFileWithTExpr (assocSigExport impls) with
  | .ok (_, fnTypes, rawTdefs, _) => do
    let ti ← fnTypes.lookup "g"
    let te ← rawTdefs.lookup "g"
    let (_, _, argTys, _) ← (collectTAppCalls te).find? (·.1 == "h")
    pure (ti.paramTypes.map (·.2), argTys)
  | .error _ => none

/-- Whether a type is the struct type `Inner`. -/
def isInnerTy : ImpType → Bool
  | .adt "Inner" _ => true
  | _ => false

-- One `impl` gives `NttForm` the type `Inner`: the call signature, the
-- parameter and the call-site argument have the type `Inner`.
#guard (assocCallSigArgs [AssocFieldType.polyRingImplJson "Inner"]).map (·.map isInnerTy)
  == some [true]
#guard (assocTypedSig [AssocFieldType.polyRingImplJson "Inner"]).map
    (fun (ps, as) => (ps.map isInnerTy, as.map isInnerTy))
  == some ([true], [true])

/-- Whether a type is the opaque type `PolyRing_NttForm` of the projection. -/
def isNttFormTy : ImpType → Bool
  | .adt "PolyRing_NttForm" [] => true
  | _ => false

-- Two `impl` blocks with different types: the call signature, the parameter
-- and the call-site argument have the opaque type `PolyRing_NttForm`.
#guard (assocCallSigArgs [AssocFieldType.polyRingImplJson "Inner",
    AssocFieldType.polyRingImplJson "Other"]).map (·.map isNttFormTy)
  == some [true]
#guard (assocTypedSig [AssocFieldType.polyRingImplJson "Inner",
    AssocFieldType.polyRingImplJson "Other"]).map
    (fun (ps, as) => (ps.map isNttFormTy, as.map isNttFormTy))
  == some ([true], [true])

-- No `impl`: the same opaque type.
#guard (assocTypedSig []).map
    (fun (ps, as) => (ps.map isNttFormTy, as.map isNttFormTy))
  == some ([true], [true])

/-! An export in the inline form `Hax.resolveIds` gives an id-table export:
each type node `{"id": n, "value": v}` carries the one value `v` of entry `n`,
shared between its occurrences. `resolveAssocTypes` and `keepTypeParams`
rewrite such an export to the inline form of the id-table export rewritten
entry by entry. -/

namespace AssocShared

open Lean

/-- The type node `{"id": n, "value": v}`. -/
def idTy (n : Nat) (v : Json) : Json := Json.mkObj [("id", n), ("value", v)]

/-- `impl PolyRing for _ { type NttForm = ty; }`. -/
def polyRingImplTyJson (ty : Json) : Json :=
  Json.mkObj [("kind", Json.mkObj [("Impl", Json.mkObj [
    ("of_trait", Json.mkObj [("value", Json.mkObj [("def_id", Json.mkObj [("contents",
      Json.mkObj [("value", Json.mkObj [("krate", "k"), ("path", Json.arr
        #[Json.mkObj [("data", Json.mkObj [("TypeNs", "poly")])],
          Json.mkObj [("data", Json.mkObj [("TypeNs", "PolyRing")])]])])])])])]),
    ("items", Json.arr #[Json.mkObj [("ident", Json.arr #[Json.str "NttForm", Json.null]),
      ("kind", Json.mkObj [("Type", Json.mkObj [("ty", ty)])])]])])])]

/-- The inline form of the id-table export with entries `0 ↦ Inner`,
    `1 ↦ e1` and `2 ↦ (t, t, Inner)`, where `t` is entry `proj`, and the items
    `{ty: 2}`, `{ty: 2}`, `{ty: proj}` and `impl PolyRing` with
    `NttForm = Inner`. Each entry is one value shared by its occurrences. -/
def sharedExport (proj : Nat) (e1 : Json) : Json :=
  let inner := idTy 0 ((AssocFieldType.adtTyJson "Inner").getObjValD "value")
  let t := if proj == 0 then inner else idTy 1 e1
  let tup := idTy 2 (Json.mkObj [("Tuple", Json.arr #[t, t, inner])])
  Json.arr #[Json.mkObj [("ty", tup)], Json.mkObj [("ty", tup)], Json.mkObj [("ty", t)],
    polyRingImplTyJson inner]

/-- The projection `C::NttForm` as a type value. -/
def projTy : Json := Json.mkObj [("Alias", nttFormProjJson "C")]

-- The projection `C::NttForm` (entry 1), named three times, is read at
-- `Inner` (entry 0) at each occurrence.
#guard HaxAdapter.resolveAssocTypes (sharedExport 1 projTy) == sharedExport 0 projTy

-- The projection on the type parameter `C` is the type variable
-- `(PolyRing.NttForm C)` at each occurrence.
#guard ClassEmit.keepTypeParams (sharedExport 1 projTy) ==
  sharedExport 1 (Json.mkObj [("TypeVar", "(PolyRing.NttForm C)")])

end AssocShared

/-! The chunked parse of an inline export interns its id nodes
(`Json.Chunked.internIds`): a node `{"id": n, "value": v}` whose value equals the value
recorded for `n` is the recorded node. The parsed value equals that of the whole-file
parse at every threshold, for a node repeated inside one slice, a node assembled from
split members, an id met again with another value, and an empty object and array. -/

namespace InternIds

/-- An inline export `{"Legacy": items}` whose id `3` occurs twice with one value, nested
over id `1`, and whose id `1` occurs again with another value and with the first. -/
def inlineExport : String :=
  "{\"Legacy\": [{\"ty\": {\"id\": 3, \"value\": {\"A\": [{\"id\": 1, \"value\": 7}, 1.0]}}}, " ++
  "{\"ty\": {\"id\": 3, \"value\": {\"A\": [{\"id\": 1, \"value\": 7}, 1.0]}}}, " ++
  "{\"id\": 1, \"value\": 8}, {\"id\": 1, \"value\": 7}, {}, []]}"

#guard [0, 1, 5, 20, 40, 100000].all fun t =>
  (Hax.Json.Chunked.chunkedParse t inlineExport).toOption ==
    (Hax.Json.parseJsonString inlineExport).toOption

end InternIds

/-! ## Modulus-tagged field calls

A call of a `primeir_hax::Field` method resolved to a field `impl` of the crate
takes the head `<method>#p<modulus>`. The head prints as the runtime field
operation: `Hax.field_<method> p` on integers at a modulus below `2^64`, and
`Hax.field_<method>_wide p` on limb arrays at a modulus `p ≥ 2^64`. An `impl`
on a newtype over `[u64; n]` is a field `impl` when `n` is the number of
`64`-bit limbs of its modulus; its `ZERO` and `ONE` are limb-array literals,
and the newtype is erased to `[u64; n]`. -/

namespace FieldTagged

-- The narrow heads print as the integer field operations.
#guard widthAwareRuntime "mul#p2013265921" == "Hax.field_mul 2013265921"
#guard widthAwareRuntime "square#p2013265921" == "Hax.field_square 2013265921"
#guard toLean (.app "mul#p2013265921" [.var "beta", .var "inv2"]) ==
  "Hax.field_mul 2013265921 beta inv2"
-- The wide heads (`2^130 - 5`) print as the limb-array field operations.
#guard widthAwareRuntime "mul#p1361129467683753853853498429727072845819" ==
  "Hax.field_mul_wide 1361129467683753853853498429727072845819"
#guard widthAwareRuntime "neg#p1361129467683753853853498429727072845819" ==
  "Hax.field_neg_wide 1361129467683753853853498429727072845819"
-- A head of a method outside the field interface, or a tag that is not a
-- modulus, keeps its rendering.
#guard widthAwareRuntime "wrapping_add#64" == "Hax.wrapping_add_w 64"
#guard widthAwareRuntime "mul#pq" == "Hax.mul"

/-- The modulus `2^130 - 5`. -/
def p130 : Nat := 2 ^ 130 - 5

open Lean in
/-- The type `u64`. -/
def u64TyJson : Json := intTyJson "Uint" "U64"

open Lean in
/-- The type `[u64; n]`. -/
def u64ArrTyJson (n : Nat) : Json :=
  Json.mkObj [("Array", Json.mkObj [("generic_args", Json.arr
    #[Json.mkObj [("Type", u64TyJson)],
      Json.mkObj [("Const", Json.mkObj [("contents", Json.mkObj [("Literal", Json.mkObj [
        ("Int", Json.mkObj [("Uint", Json.arr #[Json.str (toString n), Json.str "Usize"])])])])])]])])]

open Lean in
/-- The `u64` literal `n`. -/
def u64LitJson (n : Nat) : Json :=
  haxNodeT u64TyJson (Json.mkObj [("Literal", Json.mkObj [("lit", Json.mkObj [("node",
    Json.mkObj [("Int", Json.arr #[Json.str (toString n), Json.str "U64"])])])])])

open Lean in
/-- `pub struct <name>(<inner>);`. -/
def newtypeJson (name : String) (inner : Json) : Json :=
  structItemJson name (Json.mkObj [("Tuple", Json.arr #[Json.arr #[Json.mkObj [("ty", inner)]]])])

open Lean in
/-- `impl primeir_hax::Field for <self> { const MODULUS_LE = [<limbs>]; }`, with the
    interning id `id`. -/
def fieldImplJson (id : Nat) (self : String) (limbs : List Nat) : Json :=
  let body := haxNodeT (u64ArrTyJson limbs.length)
    (Json.mkObj [("Array", Json.mkObj [("fields", Json.arr (limbs.map u64LitJson).toArray)])])
  Json.mkObj [
    ("owner_id", Json.mkObj [("contents", Json.mkObj [("id", Json.num id),
      ("value", Json.mkObj [("is_local", Json.bool true)])])]),
    ("kind", Json.mkObj [("Impl", Json.mkObj [
      ("of_trait", Json.mkObj [("value", Json.mkObj [("def_id", Json.mkObj [("contents",
        Json.mkObj [("value", mkDefIdJson "primeir_hax" [defIdSeg "TypeNs" "Field"])])])])]),
      ("self_ty", AssocFieldType.adtTyJson self),
      ("items", Json.arr #[Json.mkObj [("ident", Json.arr #[Json.str "MODULUS_LE", Json.null]),
        ("kind", Json.mkObj [("Const", Json.arr #[Json.null, body])])]])])])]

/-- The field `impl` map of an export of the items `items`. -/
def fieldImpls (items : List Lean.Json) : List (Nat × String × Nat × Nat) :=
  let j := Lean.Json.arr items.toArray
  HaxAdapter.buildFieldImplMap j (HaxAdapter.buildNewtypeMap j)

/-- The little-endian limbs of `2^130 - 5`. -/
def p130Limbs : List Nat := [2 ^ 64 - 5, 2 ^ 64 - 1, 3]

-- A newtype over `[u64; 3]` at `2^130 - 5` is a field `impl` with three limbs.
#guard fieldImpls [newtypeJson "Fe130" (u64ArrTyJson 3), fieldImplJson 7 "Fe130" p130Limbs]
  == [(7, "Fe130", p130, 3)]
-- A newtype over `u64` at a modulus below `2^64` is a field `impl` with one limb.
#guard fieldImpls [newtypeJson "BabyBear" u64TyJson, fieldImplJson 5 "BabyBear" [2013265921]]
  == [(5, "BabyBear", 2013265921, 1)]
-- A limb count that is not the one of the modulus is refused: `[u64; 2]` and
-- `[u64; 4]` at `2^130 - 5`, and `u64` at a modulus `p ≥ 2^64`.
#guard fieldImpls [newtypeJson "Fe130" (u64ArrTyJson 2), fieldImplJson 7 "Fe130" p130Limbs]
  == []
#guard fieldImpls [newtypeJson "Fe130" (u64ArrTyJson 4), fieldImplJson 7 "Fe130" p130Limbs]
  == []
#guard fieldImpls [newtypeJson "Fe130" u64TyJson, fieldImplJson 7 "Fe130" p130Limbs] == []

/-- The adapter state with the field `impl` of `2^130 - 5` on three limbs. -/
def wideMap : HaxAdapter.ImplSelfTypeMap := { fieldImpls := [(7, "Fe130", p130, 3)] }

open Lean in
/-- The `GlobalName` of the item `item` of the trait `Field` resolved to the
    `impl` with the interning id `id`. -/
def fieldItemJson (id : Nat) (item : String) : Json :=
  Json.mkObj [("item", Json.mkObj [("value", Json.mkObj [
    ("def_id", Json.mkObj [("contents", Json.mkObj [("value",
      mkDefIdJson "primeir_hax" [defIdSeg "TypeNs" "Field", defIdSeg "ValueNs" item])])]),
    ("in_trait", Json.mkObj [("impl", Json.mkObj [("Concrete", Json.mkObj [("value",
      Json.mkObj [("def_id", Json.mkObj [("contents", Json.mkObj [("id", Json.num id)])])])])])])])])]

-- `ZERO` and `ONE` of the wide `impl` are limb-array literals.
#guard (HaxAdapter.fieldConstLit? (fieldItemJson 7 "ONE") wideMap).map
    (fun k => (TExpr.mk k .unknown).erase)
  == some (.app "array_lit" [.lit (.int 1), .lit (.int 0), .lit (.int 0)])
#guard (HaxAdapter.fieldConstLit? (fieldItemJson 7 "ZERO") wideMap).map
    (fun k => (TExpr.mk k .unknown).erase)
  == some (.app "array_lit" [.lit (.int 0), .lit (.int 0), .lit (.int 0)])

-- A call of `mul` resolved to the wide `impl` takes the modulus-tagged head.
#guard (match HaxAdapter.parseHaxTExpr (haxNode (Lean.Json.mkObj [("Call", Lean.Json.mkObj [
      ("fun", haxNode (Lean.Json.mkObj [("GlobalName", fieldItemJson 7 "mul")])),
      ("args", Lean.Json.arr #[haxVarRef "a", haxVarRef "b"])])])) wideMap with
    | .ok e => e.erase
    | .error _ => .unitVal)
  == .app "mul#p1361129467683753853853498429727072845819" [.var "a", .var "b"]

-- The wide newtype erases to `[u64; 3]`: in a type, and at a construction from
-- a limb array.
#guard HaxAdapter.eraseFieldNewtypeTy [("Fe130", .array (.uint .w64) 3)]
    (.tuple [.adt "k::Fe130" [], .bool])
  == .tuple [.array (.uint .w64) 3, .bool]
#guard (HaxAdapter.tEraseFieldNewtypes [("Fe130", .array (.uint .w64) 3)]
    (.mk (.app "Fe130" [.mk (.var "x") (.array (.uint .w64) 3)]) (.adt "Fe130" []))).erase
  == .var "x"

/-! A function generic over `F : primeir_hax::Field` is specialised at the self
type of the crate's one field `impl` (`HaxAdapter.specializeFieldGenerics`). -/

open Lean in
/-- The `def_id` node of the path `segs` of the crate `k`. -/
def localDefIdJson (segs : List Json) : Json :=
  Json.mkObj [("contents", Json.mkObj [("value", mkDefIdJson "k" segs)])]

open Lean in
/-- The type parameter `F`. -/
def paramFJson : Json := Json.mkObj [("Param", Json.mkObj [("index", Json.num 0),
  ("name", Json.str "F")])]

open Lean in
/-- The trait reference `F : primeir_hax::Field`. -/
def fieldOfFJson : Json :=
  Json.mkObj [("def_id", Json.mkObj [("contents", Json.mkObj [("value",
      mkDefIdJson "primeir_hax" [defIdSeg "TypeNs" "Field"])])]),
    ("generic_args", Json.arr #[Json.mkObj [("Type", Json.mkObj [("value", paramFJson)])]])]

open Lean in
/-- The call `F::mul(a, b)` through the bound `F : primeir_hax::Field`. -/
def boundMulCallJson : Json :=
  haxNode (Json.mkObj [("Call", Json.mkObj [
    ("fun", haxNode (Json.mkObj [("GlobalName", Json.mkObj [("item", Json.mkObj [("value",
      Json.mkObj [("def_id", Json.mkObj [("contents", Json.mkObj [("value",
          mkDefIdJson "primeir_hax" [defIdSeg "TypeNs" "Field", defIdSeg "ValueNs" "mul"])])]),
        ("in_trait", Json.mkObj [("impl", Json.mkObj [("LocalBound", Json.mkObj [
          ("path", Json.arr #[]),
          ("trait", Json.mkObj [("value", Json.mkObj [("value", fieldOfFJson)])])])])])])])])])),
    ("args", Json.arr #[haxVarRef "a", haxVarRef "b"])])])

open Lean in
/-- `fn gmul<F: Field>(a: F, b: F) -> F { a.mul(b) }`. -/
def genericMulFnJson : Json :=
  Json.mkObj [
    ("owner_id", localDefIdJson [defIdSeg "ValueNs" "gmul"]),
    ("kind", Json.mkObj [("Fn", Json.mkObj [
      ("generics", Json.mkObj [("bounds", Json.arr #[Json.mkObj [("kind", Json.mkObj [("value",
        Json.mkObj [("Trait", Json.mkObj [("trait_ref", Json.mkObj [("value",
          fieldOfFJson)])])])])]])]),
      ("def", Json.mkObj [("ty", Json.mkObj [("value", paramFJson)]),
        ("body", boundMulCallJson)])])])]

open Lean in
/-- A function whose body refers to `gmul` at the type `t`. -/
def gmulUserJson (t : Json) : Json :=
  Json.mkObj [
    ("owner_id", localDefIdJson [defIdSeg "ValueNs" "user"]),
    ("kind", Json.mkObj [("Fn", Json.mkObj [("def", Json.mkObj [("body", Json.mkObj [
      ("def_id", localDefIdJson [defIdSeg "ValueNs" "gmul"]),
      ("generic_args", Json.arr #[Json.mkObj [("Type", t)]])])])])])]

/-- The export of a `BabyBear` field `impl`, `gmul` and a use of `gmul` at `t`. -/
def specExport (t : Lean.Json) : Lean.Json :=
  .arr #[newtypeJson "BabyBear" u64TyJson, fieldImplJson 5 "BabyBear" [2013265921],
    genericMulFnJson, gmulUserJson t]

/-- The body of `gmul` in the specialised export of `specExport t`. -/
def specializedGmulBody (t : Lean.Json) : Option Lean.Json := do
  let j ← (HaxAdapter.specializeFieldGenerics (specExport t)).toOption
  let fn ← (j.getArrVal? 2 >>= (·.getObjVal? "kind") >>= (·.getObjVal? "Fn")
    >>= (·.getObjVal? "def")).toOption
  (fn.getObjVal? "body").toOption

/-- The adapter state with the `BabyBear` field `impl`. -/
def bbMap : HaxAdapter.ImplSelfTypeMap := { fieldImpls := [(5, "BabyBear", 2013265921, 1)] }

-- Used at `BabyBear`, the bound call of `gmul` takes the modulus-tagged head.
#guard (do
    let body ← specializedGmulBody (AssocFieldType.adtTyJson "BabyBear")
    (HaxAdapter.parseHaxTExpr body bbMap).toOption.map (fun (e : TExpr) => e.erase))
  == some (.app "mul#p2013265921" [.var "a", .var "b"])
-- Used at a type other than `BabyBear`, the export is refused.
#guard (HaxAdapter.specializeFieldGenerics (specExport (AssocFieldType.adtTyJson "Other"))
  matches .error _)
-- With two field `impl`s the export is refused.
#guard (HaxAdapter.specializeFieldGenerics (.arr #[newtypeJson "BabyBear" u64TyJson,
    newtypeJson "KoalaBear" u64TyJson, fieldImplJson 5 "BabyBear" [2013265921],
    fieldImplJson 6 "KoalaBear" [2130706433], genericMulFnJson])
  matches .error _)

end FieldTagged

namespace FrontAdapterFixes

/-! ## Binders, early exits and constructor heads of the typed parse

A closure parameter with a tuple pattern is a parameter `_clo<k>` destructured
in front of the body (`HaxAdapter.tClosureBinders`); a closure parameter with
another pattern is refused. A `?` in an operand of an operator, or in the
condition of an `if`, is bound in front of it (`HaxAdapter.tFloatEarlyExitOperands`);
in the right operand of `&&` or `||` it is refused. A raw borrow is refused. A
leading `let mut p = p;` on a parameter `p` is dropped
(`HaxAdapter.tDropParamRebinds`), and a local read outside the translation of its
binder is refused (`HaxAdapter.tUnboundLocals`). A variant of an enum of the crate
is the head `E::V` (`HaxAdapter.crateVariantHead?`), so that neither a builtin
head nor a `Deps` field takes it. -/

open Lean Hax.HaxAdapter QuestionMarkExport

/-- The erasure of the typed parse of `j`; `none` when the parse fails. -/
def tParse (j : Json) : Option ImpExpr := ((parseHaxTExpr j).map (·.erase)).toOption

/-- Whether the typed parse of `j` is refused with a message starting with `pre`. -/
def tRefused (j : Json) (pre : String) : Bool :=
  match parseHaxTExpr j with
  | .ok _ => false
  | .error e => e.startsWith pre

/-- The pattern `(p₁, …, pₙ)`. -/
def tuplePatJ (ps : List Json) : Json :=
  Json.mkObj [("ty", tyJ (Json.mkObj [("Tuple", Json.arr #[])])),
    ("contents", Json.mkObj [("Tuple", Json.mkObj [("subpatterns", Json.arr ps.toArray)])])]

/-- The closure with parameter patterns `pats` and body `body`. -/
def closureJ (pats : List Json) (body : Json) : Json :=
  nodeJ u32J (Json.mkObj [("Closure", Json.mkObj [
    ("params", Json.arr (pats.map fun p => Json.mkObj [("pat", p)]).toArray), ("body", body)])])

/-- The tuple `(x₁, …, xₙ)`. -/
def tupleJ (xs : List Json) : Json :=
  nodeJ u32J (Json.mkObj [("Tuple", Json.mkObj [("fields", Json.arr xs.toArray)])])

/-- `|(r, w)| (w, r)`. -/
def swapClosure : Json :=
  closureJ [tuplePatJ [bindPatJ "r", bindPatJ "w"]] (tupleJ [varJ u32J "w", varJ u32J "r"])

-- The tuple parameter is `_clo0`, destructured into `r` and `w` in front of the
-- body (`ImpExpr.beq` has no `lam` arm, so parameters and body are compared apart).
#guard match tParse swapClosure with
  | some (.lam ps body) => ps == ["_clo0"] &&
    body == .letBind "r" (.proj (.var "_clo0") 0) (.letBind "w" (.proj (.var "_clo0") 1)
      (.tuple [.var "w", .var "r"]))
  | _ => false
-- A closure parameter with a variant pattern is refused.
#guard tRefused (closureJ [cfPatJ "Break" (bindPatJ "x")] (varJ u32J "x"))
  "unsupported construct: a closure parameter pattern"

/-- `a op b`, of type `bool`. -/
def binaryJ (op : String) (a b : Json) : Json :=
  nodeJ (tyJ (Json.str "Bool")) (Json.mkObj [("Binary", Json.mkObj [
    ("op", Json.str op), ("lhs", a), ("rhs", b)])])

-- `o? == x`: the `match` of `o?` is bound in front of the comparison.
#guard tParse (binaryJ "Eq" optTry (varJ u32J "x")) ==
  some (.letBind "_try_o" optTryForm (.app "Eq" [.var "_try_o", .var "x"]))
-- `if o? == x { a } else { b }`: bound in front of the `if`.
#guard tParse (nodeJ u32J (Json.mkObj [("If", Json.mkObj [
    ("cond", binaryJ "Eq" optTry (varJ u32J "x")),
    ("then", varJ u32J "a"), ("else_opt", varJ u32J "b")])])) ==
  some (.letBind "_try_o" optTryForm
    (.ifThenElse (.app "Eq" [.var "_try_o", .var "x"]) (.var "a") (.var "b")))
-- `a && o? == x`: the right operand is evaluated only when `a` holds; refused.
#guard tRefused (nodeJ u32J (Json.mkObj [("LogicalOp", Json.mkObj [("op", Json.str "And"),
    ("lhs", varJ u32J "a"), ("rhs", binaryJ "Eq" optTry (varJ u32J "x"))])]))
  "unsupported construct: `?` in the right operand"

-- `&raw const x` is refused.
#guard tRefused (nodeJ u32J (Json.mkObj [("RawBorrow", Json.mkObj [("arg", varJ u32J "x")])]))
  "unsupported construct: a raw borrow"

/-- The `DefId` of the variant `v` of the enum `enum` of `krate`. -/
def variantDefIdJ (krate enum v : String) : Json :=
  let seg (n : String) := Json.mkObj [("data", Json.mkObj [("TypeNs", Json.str n)])]
  Json.mkObj [("contents", Json.mkObj [("value", Json.mkObj [
    ("krate", Json.str krate), ("kind", Json.str "Variant"), ("path", Json.arr #[seg enum, seg v]),
    ("parent", Json.mkObj [("contents", Json.mkObj [("value", Json.mkObj [
      ("krate", Json.str krate), ("kind", Json.str "Enum"), ("path", Json.arr #[seg enum])])])])])])]

/-- The construction of the variant `vd` from the fields `xs`. -/
def variantJ (vd : Json) (xs : List Json) : Json :=
  nodeJ u32J (Json.mkObj [("Adt", Json.mkObj [("info", Json.mkObj [("variant", vd)]),
    ("fields", Json.arr (xs.map fun x => Json.mkObj [("value", x)]).toArray)])])

-- `InstanceNode::And(x)` and `ComposedCommitment::Simple(x)` keep their enums:
-- `And` is no builtin head and `Simple` no `Deps` field.
#guard tParse (variantJ (variantDefIdJ "sigma_proofs" "InstanceNode" "And") [varJ u32J "x"]) ==
  some (.app "InstanceNode::And" [.var "x"])
#guard tParse (variantJ (variantDefIdJ "sigma_proofs" "ComposedCommitment" "Simple")
    [varJ u32J "x"]) == some (.app "ComposedCommitment::Simple" [.var "x"])
-- A variant of a `core` enum keeps its bare name, the key of the builtin table.
#guard tParse (variantJ (variantDefIdJ "core" "Option" "Some") [varJ u32J "x"]) ==
  some (.app "Some" [.var "x"])

/-- `fn f(p₁: u32, …) -> u32 { body }`. -/
def fnJ (params : List String) (body : Json) : Json :=
  Json.mkObj [("kind", Json.mkObj [("Fn", Json.mkObj [("def", Json.mkObj [
    ("params", Json.arr (params.map fun p =>
      Json.mkObj [("pat", bindPatJ p), ("ty", u32J)]).toArray),
    ("ret", u32J), ("body", body)])])])]

/-- The block `{ let n = init; tail }`. -/
def letBlockJ (n : String) (init tail : Json) : Json :=
  nodeJ u32J (Json.mkObj [("Block", Json.mkObj [
    ("stmts", Json.arr #[Json.mkObj [("kind", Json.mkObj [("Let", Json.mkObj [
      ("pattern", bindPatJ n), ("initializer", init)])])]]), ("expr", tail)])])

/-- The erased raw body of the parse of the function item `j`; `none` when the
    parse fails. -/
def itemBody (j : Json) : Option ImpExpr :=
  match parseHaxItemTExpr j with
  | .ok (some (_, raw, _, _)) => some raw.erase
  | _ => none

-- `fn f(out: u32) -> u32 { let mut out = out; out }` has the one parameter `out`.
#guard itemBody (fnJ ["out"] (letBlockJ "out" (varJ u32J "out") (varJ u32J "out"))) ==
  some (.letBind "out" (.var "out") (.var "out"))
-- A local `p` read with no binder is refused.
#guard (match parseHaxItemTExpr (fnJ ["out"] (tupleJ [varJ u32J "out", varJ u32J "p"])) with
  | .error e => e.startsWith "unsupported construct in `unknown_fn`: the local variables [p]"
  | .ok _ => false)

end FrontAdapterFixes

namespace FrontPrinterFixes

/-! ## Type parameters, declaration order, `from_elem` and Bool tests of the printer

The synthetic type parameter of an argument-position `impl Trait` is named
`impl_<Trait>_…` (`ClassEmit.typeParamLeanName`), and a method of a generic
`impl` block takes the type parameters of the block and of its own generics as
binders (`ClassEmit.genericImplMethods`), as does the instance of a generic trait
`impl`. Enums and newtype aliases are declared in dependency order
(`orderTypeDecls`). `vec![s; n]` with `s` a struct value is `from_elem s n`. A
Bool-typed variable in a condition is the test `b` or `!b`
(`markBoolTests`), and `!xs.is_empty()` is `!(Hax.is_empty xs)`. -/

open Lean

/-- `impl<G> Wrap<G> { fn new(message: impl Into<String>) }` in the export form of
    a hax `Impl` item, rewritten by `keepTypeParams`. -/
def wrapImplJson : Json :=
  let defId (name : String) : Json := Json.mkObj [("contents", Json.mkObj [("value",
    Json.mkObj [("krate", "k"), ("path", Json.arr #[Json.mkObj [("data",
      Json.mkObj [("TypeNs", .str name)])]])])])]
  let tparam (n : String) : Json := Json.mkObj [
    ("kind", Json.mkObj [("Type", Json.mkObj [("synthetic", true)])]),
    ("name", Json.mkObj [("Plain", Json.mkObj [("name", .str n)])])]
  ClassEmit.keepTypeParams (Json.arr #[Json.mkObj [("kind", Json.mkObj [("Impl", Json.mkObj [
    ("generics", Json.mkObj [("params", Json.arr #[tparam "G"]), ("bounds", Json.arr #[])]),
    ("of_trait", .null),
    ("self_ty", Json.mkObj [("value", Json.mkObj [("Adt", Json.mkObj [("value",
      Json.mkObj [("def_id", defId "Wrap")])])])]),
    ("items", Json.arr #[Json.mkObj [("ident", Json.arr #["new", .null]),
      ("generics", Json.mkObj [("params", Json.arr #[tparam "impl Into<String>"]),
        ("bounds", Json.arr #[])]),
      ("kind", Json.mkObj [("Fn", Json.mkObj [])])]])])])]])

-- An argument-position `impl Trait` is a type parameter with a Lean name.
#guard ClassEmit.typeParamLeanName "impl IntoIterator<Item = (G::Scalar, G)>"
  == "impl_IntoIterator_Item_G_Scalar_G"
#guard ClassEmit.typeParamLeanName "G" == "G"
#guard match HaxAdapter.parseHaxType (ClassEmit.keepTypeParams (Json.mkObj [("value",
    Json.mkObj [("Param", Json.mkObj [("index", 0), ("name", "impl Into<String>")])])])) with
  | .typeVar "impl_Into_String" => true | _ => false
-- The method of the generic `impl` binds the block's and its own type parameters.
#guard (ClassEmit.genericImplMethods [] wrapImplJson).map (fun g => (g.name, g.typeParams))
  == [("Wrap_new", ["G", "impl_Into_String"])]
#guard ({ genericFns := ClassEmit.genericImplMethods [] wrapImplJson } :
    ClassEmit.ClassHooks).addBinders "Wrap_new" "def Wrap_new (message : impl_Into_String) :=\nx\n"
  == "def Wrap_new {G : Type} [Inhabited G] {impl_Into_String : Type} [Inhabited impl_Into_String] (message : impl_Into_String) :=\nx\n"
-- The instance of a generic trait `impl` binds the block's type parameters.
#guard ({} : ClassEmit.ClassHooks).renderInstance (fun _ => none)
    { trait := "Ring", selfTy := .typeVar "G", fields := [("add", "Ring_add")],
      typeParams := ["G"] }
  == "instance {G : Type} [Inhabited G] : Ring G where\n  add := Ring_add\n"

-- An enum whose payload is a newtype follows the newtype's alias.
#guard ((toLeanCertifiedFileTyped [("f", .mk (.lit (.int 0)) .int)] "Test"
    (newtypes := [("Scalar", .array (.uint .w8) 32)])
    (enumMeta := [{ name := "E", variants := [{ name := "V", payload := [.adt "Scalar" []] }] }])).splitOn
  "noncomputable def «Scalar.mk» (x : Array (Int)) : Scalar := x\n\n/-- Rust enum definitions extracted from hax JSON. -/\ninductive E : Type where\n  | V : Scalar → E").length == 2

-- `let xs = vec![s; n]` with `s : Share`, a struct of two fields, keeps `s`.
#guard ((literalStructSteps [("Share", [("a", "int", .int), ("b", "int", .int)])] []
  [("f", .mk (.letBind "xs" (.mk (.app "from_elem" [.mk (.var "s") (.adt "Share" []),
      .mk (.var "n") (.uint .wsize)]) (.adt "Vec" [.adt "Share" [], .unknown]))
      (.mk (.var "xs") (.adt "Vec" [.adt "Share" [], .unknown]))) .unknown)]).map
  fun (_, t) => toLean t.erase 0) == ["let xs := Hax.from_elem s n\nxs"]

-- A Bool parameter is tested as `b` and negated as `!b`; `!xs.is_empty()` is a
-- Bool negation; neither is compared with `0`.
#guard toLeanDefTyped "g" (.mk (.letBind "b" (.mk (.var "b") .bool)
    (.mk (.ifThenElse (.mk (.var "b") .bool) (.mk (.lit (.int 1)) .int)
      (.mk (.lit (.int 2)) .int)) .int)) .int)
    (.ifThenElse (.var "b") (.ifThenElse (.app "Not" [.var "b"]) (.lit (.int 1)) (.lit (.int 2)))
      (.lit (.int 3)))
  == "def g (b : Bool) :=\n  if b then\n    if !b then\n      (1 : Int)\n    else\n      (2 : Int)\n  else\n    (3 : Int)\n"
#guard toLean (.ifThenElse (.app "Not" [.app "is_empty" [.var "xs"]]) (.lit (.int 1))
    (.lit (.int 2)))
  == "  if !(Hax.is_empty xs) then\n    (1 : Int)\n  else\n    (2 : Int)"
-- A name used at `bool` and at another known type is not marked.
#guard boolVarNames (.mk (.letBind "b" (.mk (.var "b") .bool) (.mk (.var "b") .int)) .int) == []

end FrontPrinterFixes

namespace BranchArrayState

/-- The body of Rust's
    `for k in 0..m { if c { failed = 4; } else { v[k] = true; } n += 1; }`
    on a `let mut` vector `v`, after local mutation: `v` is rebound only in the
    else branch of an `if` that is followed by further statements. -/
def elseWriteBody : ImpExpr :=
  .seq (.ifThenElse (.var "c")
      (.seq (.letBind "failed" (.lit (.int 4)) (.var "failed")) .unitVal)
      (.seq (.letBind "v" (.app "array_update" [.var "v", .var "k", .lit (.bool true)])
        (.var "v")) .unitVal))
    (.seq (.letBind "n" (.app "add" [.var "n", .lit (.int 1)]) (.var "n")) .unitVal)

#guard extractAccumulators elseWriteBody == ["failed", "v", "n"]

/-- The loop over `elseWriteBody`, followed by a read of its state. -/
def elseWriteLoop : ImpExpr :=
  .seq (.forFold "k" (.lit (.int 0)) (.var "m") elseWriteBody)
    (.tuple [.var "failed", .var "v", .var "n"])

-- The fold state contains `v`, and no rebinding is dropped.
#guard ((toLean elseWriteLoop 1 []).splitOn
  "Hax.foldRange (0 : Int) m (failed, v, n) fun k (failed, v, n) =>").length == 2
#guard droppedLoopState [] elseWriteLoop == []

/-- The then-branch twin:
    `for k in 0..m { if c { v[k] = true; n += 1; } else { failed = 4; } t += 1; }`. -/
def thenWriteBody : ImpExpr :=
  .seq (.ifThenElse (.var "c")
      (.seq (.letBind "v" (.app "array_update" [.var "v", .var "k", .lit (.bool true)])
          (.var "v"))
        (.seq (.letBind "n" (.app "add" [.var "n", .lit (.int 1)]) (.var "n")) .unitVal))
      (.seq (.letBind "failed" (.lit (.int 4)) (.var "failed")) .unitVal))
    (.seq (.letBind "t" (.app "add" [.var "t", .lit (.int 1)]) (.var "t")) .unitVal)

#guard extractAccumulators thenWriteBody == ["v", "n", "failed", "t"]

/-- The loop over `thenWriteBody`, followed by a read of its state. -/
def thenWriteLoop : ImpExpr :=
  .seq (.forFold "k" (.lit (.int 0)) (.var "m") thenWriteBody)
    (.tuple [.var "v", .var "n", .var "failed", .var "t"])

#guard ((toLean thenWriteLoop 1 []).splitOn
  "Hax.foldRange (0 : Int) m (v, n, failed, t) fun k (v, n, failed, t) =>").length == 2
#guard droppedLoopState [] thenWriteLoop == []

end BranchArrayState

namespace VariantFnValue

/-! ## A variant used as a function value

A variant of an enum of the crate used as a function value (`.map(E::V)`, a
`GlobalName` node of function type) is the eta-expansion `fun _ctor0 … => E::V
_ctor0 …` of its head (`HaxAdapter.variantCtorValue?`); at a node with no function
type it is refused. A variant of a `core` enum keeps its bare name. -/

open Lean Hax.HaxAdapter QuestionMarkExport FrontAdapterFixes

/-- The `GlobalName` node naming the item `vd`, of type `ty`. -/
def globalNameJ (vd ty : Json) : Json :=
  nodeJ ty (Json.mkObj [("GlobalName", Json.mkObj [
    ("item", Json.mkObj [("value", Json.mkObj [("def_id", vd)])])])])

/-- The function type `u32 -> u32`. -/
def u32ArrowJ : Json :=
  tyJ (Json.mkObj [("Arrow", Json.mkObj [("value", Json.mkObj [
    ("inputs", Json.arr #[u32J]), ("output", u32J)])])])

-- `E::V` as a function value is `fun _ctor0 => E::V _ctor0`.
#guard match tParse (globalNameJ (variantDefIdJ "sigma_proofs" "E" "V") u32ArrowJ) with
  | some (.lam ps body) => ps == ["_ctor0"] && body == .app "E::V" [.var "_ctor0"]
  | _ => false
-- Without a function type it is refused.
#guard tRefused (globalNameJ (variantDefIdJ "sigma_proofs" "E" "V") u32J)
  "unsupported construct: the enum variant `E::V` used as a function value"
-- `Some` as a function value keeps its bare name.
#guard tParse (globalNameJ (variantDefIdJ "core" "Option" "Some") u32ArrowJ) ==
  some (.var "Some")

end VariantFnValue

namespace PatternTranslations

/-! ## Guards, `if let`, `let`-`else`, struct patterns, type parameters, keep-going

The typed parse translates these constructs following the hax engine's THIR
import: a guarded arm by nesting the arms after it (`HaxAdapter.tGuardedMatch`),
`if let` and `let`-`else` as two-arm matches, and a struct pattern by a variable
destructured through field projections (`HaxAdapter.lowerStructPats`). Type
parameters used only as trait dictionaries are translated outside the
trait-to-class emission; a `Deps` field reached at two of them, in the body or
through a called function of the export, is refused (`HaxAdapter.dictUses`,
`HaxAdapter.dictConflict?`, `HaxAdapter.buildDictReach`). Under the keep-going mode
a refused function and its callers are omitted and reported
(`HaxAdapter.parseHaxFileWithTExprReport`). -/

open Lean Hax.HaxAdapter QuestionMarkExport FrontAdapterFixes

/-- The wildcard pattern. -/
def wildPatJ : Json := Json.mkObj [("contents", Json.str "Wild")]

/-- The pattern `Some(sub)`. -/
def somePatJ (sub : Json) : Json :=
  Json.mkObj [("contents", Json.mkObj [("Variant", Json.mkObj [
    ("info", Json.mkObj [("variant", defIdJ "core" [("TypeNs", "Option"), ("TypeNs", "Some")])]),
    ("subpatterns", Json.arr #[Json.mkObj [("pattern", sub)]])])])]

/-- The pattern `None`. -/
def nonePatJ : Json :=
  Json.mkObj [("contents", Json.mkObj [("Variant", Json.mkObj [
    ("info", Json.mkObj [("variant", defIdJ "core" [("TypeNs", "Option"), ("TypeNs", "None")])]),
    ("subpatterns", Json.arr #[])])])]

/-- The binding pattern of the variable `n` with the local id `i`. -/
def bindIdJ (n : String) (i : Nat) : Json :=
  Json.mkObj [("contents", Json.mkObj [("Binding", Json.mkObj [
    ("var", Json.mkObj [("name", Json.str n), ("id", Json.num i)])])])]

/-- A read of the `u32` variable `n` with the local id `i`. -/
def varIdJ (n : String) (i : Nat) : Json :=
  nodeJ u32J (Json.mkObj [("VarRef", Json.mkObj [
    ("id", Json.mkObj [("name", Json.str n), ("id", Json.num i)])])])

/-- The struct pattern `s { f: p, … }` of the struct `k::s`. -/
def structPatJ (s : String) (fields : List (String × Json)) : Json :=
  nodeJ (adtJ "k" s []) (Json.mkObj [("Variant", Json.mkObj [
    ("info", Json.mkObj [("variant", defIdJ "k" [("TypeNs", s)]),
      ("kind", Json.mkObj [("Struct", Json.mkObj [("named", Json.bool true)])])]),
    ("subpatterns", Json.arr (fields.map fun (f, p) => Json.mkObj [
      ("field", defIdJ "k" [("TypeNs", s), ("ValueNs", f)]), ("pattern", p)]).toArray)])])

/-- The arm `p if g => b`. -/
def armJ (p : Json) (g : Option Json) (b : Json) : Json :=
  Json.mkObj [("pattern", p), ("guard", g.getD .null), ("body", b)]

/-- `match scrut { arms }`. -/
def matchJ (scrut : Json) (arms : List Json) : Json :=
  nodeJ u32J (Json.mkObj [("Match", Json.mkObj [
    ("scrutinee", scrut), ("arms", Json.arr arms.toArray)])])

/-- The variable `o : Option<u32>`. -/
def oJ : Json := varJ (optJ u32J) "o"

/-- `match o { _ => z }` after the guarded arms, the arm `Some(w) => w` first. -/
def restAfterGuard : ImpExpr :=
  .match_ (.var "o") [(.somePat (.varPat "w"), .var "w"), (.wildcard, .var "z")]

-- `match o { Some(x) if x == z => x, Some(w) => w, _ => z }`: the guarded arm's
-- variable is renamed apart and the remaining arms are its fall-through.
#guard tParse (matchJ oJ [
    armJ (somePatJ (bindIdJ "x" 1)) (some (binaryJ "Eq" (varIdJ "x" 1) (varJ u32J "z")))
      (varIdJ "x" 1),
    armJ (somePatJ (bindPatJ "w")) none (varJ u32J "w"),
    armJ wildPatJ none (varJ u32J "z")]) ==
  some (.match_ (.var "o") [
    (.somePat (.varPat "x_g0_0"),
      .ifThenElse (.app "Eq" [.var "x_g0_0", .var "z"]) (.var "x_g0_0") restAfterGuard),
    (.wildcard, restAfterGuard)])
-- The unguarded arms before a guarded arm stay in front of it.
#guard tParse (matchJ oJ [
    armJ nonePatJ none (varJ u32J "z"),
    armJ (somePatJ (bindIdJ "x" 1)) (some (binaryJ "Eq" (varIdJ "x" 1) (varJ u32J "z")))
      (varIdJ "x" 1),
    armJ (somePatJ (bindPatJ "w")) none (varJ u32J "w")]) ==
  some (.match_ (.var "o") [(.nonePat, .var "z"),
    (.wildcard, .match_ (.var "o") [
      (.somePat (.varPat "x_g0_1"),
        .ifThenElse (.app "Eq" [.var "x_g0_1", .var "z"]) (.var "x_g0_1")
          (.match_ (.var "o") [(.somePat (.varPat "w"), .var "w")])),
      (.wildcard, .match_ (.var "o") [(.somePat (.varPat "w"), .var "w")])])])
-- A guarded last arm is refused.
#guard tRefused (matchJ oJ [
    armJ (somePatJ (bindPatJ "w")) none (varJ u32J "w"),
    armJ wildPatJ (some (binaryJ "Eq" (varJ u32J "y") (varJ u32J "z"))) (varJ u32J "z")])
  "unsupported construct: a `match` whose last arm has a guard"

-- `if let Some(x) = o { x } else { z }` is `match o { Some(x) => x, _ => z }`.
#guard tParse (nodeJ u32J (Json.mkObj [("If", Json.mkObj [
    ("cond", nodeJ (tyJ (Json.str "Bool")) (Json.mkObj [("Let", Json.mkObj [
      ("expr", oJ), ("pat", somePatJ (bindPatJ "x"))])])),
    ("then", varJ u32J "x"), ("else_opt", varJ u32J "z")])])) ==
  some (.match_ (.var "o") [(.somePat (.varPat "x"), .var "x"), (.wildcard, .var "z")])

-- `let Some(x) = o else { z }; x` is `match o { Some(x) => x, _ => z }`.
#guard tParse (nodeJ u32J (Json.mkObj [("Block", Json.mkObj [
    ("stmts", Json.arr #[Json.mkObj [("kind", Json.mkObj [("Let", Json.mkObj [
      ("pattern", somePatJ (bindPatJ "x")), ("initializer", oJ),
      ("else_block", Json.mkObj [("stmts", Json.arr #[]), ("expr", varJ u32J "z")])])])]]),
    ("expr", varJ u32J "x")])])) ==
  some (.match_ (.var "o") [(.somePat (.varPat "x"), .var "x"), (.wildcard, .var "z")])

-- `match s { S { a, b: _ } => a }`: the struct is the variable `_sp0_0`,
-- destructured by its field projection.
#guard tParse (matchJ (varJ (adtJ "k" "S" []) "s") [
    armJ (structPatJ "S" [("a", bindPatJ "a"), ("b", wildPatJ)]) none (varJ u32J "a")]) ==
  some (.match_ (.var "s") [(.varPat "_sp0_0",
    .letBind "a" (.app ".a" [.var "_sp0_0"]) (.var "a"))])
-- `Some(S { a })` in an arm: the struct inside the variant is destructured too.
#guard tParse (matchJ oJ [
    armJ (somePatJ (structPatJ "S" [("a", bindPatJ "a")])) none (varJ u32J "a"),
    armJ wildPatJ none (varJ u32J "z")]) ==
  some (.match_ (.var "o") [(.somePat (.varPat "_sp0_0_0"),
    .letBind "a" (.app ".a" [.var "_sp0_0_0"]) (.var "a")), (.wildcard, .var "z")])
-- `match s { S { a: Some(x), b } => x, _ => z }`: the field `a` is matched against
-- `Some(x)` and falls through to the remaining arms; the pattern's variables are
-- renamed apart and bound back after the steps (`HaxAdapter.lowerArmPat`).
#guard tParse (matchJ (varJ (adtJ "k" "S" []) "s") [
    armJ (structPatJ "S" [("a", somePatJ (bindIdJ "x" 1)), ("b", bindIdJ "b" 2)]) none
      (varIdJ "x" 1),
    armJ wildPatJ none (varJ u32J "z")]) ==
  some (.match_ (.var "s") [(.varPat "_sp0_0",
    .match_ (.app ".a" [.var "_sp0_0"]) [
      (.somePat (.varPat "x_c0_0_0"),
        .letBind "b_c0_0_0" (.app ".b" [.var "_sp0_0"])
          (.letBind "x" (.var "x_c0_0_0") (.letBind "b" (.var "b_c0_0_0") (.var "x")))),
      (.wildcard, .match_ (.var "s") [(.wildcard, .var "z")])])])
-- A last arm with a refutable struct field subpattern has no arm to fall through to
-- and is refused.
#guard tRefused (matchJ (varJ (adtJ "k" "S" []) "s") [
    armJ (structPatJ "S" [("a", somePatJ (bindIdJ "x" 1))]) none (varIdJ "x" 1)])
  "unsupported construct: a `match` whose last arm has a refutable struct field subpattern"
-- `let S { a: Some(x) } = s else { y }; x`: the failing check reaches the else block.
#guard tParse (nodeJ u32J (Json.mkObj [("Block", Json.mkObj [
    ("stmts", Json.arr #[Json.mkObj [("kind", Json.mkObj [("Let", Json.mkObj [
      ("pattern", structPatJ "S" [("a", somePatJ (bindIdJ "x" 1))]),
      ("initializer", varJ (adtJ "k" "S" []) "s"),
      ("else_block", Json.mkObj [("stmts", Json.arr #[]), ("expr", varJ u32J "y")])])])]]),
    ("expr", varIdJ "x" 1)])])) ==
  some (.match_ (.var "s") [(.varPat "_sp_le",
    .match_ (.app ".a" [.var "_sp_le"]) [
      (.somePat (.varPat "x_c_le0"), .letBind "x" (.var "x_c_le0") (.var "x")),
      (.wildcard, .match_ (.var "s") [(.wildcard, .var "y")])])])

/-- The `u32` literal pattern `n`. -/
def litPatJ (n : Nat) : Json :=
  Json.mkObj [("contents", Json.mkObj [("Constant", Json.mkObj [("value", Json.mkObj [
    ("contents", Json.mkObj [("Literal", Json.mkObj [("Int", Json.mkObj [
      ("Uint", Json.arr #[Json.str (toString n), Json.str "U32"])])])])])])])]

/-- The or-pattern `p₁ | … | pₙ`. -/
def orPatJ (ps : List Json) : Json :=
  Json.mkObj [("contents", Json.mkObj [("Or", Json.mkObj [("pats", Json.arr ps.toArray)])])]

-- `match o { Some(1) | None => z, Some(w) => w }`: one arm per alternative.
#guard tParse (matchJ oJ [
    armJ (orPatJ [somePatJ (litPatJ 1), nonePatJ]) none (varJ u32J "z"),
    armJ (somePatJ (bindIdJ "w" 2)) none (varIdJ "w" 2)]) ==
  some (.match_ (.var "o") [(.somePat (.litPat (.int 1)), .var "z"),
    (.nonePat, .var "z"), (.somePat (.varPat "w"), .var "w")])
-- `(x, 1) | (1, x) => x`: alternatives binding the same variables.
#guard tParse (matchJ (varJ u32J "t") [
    armJ (orPatJ [tuplePatJ [bindIdJ "x" 1, litPatJ 1], tuplePatJ [litPatJ 1, bindIdJ "x" 3]])
      none (varIdJ "x" 1),
    armJ wildPatJ none (varJ u32J "z")]) ==
  some (.match_ (.var "t") [
    (.tuplePat [.varPat "x", .litPat (.int 1)], .var "x"),
    (.tuplePat [.litPat (.int 1), .varPat "x"], .var "x"), (.wildcard, .var "z")])
-- Alternatives binding different variables are refused.
#guard tRefused (matchJ (varJ u32J "t") [
    armJ (orPatJ [tuplePatJ [bindIdJ "x" 1, litPatJ 1], tuplePatJ [litPatJ 1, bindIdJ "y" 3]])
      none (varIdJ "x" 1),
    armJ wildPatJ none (varJ u32J "z")])
  "unsupported construct: an or-pattern whose alternatives bind different variables"
-- `if let Some(1) | None = o { z } else { y }`.
#guard tParse (nodeJ u32J (Json.mkObj [("If", Json.mkObj [
    ("cond", nodeJ (tyJ (Json.str "Bool")) (Json.mkObj [("Let", Json.mkObj [
      ("expr", oJ), ("pat", orPatJ [somePatJ (litPatJ 1), nonePatJ])])])),
    ("then", varJ u32J "z"), ("else_opt", varJ u32J "y")])])) ==
  some (.match_ (.var "o") [(.somePat (.litPat (.int 1)), .var "z"),
    (.nonePat, .var "z"), (.wildcard, .var "y")])

-- `let HandshakeData(x) = r; x` with `r : &HandshakeData` (a `Deref` pattern over
-- the tuple-struct pattern, as hax exports it) destructures by the projection `.0`.
#guard tParse (nodeJ u32J (Json.mkObj [("Block", Json.mkObj [
    ("stmts", Json.arr #[Json.mkObj [("kind", Json.mkObj [("Let", Json.mkObj [
      ("pattern", Json.mkObj [("contents", Json.mkObj [("Deref", Json.mkObj [
        ("subpattern", structPatJ "HandshakeData" [("0", bindPatJ "x")])])])]),
      ("initializer", varJ (adtJ "k" "HandshakeData" []) "r")])])]]),
    ("expr", varJ u32J "x")])])) ==
  some (.letBind "_st" (.var "r") (.letBind "x" (.app ".0" [.var "_st"]) (.var "x")))

/-- The type parameter `p`. -/
def paramTyJ (p : String) : Json :=
  tyJ (Json.mkObj [("Param", Json.mkObj [("index", Json.num 0), ("name", Json.str p)])])

/-- `Tr::gen::<ps>()`, a call whose function-item type has the type arguments `ps`. -/
def dictCallJ (ps : List String) : Json :=
  nodeJ u32J (Json.mkObj [("Call", Json.mkObj [
    ("fun", nodeJ (tyJ (Json.mkObj [("FnDef", Json.mkObj [("item", Json.mkObj [
        ("value", Json.mkObj [("generic_args",
          Json.arr (ps.map fun p => Json.mkObj [("Type", paramTyJ p)]).toArray)])])])]))
      (Json.mkObj [("GlobalName", Json.mkObj [("item", Json.mkObj [("value", Json.mkObj [
        ("def_id", defIdJ "k" [("TypeNs", "Tr"), ("ValueNs", "gen")])])])])])),
    ("args", Json.arr #[])])])

-- `C::gen()` with one type parameter `C` used as a trait dictionary is translated.
#guard (itemBody (fnJ [] (dictCallJ ["C"]))).isSome
-- One callee that takes two type parameters is one `Deps` field at one instance.
#guard (itemBody (fnJ [] (dictCallJ ["C", "G"]))).isSome

/-- The item reference of a callee of the crate `k` with the path `segs`, the type
    arguments `tys` and the trait reference `inTrait`. -/
def dictItemJ (segs : List (String × String)) (tys : List String) (inTrait : Json) : Json :=
  Json.mkObj [("value", Json.mkObj [("def_id", defIdJ "k" segs),
    ("generic_args", Json.arr (tys.map fun p => Json.mkObj [("Type", paramTyJ p)]).toArray),
    ("in_trait", inTrait)])]

/-- A call without arguments of the callee `item`; its function-item type holds `item`. -/
def itemCallJ (item : Json) : Json :=
  nodeJ u32J (Json.mkObj [("Call", Json.mkObj [
    ("fun", nodeJ (tyJ (Json.mkObj [("FnDef", Json.mkObj [("item", item)])]))
      (Json.mkObj [("GlobalName", Json.mkObj [("item", item)])])),
    ("args", Json.arr #[])])])

/-- `P::m()`: the method `m` of the trait `k::Tr`, called through the bound of the
    type parameter `p`. -/
def boundCallJ (p m : String) : Json :=
  itemCallJ (dictItemJ [("TypeNs", "Tr"), ("ValueNs", m)] [] (Json.mkObj [
    ("trait", Json.mkObj [("value", Json.mkObj [("value", Json.mkObj [
      ("generic_args", Json.arr #[Json.mkObj [("Type", paramTyJ p)]])])])]),
    ("impl", Json.mkObj [("LocalBound", Json.mkObj [])])]))

/-- `f::<tys>()` for the function `f` of the crate `k`. -/
def genericCallJ (f : String) (tys : List String) : Json :=
  itemCallJ (dictItemJ [("ValueNs", f)] tys .null)

/-- The refusal of the function `f` for the `Deps` field `m` reached at the type
    parameters `p` and `q`. -/
def dictRefusal (f p q m : String) : String :=
  s!"unsupported construct in `{f}`: the type parameters `{p}` and `{q}` are both used as " ++
    s!"trait dictionaries of `{m}` outside the trait-to-class emission (`--emit-classes`); " ++
    "the two would be read as one `Deps` field"

/-- The refusal message of the parse of the function item `j`, `none` when it parses. -/
def itemRefusal (j : Json) : Option String :=
  match parseHaxItemTExpr j with
  | .error e => some e
  | .ok _ => none

-- `A::m(); B::k()`: two dictionaries with distinct method names are translated, and
-- the methods are the `Deps` fields `m` and `k`.
#guard itemBody (fnJ [] (letBlockJ "x" (boundCallJ "A" "m") (boundCallJ "B" "k"))) ==
  some (.letBind "x" (.app "m" []) (.app "k" []))
#guard match parseHaxItemTExpr
    (fnJ [] (letBlockJ "x" (boundCallJ "A" "m") (boundCallJ "B" "k"))) with
  | .ok (some (_, raw, _, _)) =>
    let pre := (generatePreambleTyped [("f", raw)] "Test" [] [] [] []).1
    (pre.splitOn "class TestDeps where\n").length == 2 &&
      (pre.splitOn "\n  m ").length == 2 && (pre.splitOn "\n  k ").length == 2
  | _ => false
-- `A::m(); B::m()`: one leaf name through two dictionaries is refused, naming both
-- parameters and the method.
#guard itemRefusal (fnJ [] (letBlockJ "x" (boundCallJ "A" "m") (boundCallJ "B" "m"))) ==
  some (dictRefusal "unknown_fn" "A" "B" "m")
-- `A::m(); A::m()`: one dictionary, as before.
#guard itemBody (fnJ [] (letBlockJ "x" (boundCallJ "A" "m") (boundCallJ "A" "m"))) ==
  some (.letBind "x" (.app "m" []) (.app "m" []))
-- `enc::<A, B>(); B::m()`: a function that takes both dictionaries, with a method of one.
#guard itemBody (fnJ [] (letBlockJ "x" (genericCallJ "enc" ["A", "B"]) (boundCallJ "B" "m"))) ==
  some (.letBind "x" (.app "enc" []) (.app "m" []))
-- `enc::<A, B>(); enc::<B, A>()`: one `Deps` field at two instances is refused.
#guard itemRefusal (fnJ [] (letBlockJ "x" (genericCallJ "enc" ["A", "B"])
    (genericCallJ "enc" ["B", "A"]))) ==
  some ("unsupported construct in `unknown_fn`: `enc` is reached at two instances of the " ++
    "type parameters used as trait dictionaries outside the trait-to-class emission " ++
    "(`--emit-classes`); the two would be read as one `Deps` field")

/-- The function item `nm` of the crate `k` with the type parameters `tps` and the
    body `body`. -/
def genericFnItem (nm : String) (tps : List String) (body : Json) : Json :=
  (fnItemWithParams nm #[] body).setObjVal! "generics" (Json.mkObj [("params",
    Json.arr (tps.map fun p => Json.mkObj [
      ("name", Json.mkObj [("Plain", Json.mkObj [("name", Json.str p)])]),
      ("kind", Json.mkObj [("Type", Json.mkObj [])])]).toArray)])

/-- An export of `f1<X>() { X::m() }`, `f2<Y>() { Y::m() }`, `f<X, Y>() { Y::m() }`
    and `h<A, B>() { let x = a; b }`. -/
def dictReachExport (a b : Json) : Json := Json.arr #[
  genericFnItem "f1" ["X"] (boundCallJ "X" "m"),
  genericFnItem "f2" ["Y"] (boundCallJ "Y" "m"),
  genericFnItem "f" ["X", "Y"] (boundCallJ "Y" "m"),
  genericFnItem "h" ["A", "B"] (letBlockJ "x" a b)]

/-- The names of the definitions of the parse of `j`, or its refusal. -/
def dictReachParse (j : Json) (opaqueFns : List String := []) : Except String (List String) :=
  (parseHaxFileWithTExprReport j (opaqueFns := opaqueFns)).map fun r => r.1.2.2.1.map (·.1)

/-- Equality of parse results, for the guards below. -/
local instance : BEq (Except String (List String)) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

-- `f1::<A>(); f2::<B>()`: the field `m` is reached at `A` through `f1` and at `B`
-- through `f2`, and `h` is refused.
#guard dictReachParse (dictReachExport (genericCallJ "f1" ["A"]) (genericCallJ "f2" ["B"])) ==
  .error (dictRefusal "h" "A" "B" "m")
-- With `f1` and `f2` opaque, each is a `Deps` field of its own and `h` is translated.
#guard dictReachParse (dictReachExport (genericCallJ "f1" ["A"]) (genericCallJ "f2" ["B"]))
    ["f1", "f2"] == .ok ["f", "h"]
-- `f1::<A>(); B::k()`: distinct fields.
#guard dictReachParse (dictReachExport (genericCallJ "f1" ["A"]) (boundCallJ "B" "k")) ==
  .ok ["f1", "f2", "f", "h"]
-- `f::<A, B>(); B::m()`: `f` reaches `m` at its second type parameter, here `B`.
#guard dictReachParse (dictReachExport (genericCallJ "f" ["A", "B"]) (boundCallJ "B" "m")) ==
  .ok ["f1", "f2", "f", "h"]
-- `f::<A, B>(); A::m()` and `f::<A, B>(); f::<B, A>()` reach `m` at `B` and at `A`.
#guard dictReachParse (dictReachExport (genericCallJ "f" ["A", "B"]) (boundCallJ "A" "m")) ==
  .error (dictRefusal "h" "A" "B" "m")
#guard dictReachParse (dictReachExport (genericCallJ "f" ["A", "B"])
    (genericCallJ "f" ["B", "A"])) == .error (dictRefusal "h" "A" "B" "m")
-- A value of a type parameter is refused outside the trait-to-class emission.
#guard match parseHaxItemTExpr (fnJ ["c"] (varJ (paramTyJ "C") "c")) with
  | .error e => e.startsWith "unsupported construct: a value of a generic type parameter"
  | .ok _ => false

/-! ### A type parameter used only as a trait dictionary

`fn f<G: Ghost>(ghost: &mut G)` whose ghost value is only the receiver of calls
through the bound of `G` (`ghost.event()`, the argument `&mut *ghost`): the
parameter `G` is admitted (`dictOnlyParams`), `ghost` is read as `Array Int`, and
`event` is a single-form write-back callee (`externalWriteTable`), so its call
rebinds `ghost`. -/

open Hax.EmitterRegressions.QuestionMarkStmt (unitJ)

/-- The type `&P` (`m = false`) or `&mut P` (`m = true`) of the type parameter `p`. -/
def refParamTyJ (p : String) (m : Bool) : Json :=
  tyJ (Json.mkObj [("Ref", Json.arr #[Json.mkObj [], paramTyJ p, Json.bool m])])

/-- The reborrow `&*v` or `&mut *v` of the variable `v : &P` or `v : &mut P`. -/
def paramReborrowJ (p v : String) (m : Bool) : Json :=
  nodeJ (refParamTyJ p m) (Json.mkObj [("Borrow", Json.mkObj [
    ("arg", nodeJ (paramTyJ p) (Json.mkObj [("Deref", Json.mkObj [
      ("arg", varJ (refParamTyJ p m) v)])])),
    ("borrow_kind", if m then Json.mkObj [("Mut", Json.mkObj [])] else Json.str "Shared")])])

/-- A call of type `()` of the callee `item` on `args`; its function-item type
    holds `item`. -/
def unitItemCallJ (item : Json) (args : List Json) : Json :=
  nodeJ unitJ (Json.mkObj [("Call", Json.mkObj [
    ("fun", nodeJ (tyJ (Json.mkObj [("FnDef", Json.mkObj [("item", item)])]))
      (Json.mkObj [("GlobalName", Json.mkObj [("item", item)])])),
    ("args", Json.arr args.toArray)])])

/-- `P::m(args)`: the method `m` of the trait `k::Tr`, called through the bound of
    the type parameter `p`, of type `()`. -/
def boundArgCallJ (p m : String) (args : List Json) : Json :=
  unitItemCallJ (dictItemJ [("TypeNs", "Tr"), ("ValueNs", m)] [] (Json.mkObj [
    ("trait", Json.mkObj [("value", Json.mkObj [("value", Json.mkObj [
      ("generic_args", Json.arr #[Json.mkObj [("Type", paramTyJ p)]])])])]),
    ("impl", Json.mkObj [("LocalBound", Json.mkObj [])])])) args

/-- `fn f(p₁: t₁, …) -> ret { body }`. -/
def typedFnJ (params : List (String × Json)) (ret body : Json) : Json :=
  Json.mkObj [("kind", Json.mkObj [("Fn", Json.mkObj [("def", Json.mkObj [
    ("params", Json.arr (params.map fun (p, t) =>
      Json.mkObj [("pat", bindPatJ p), ("ty", t)]).toArray),
    ("ret", ret), ("body", body)])])])]

/-- `fn f<G: Tr>(ghost: &mut G) { let u = ghost.event(); ghost.event() }`. -/
def ghostFnJ : Json :=
  typedFnJ [("ghost", refParamTyJ "G" true)] unitJ
    (letBlockJ "u" (boundArgCallJ "G" "event" [paramReborrowJ "G" "ghost" true])
      (boundArgCallJ "G" "event" [paramReborrowJ "G" "ghost" true]))

/-- The call `event(&mut *ghost)` as the parse gives it. -/
def ghostEventE : ImpExpr := .app "event" [.borrow (.deref (.var "ghost"))]

-- The ghost function is translated; `ghost` is a parameter like any other.
#guard itemBody ghostFnJ ==
  some (.letBind "ghost" (.var "ghost") (.letBind "u" ghostEventE ghostEventE))
-- Each call passes `&mut *ghost : &mut (Array Int)` and has type `()`.
#guard match parseHaxItemTExpr ghostFnJ with
  | .ok (some (_, raw, _, _)) => externalWriteTable [("f", raw)] == [("event", 0)]
  | _ => false
-- The same table for the typed call written out: `event` writes back its argument 0.
#guard externalWriteTable [("f",
  .mk (.app "event" [.mk (.borrow (.mk (.deref (.mk (.var "ghost")
    (.ref (.slice .int) true))) (.slice .int))) (.ref (.slice .int) true)]) .unit)] ==
  [("event", 0)]

/-- The refusal of a type parameter in a signature outside the trait-to-class emission. -/
def sigParamRefusal : String :=
  "unsupported construct in `unknown_fn`: a generic type parameter in the signature " ++
    "outside the trait-to-class emission (`--emit-classes`)"

-- `ghost` returned as the tail value is a value of `&mut G` outside a dictionary
-- position: refused.
#guard itemRefusal (typedFnJ [("ghost", refParamTyJ "G" true)] (refParamTyJ "G" true)
    (letBlockJ "u" (boundArgCallJ "G" "event" [paramReborrowJ "G" "ghost" true])
      (varJ (refParamTyJ "G" true) "ghost"))) == some sigParamRefusal
-- `ghost` passed to the generic function `helper::<G>`, not a call through the bound:
-- refused.
#guard itemRefusal (typedFnJ [("ghost", refParamTyJ "G" true)] unitJ
    (letBlockJ "u" (boundArgCallJ "G" "event" [paramReborrowJ "G" "ghost" true])
      (unitItemCallJ (dictItemJ [("ValueNs", "helper")] ["G"] .null)
        [paramReborrowJ "G" "ghost" true]))) == some sigParamRefusal

-- `fn f<O: Ops, G: Ghost>(ops: &O, ghost: &mut G) { let u = ops.finish(); ghost.event() }`:
-- two dictionary parameters with distinct methods are both admitted.
#guard itemBody (typedFnJ [("ops", refParamTyJ "O" false), ("ghost", refParamTyJ "G" true)] unitJ
    (letBlockJ "u" (boundArgCallJ "O" "finish" [paramReborrowJ "O" "ops" false])
      (boundArgCallJ "G" "event" [paramReborrowJ "G" "ghost" true]))) ==
  some (.letBind "ops" (.var "ops") (.letBind "ghost" (.var "ghost")
    (.letBind "u" (.app "finish" [.borrow (.deref (.var "ops"))]) ghostEventE)))
-- With the one method `event` through both, the field is reached at `O` and at `G`:
-- refused.
#guard itemRefusal (typedFnJ [("ops", refParamTyJ "O" false), ("ghost", refParamTyJ "G" true)]
    unitJ (letBlockJ "u" (boundArgCallJ "O" "event" [paramReborrowJ "O" "ops" false])
      (boundArgCallJ "G" "event" [paramReborrowJ "G" "ghost" true]))) ==
  some (dictRefusal "unknown_fn" "G" "O" "event")

/-- An export of `f a = a`, of `bad a` reading a value of a type parameter, and of
    `g x y = bad x y`. -/
def keepGoingExport : Json :=
  Json.arr #[fnItemWithParams "f" #[boolParamJson "a"] (haxVarRef "a"),
    fnItemWithParams "bad" #[boolParamJson "a"] (haxVarRefT (paramTyJ "C") "a"),
    fnItemWithParams "g" #[boolParamJson "x", boolParamJson "y"] (callTwoJson "bad")]

-- Under the keep-going mode `bad` is refused, its caller `g` omitted, and `f`
-- translated; without it the parse fails.
#guard match parseHaxFileWithTExprReport keepGoingExport (keepGoing := true) with
  | .ok ((_, _, raw, _), refused) =>
    raw.map (·.1) == ["f"] && refused.map (·.1) == ["bad", "g"]
  | .error _ => false
#guard (parseHaxFileWithTExpr keepGoingExport).toOption.isNone

/-- An export of `bad` reading a value of a type parameter, and of `g bad = bad`, whose
    parameter has the name of `bad`. -/
def paramShadowExport : Json :=
  Json.arr #[fnItemWithParams "bad" #[boolParamJson "a"] (haxVarRefT (paramTyJ "C") "a"),
    fnItemWithParams "g" #[boolParamJson "bad"] (haxVarRef "bad")]

-- `bad` is refused; `g` reads its parameter `bad`, calls nothing omitted, and is kept.
#guard match parseHaxFileWithTExprReport paramShadowExport (keepGoing := true) with
  | .ok ((_, _, raw, _), refused) => raw.map (·.1) == ["g"] && refused.map (·.1) == ["bad"]
  | .error _ => false
-- The global names of a definition: its parameter `x` and its `let`-bound `z` are not.
#guard impDefRefs [] (.letBind "x" (.var "x")
    (.letBind "z" (.var "c") (.app "f" [.var "x", .var "y", .var "z"]))) == ["c", "f", "y"]

/-- `#[hax_lib::opaque]`, the attribute hax exports as `_hax::json("\"Erased\"")`. -/
def erasedAttrJ : Json :=
  Json.mkObj [("Unparsed", Json.mkObj [("path", Json.str "_hax::json"),
    ("args", Json.mkObj [("Delimited", Json.mkObj [
      ("tokens", Json.str "\"\\\"Erased\\\"\"")])])])]

/-- An export of `enc a` under `#[hax_lib::opaque]`, whose body reads a value of a type
    parameter, and of `g x y = enc x y`. -/
def opaqueExport : Json :=
  Json.arr #[Json.mkObj [
      ("attributes", Json.mkObj [("attributes", Json.arr #[erasedAttrJ])]),
      ("def_id", resolvedDefId [defIdSeg "ValueNs" "enc"]),
      ("kind", Json.mkObj [("Fn", Json.mkObj [
        ("ident", Json.arr #[Json.str "enc"]),
        ("def", Json.mkObj [("params", Json.arr #[boolParamJson "a"]),
          ("body", Json.mkObj [("expr", haxVarRefT (paramTyJ "C") "a"),
            ("params", Json.arr #[boolParamJson "a"])])])])])],
    fnItemWithParams "g" #[boolParamJson "x", boolParamJson "y"] (callTwoJson "enc")]

#guard itemIsHaxOpaque (Json.mkObj [("attributes", Json.arr #[erasedAttrJ])])
#guard !itemIsHaxOpaque (fnItemWithParams "g" #[] (haxVarRef "x"))
-- `enc` has no definition and its body is not parsed; `g` calls the `Deps` field `enc`.
#guard match parseHaxFileWithTExpr opaqueExport with
  | .ok (_, fnTypes, raw, proc) =>
    raw.map (·.1) == ["g"] &&
      ((toLeanCertifiedFileTyped raw "Test" [] fnTypes proc).splitOn
        "class TestDeps where\n  enc ").length == 2
  | .error _ => false

/-- A `&mut` reference to a `u32` variable `n`. -/
def mutRefT (n : String) : TExpr := .mk (.var n) (.ref (.uint .w32) true)

/-- `bad` calls the external `ext` with two `&mut` arguments, outside the write-back
    rewrite; `g` calls `bad`; `f` returns its variable. -/
def droppedDefs : List (String × TExpr) :=
  [("f", .mk (.var "x") (.uint .w32)),
   ("bad", .mk (.app "ext" [mutRefT "a", mutRefT "b"]) .unit),
   ("g", .mk (.app "bad" []) .unit)]

-- Under the keep-going mode `bad` and its caller `g` are omitted and `f` is kept, with
-- no call left outside the write-back rewrite.
#guard
  let ((_, raw, proc), w, omitted) := omitDroppedWritebacks [] [] [] droppedDefs droppedDefs
  raw.map (·.1) == ["f"] && proc.map (·.1) == ["f"] && w.dropped.isEmpty &&
    omitted.map (·.1) == ["bad", "g"]

end PatternTranslations

namespace SilentDropRefusals

/-! ## Refusals of constructs the typed path would drop

Two definitions with one emitted name are refused (`HaxAdapter.distinctDefNames`); a trait
`impl` on a scalar self type is named by that type (`HaxAdapter.selfTyShortName?`); two
constants of one short name are qualified by their parents (`HaxAdapter.fnNameCollisions`).
A const generic parameter of a function is its first explicit parameter, and a call of a
free function or of a trait method passes its const generic arguments there; a trait method
that stays a `Deps` field takes them as its first arguments. A method of an
`impl<const N: usize>` block takes the const generic parameters of the `impl` before its
own, and a call of it passes the const generic arguments of the `impl` there. An indirect
call, a call of another callee with a const generic argument, a const generic parameter
that neither the function nor its `impl` declares, a const generic argument that is neither
a literal nor a parameter of the caller, a struct expression with default field values, a
reference type of an unread
shape and an `unsafe` block are refused. After the pipeline, a fold accumulator bound
nowhere that the first iteration may read (`freeFoldAccums`), a binding the canonicalization keeps because it is read
(`Canonicalize.canonicalizeRefusals`) and a `validateExtraction` warning refuse their
definition (`postPipelineRefusals`). An unknown option is recorded (`Options.unknownArgs`). -/

open Lean Hax.HaxAdapter QuestionMarkExport FrontAdapterFixes

/-- The trait `impl` of `k::Tr` with interning id `iid` on the self type `selfTy` (a
    `TyKind`), with the method `m(self)`. -/
def scalarTraitImpl (iid : Nat) (selfTy : Json) : Json :=
  Json.mkObj [
    ("owner_id", Json.mkObj [("contents", Json.mkObj [
      ("id", Json.num iid), ("value", Json.mkObj [("is_local", Json.bool true)])])]),
    ("kind", Json.mkObj [("Impl", Json.mkObj [
      ("of_trait", Json.mkObj [("value", Json.mkObj [("def_id",
        resolvedDefId [defIdSeg "TypeNs" "Tr"])])]),
      ("self_ty", Json.mkObj [("value", selfTy)]),
      ("items", Json.arr #[Json.mkObj [
        ("ident", Json.arr #[Json.str "m"]),
        ("kind", Json.mkObj [("Fn", Json.mkObj [("params", Json.arr #[])])])]])])])]

-- `impl Tr for u32` and `impl Tr for u64` are `Tr_u32_m` and `Tr_u64_m`.
#guard buildTraitImplMethodMap (Json.arr #[
    scalarTraitImpl 1 (Json.mkObj [("Uint", Json.str "U32")]),
    scalarTraitImpl 2 (Json.mkObj [("Uint", Json.str "U64")])]) ==
  [(1, "m", "Tr_u32_m"), (2, "m", "Tr_u64_m")]

/-- The inherent `impl S<arg>` with the method `m(p: u32) -> u32 { p }`. -/
def inherentImpl (arg : Json) (p : String) : Json :=
  Json.mkObj [("kind", Json.mkObj [("Impl", Json.mkObj [
    ("of_trait", Json.null), ("self_ty", adtJ "k" "S" [arg]),
    ("items", Json.arr #[Json.mkObj [
      ("ident", Json.arr #[Json.str "m"]),
      ("kind", Json.mkObj [("Fn", Json.mkObj [("def", Json.mkObj [
        ("params", Json.arr #[Json.mkObj [("pat", bindPatJ p), ("ty", u32J)]]),
        ("ret", u32J), ("body", varJ u32J p)])])])]])])])]

/-- `impl S<u32> { fn m(x) }` and `impl S<bool> { fn m(y) }`, emitted as `S_u32_m` and
    `S_bool_m`. -/
def twoImplsExport : Json :=
  Json.arr #[inherentImpl u32J "x", inherentImpl (tyJ (Json.str "Bool")) "y"]

#guard inherentMethodCollisions twoImplsExport == [("S", "m")]
#guard match parseHaxFileWithTExpr twoImplsExport with
  | .ok (_, _, raw, _) => raw.map (·.1) == ["S_u32_m", "S_bool_m"]
  | .error _ => false

/-- `impl S<u32> { fn m(x) }` twice, both emitted as `S_m`. -/
def sameArgImplsExport : Json :=
  Json.arr #[inherentImpl u32J "x", inherentImpl u32J "y"]

-- The two definitions of `S_m` are refused; under the keep-going mode the name is omitted.
#guard match parseHaxFileWithTExpr sameArgImplsExport with
  | .error e => e.startsWith "unsupported construct: two definitions have the emitted name `S_m`"
  | .ok _ => false
#guard match parseHaxFileWithTExprReport sameArgImplsExport (keepGoing := true) with
  | .ok _ => false
  | .error e => e == "no functions or constants found in hax export"

/-- The callee `read` of a method call, a method of the `impl` with interning id `iid`. -/
def implMethodFunJ (iid : Nat) : Json :=
  Json.mkObj [("contents", Json.mkObj [("GlobalName", Json.mkObj [("item", Json.mkObj [
    ("value", Json.mkObj [("def_id", Json.mkObj [("contents", Json.mkObj [
      ("value", Json.mkObj [("parent", Json.mkObj [("contents", Json.mkObj [
        ("id", Json.num iid),
        ("value", Json.mkObj [("kind", Json.mkObj [("Impl", Json.mkObj [])])])])])])])])])])
    ])])]

-- A call of `read` of `impl S<ClientState<_>>` takes the name of its definition.
#guard disambiguateMethodCallWithImplMap (implMethodFunJ 1) "read"
  { impls := [(1, "S"), (2, "S")], implArgHeads := [(1, "ClientState"), (2, "ServerState")],
    inherentCollisions := [("S", "read")] } == "S_ClientState_read"
-- One item listed twice (one source, one body) is one definition.
#guard
  let d : String × Unit × TExpr × Unit := ("f", (), .mk (.var "x") .int, ())
  let (kept, refused) := distinctDefNames [d, d] ["k::f", "k::f"]
  kept.length == 1 && refused.isEmpty
#guard (Hax.distinctByName [("a", 1), ("a", 2)]).toOption.isNone

-- A call through a function pointer held in a variable.
#guard tRefused (nodeJ u32J (Json.mkObj [("Call", Json.mkObj [
    ("fun", varJ (tyJ (Json.str "Never")) "h"), ("args", Json.arr #[])])]))
  "unsupported construct: a call whose callee is not a named function"
-- `k::f::<4>()`.
#guard tRefused (nodeJ u32J (Json.mkObj [("Call", Json.mkObj [
    ("fun", nodeJ (tyJ (Json.str "Never")) (Json.mkObj [("GlobalName", Json.mkObj [
      ("item", Json.mkObj [("value", Json.mkObj [
        ("def_id", defIdJ "k" [("ValueNs", "f")]),
        ("generic_args", Json.arr #[Json.mkObj [("Const", Json.num 4)]])])])])])),
    ("args", Json.arr #[])])]))
  "unsupported construct: a call of `f` with a const generic argument"
-- `S { a: x, .. }` with the default value of the other fields.
#guard tRefused (nodeJ (adtJ "k" "S" []) (Json.mkObj [("Adt", Json.mkObj [
    ("info", Json.mkObj [("variant", defIdJ "k" [("TypeNs", "S")])]),
    ("fields", Json.arr #[]), ("base", Json.mkObj [("DefaultFields", Json.arr #[])])])]))
  "unsupported construct: a struct expression of `S` with default field values"
-- A function reading a const generic parameter `N` that it does not declare.
#guard match parseHaxItemTExpr (fnJ [] (nodeJ u32J (Json.mkObj [("ConstParam", Json.mkObj [
    ("param", Json.mkObj [("index", Json.num 0), ("name", Json.str "N")])])]))) with
  | .error e => e == "unsupported construct in `unknown_fn`: the const generic parameters " ++
      "[N] are declared neither by the function nor by its `impl` (parameters of a trait " ++
      "or of another enclosing item)"
  | .ok _ => false

/-- The node of a read of the const generic parameter `n`. -/
def constParamJ (n : String) : Json :=
  nodeJ u32J (Json.mkObj [("ConstParam", Json.mkObj [
    ("param", Json.mkObj [("index", Json.num 0), ("name", Json.str n)])])])

/-- The const generic argument `n`, a `ConstRef`. -/
def constRefArgJ (n : String) : Json :=
  Json.mkObj [("Const", Json.mkObj [("contents", Json.mkObj [
    ("ConstRef", Json.mkObj [("id", Json.mkObj [("index", Json.num 0), ("name", Json.str n)])])])])]

/-- The literal `usize` const generic argument `k`. -/
def constLitArgJ (k : Nat) : Json :=
  Json.mkObj [("Const", Json.mkObj [("contents", Json.mkObj [("Literal", Json.mkObj [
    ("Int", Json.mkObj [("Uint", Json.arr #[Json.str (toString k), Json.str "Usize"])])])])])]

/-- A call of the free function `k::f` with the generic arguments `gas` on `x`. -/
def constGenCallJ (gas : List Json) : Json :=
  nodeJ u32J (Json.mkObj [("Call", Json.mkObj [
    ("fun", nodeJ (tyJ (Json.str "Never")) (Json.mkObj [("GlobalName", Json.mkObj [
      ("item", Json.mkObj [("value", Json.mkObj [
        ("def_id", Json.mkObj [("contents", Json.mkObj [("value", Json.mkObj [
          ("krate", Json.str "k"), ("kind", Json.str "Fn"),
          ("path", Json.arr #[defIdSeg "ValueNs" "f"])])])]),
        ("generic_args", Json.arr gas.toArray)])])])])),
    ("args", Json.arr #[varJ u32J "x"])])])

-- `f::<4>(x)` is `f 4 x`, and `f::<N>(x)` in a function generic over `N` is `f N x`.
#guard tParse (constGenCallJ [constLitArgJ 4]) == some (.app "f" [.lit (.int 4), .var "x"])
#guard tParse (constGenCallJ [constRefArgJ "N"]) == some (.app "f" [.var "N", .var "x"])

/-- A call of the method `secret_index` of the trait `k::D`, called through a trait bound,
    with the generic arguments `gas` on `x`. -/
def constGenTraitCallJ (gas : List Json) : Json :=
  nodeJ u32J (Json.mkObj [("Call", Json.mkObj [
    ("fun", nodeJ (tyJ (Json.str "Never")) (Json.mkObj [("GlobalName", Json.mkObj [
      ("item", Json.mkObj [("value", Json.mkObj [
        ("def_id", Json.mkObj [("contents", Json.mkObj [("value", Json.mkObj [
          ("krate", Json.str "k"), ("kind", Json.str "AssocFn"),
          ("path", Json.arr #[defIdSeg "TypeNs" "D", defIdSeg "ValueNs" "secret_index"]),
          ("parent", Json.mkObj [("contents", Json.mkObj [("value", Json.mkObj [
            ("kind", Json.str "Trait")])])])])])]),
        ("generic_args", Json.arr gas.toArray),
        ("in_trait", Json.mkObj [("impl", Json.mkObj [("LocalBound", Json.mkObj [])])])])])])])),
    ("args", Json.arr #[varJ u32J "x"])])])

-- `D::secret_index::<4>(x)` is the `Deps` field call `secret_index 4 x`, and
-- `D::secret_index::<N>(x)` in a function generic over `N` is `secret_index N x`.
#guard tParse (constGenTraitCallJ [constLitArgJ 4]) ==
  some (.app "secret_index" [.lit (.int 4), .var "x"])
#guard tParse (constGenTraitCallJ [constRefArgJ "N"]) ==
  some (.app "secret_index" [.var "N", .var "x"])

/-- `fn f<const N: usize>(x: u32) -> u32 { N }`. -/
def constGenFnJ : Json :=
  Json.mkObj [("kind", Json.mkObj [("Fn", Json.mkObj [
    ("generics", Json.mkObj [("params", Json.arr #[Json.mkObj [
      ("name", Json.mkObj [("Plain", Json.mkObj [("name", Json.str "N")])]),
      ("kind", Json.mkObj [("Const", Json.mkObj [])])]])]),
    ("def", Json.mkObj [
      ("params", Json.arr #[Json.mkObj [("pat", bindPatJ "x"), ("ty", u32J)]]),
      ("ret", u32J), ("body", constParamJ "N")])])])]

-- The const generic parameter `N` is the first parameter, of type `usize`.
#guard match parseHaxItemTExpr constGenFnJ with
  | .ok (some (_, _, _, ti)) => ti.paramTypes.map (·.1) == ["N", "x"] &&
      ti.paramTypes.head?.map (·.2) == some (.uint .wsize)
  | _ => false
-- `[u8; N]` is a slice of `u8`; `[u8; 4]` is an array of length 4.
#guard parseHaxType (tyJ (Json.mkObj [("Array", Json.mkObj [("value", Json.mkObj [
    ("generic_args", Json.arr #[Json.mkObj [("Type", tyJ (Json.mkObj [("Uint", Json.str "U8")]))],
      constRefArgJ "N"])])])])) == .slice (.uint .w8)
#guard parseHaxType (tyJ (Json.mkObj [("Array", Json.mkObj [("value", Json.mkObj [
    ("generic_args", Json.arr #[Json.mkObj [("Type", tyJ (Json.mkObj [("Uint", Json.str "U8")]))],
      constLitArgJ 4])])])])) == .array (.uint .w8) 4

/-- `fn f<const N: usize>(x: u32) -> u32 { body }`. -/
def constGenCallerJ (body : Json) : Json :=
  Json.mkObj [("kind", Json.mkObj [("Fn", Json.mkObj [
    ("generics", Json.mkObj [("params", Json.arr #[Json.mkObj [
      ("name", Json.mkObj [("Plain", Json.mkObj [("name", Json.str "N")])]),
      ("kind", Json.mkObj [("Const", Json.mkObj [])])]])]),
    ("def", Json.mkObj [
      ("params", Json.arr #[Json.mkObj [("pat", bindPatJ "x"), ("ty", u32J)]]),
      ("ret", u32J), ("body", body)])])])]

/-- The `generics` of an item with the const generic parameters `consts`. -/
def constGenericsJ (consts : List String) : Json :=
  Json.mkObj [("params", Json.arr (consts.map fun n => Json.mkObj [
    ("name", Json.mkObj [("Plain", Json.mkObj [("name", Json.str n)])]),
    ("kind", Json.mkObj [("Const", Json.mkObj [])])]).toArray)]

/-- The method item `fn m(x: u32) -> u32 { body }` of an `impl`. -/
def implMethodItemJ (body : Json) : Json :=
  Json.mkObj [("ident", Json.arr #[Json.str "m"]),
    ("kind", Json.mkObj [("Fn", Json.mkObj [("def", Json.mkObj [
      ("params", Json.arr #[Json.mkObj [("pat", bindPatJ "x"), ("ty", u32J)]]),
      ("ret", u32J), ("body", body)])])])]

/-- The inherent `impl<const c₁: usize, …> S { fn m(x: u32) -> u32 { body } }` with
    interning id 3. -/
def constInherentImplJ (consts : List String) (body : Json) : Json :=
  Json.mkObj [
    ("owner_id", Json.mkObj [("contents", Json.mkObj [
      ("id", Json.num 3), ("value", Json.mkObj [("is_local", Json.bool true)])])]),
    ("kind", Json.mkObj [("Impl", Json.mkObj [
      ("generics", constGenericsJ consts), ("of_trait", Json.null),
      ("self_ty", adtJ "k" "S" []), ("items", Json.arr #[implMethodItemJ body])])])]

/-- The call `S::<gas>::m(x)` of the method `m` of the inherent `impl` with interning
    id 3. The generic arguments of the callee are those of the `impl`. -/
def inherentConstCallJ (gas : List Json) : Json :=
  nodeJ u32J (Json.mkObj [("Call", Json.mkObj [
    ("fun", nodeJ (tyJ (Json.str "Never")) (Json.mkObj [("GlobalName", Json.mkObj [
      ("item", Json.mkObj [("value", Json.mkObj [
        ("def_id", Json.mkObj [("contents", Json.mkObj [("value", Json.mkObj [
          ("krate", Json.str "k"), ("kind", Json.str "AssocFn"),
          ("path", Json.arr #[Json.mkObj [("data", Json.str "Impl")], defIdSeg "ValueNs" "m"]),
          ("parent", Json.mkObj [("contents", Json.mkObj [("id", Json.num 3),
            ("value", Json.mkObj [("kind", Json.mkObj [("Impl", Json.mkObj [
              ("of_trait", Json.bool false)])])])])])])])]),
        ("generic_args", Json.arr gas.toArray)])])])])),
    ("args", Json.arr #[varJ u32J "x"])])])

/-- The trait `impl<const c₁: usize, …> Tr for S { fn m(x: u32) -> u32 { body } }` with
    interning id 5. -/
def constTraitImplJ (consts : List String) (body : Json) : Json :=
  Json.mkObj [
    ("owner_id", Json.mkObj [("contents", Json.mkObj [
      ("id", Json.num 5), ("value", Json.mkObj [("is_local", Json.bool true)])])]),
    ("kind", Json.mkObj [("Impl", Json.mkObj [
      ("generics", constGenericsJ consts),
      ("of_trait", Json.mkObj [("value", Json.mkObj [("def_id",
        resolvedDefId [defIdSeg "TypeNs" "Tr"])])]),
      ("self_ty", adtJ "k" "S" []), ("items", Json.arr #[implMethodItemJ body])])])]

/-- The call `<S as Tr>::m(x)` resolved to the `impl` with interning id 5 at the generic
    arguments `implGas`, which are under the `Concrete` atom of `in_trait.impl`. -/
def traitImplConstCallJ (implGas : List Json) : Json :=
  nodeJ u32J (Json.mkObj [("Call", Json.mkObj [
    ("fun", nodeJ (tyJ (Json.str "Never")) (Json.mkObj [("GlobalName", Json.mkObj [
      ("item", Json.mkObj [("value", Json.mkObj [
        ("def_id", Json.mkObj [("contents", Json.mkObj [("value", Json.mkObj [
          ("krate", Json.str "k"), ("kind", Json.str "AssocFn"),
          ("path", Json.arr #[defIdSeg "TypeNs" "Tr", defIdSeg "ValueNs" "m"]),
          ("parent", Json.mkObj [("contents", Json.mkObj [("value", Json.mkObj [
            ("kind", Json.str "Trait")])])])])])]),
        ("generic_args", Json.arr #[]),
        ("in_trait", Json.mkObj [("impl", Json.mkObj [("Concrete", Json.mkObj [
          ("value", Json.mkObj [
            ("def_id", Json.mkObj [("contents", Json.mkObj [("id", Json.num 5)])]),
            ("generic_args", Json.arr implGas.toArray)])])])])])])])])),
    ("args", Json.arr #[varJ u32J "x"])])])

/-- The names, parameter names and erased bodies of the definitions of the export `j`;
    `none` when the export is refused. -/
def implDefs (j : Json) : Option (List (String × List String × ImpExpr)) :=
  match parseHaxFileWithTExpr j with
  | .ok (_, tis, _, proc) =>
    let ps (n : String) : List String := match tis.lookup n with
      | some ti => ti.paramTypes.map Prod.fst
      | none => []
    some (proc.map fun (p : String × TExpr) => (p.1, ps p.1, p.2.erase))
  | .error _ => none

/-- The parameter names `ps` with the erased body of a definition: `body` under the
    rebinding of each parameter. -/
def defOf (ps : List String) (body : ImpExpr) : List String × ImpExpr :=
  (ps, ps.foldr (fun p acc => .letBind p (.var p) acc) body)

/-- The refusal of the export `j`; `none` when it is translated. -/
def implRefusal (j : Json) : Option String :=
  match parseHaxFileWithTExpr j with
  | .ok _ => none
  | .error e => some e

-- The method `m` of `impl<const N: usize> S` is `S_m N x`, and the call `S::<4>::m(x)` is
-- `S_m 4 x`; in a function generic over `N`, `S::<N>::m(x)` is `S_m N x`.
#guard implDefs (Json.arr #[constInherentImplJ ["N"] (constParamJ "N"),
    fnJ ["x"] (inherentConstCallJ [constLitArgJ 4])]) ==
  some [("S_m", defOf ["N", "x"] (.var "N")),
    ("unknown_fn", defOf ["x"] (.app "S_m" [.lit (.int 4), .var "x"]))]
#guard implDefs (Json.arr #[constInherentImplJ ["N"] (constParamJ "N"),
    constGenCallerJ (inherentConstCallJ [constRefArgJ "N"])]) ==
  some [("S_m", defOf ["N", "x"] (.var "N")),
    ("unknown_fn", defOf ["N", "x"] (.app "S_m" [.var "N", .var "x"]))]
-- The parameter `N` of the `impl` has the type `usize`.
#guard match parseHaxFileWithTExpr (Json.arr #[constInherentImplJ ["N"] (constParamJ "N")]) with
  | .ok (_, tis, _, _) =>
    match tis.lookup "S_m" with
    | some ti => ti.paramTypes == [("N", .uint .wsize), ("x", .uint .w32)]
    | none => false
  | .error _ => false
-- The const generic parameters of the `impl` come before those of the method.
#guard match parseHaxItemTExpr constGenFnJ {} ["M"] with
  | .ok (some (_, _, _, ti)) => ti.paramTypes.map (·.1) == ["M", "N", "x"]
  | _ => false
-- A method of an `impl` without const generic parameters, and its call, take none.
#guard implDefs (Json.arr #[constInherentImplJ [] (varJ u32J "x"),
    fnJ ["x"] (inherentConstCallJ [])]) ==
  some [("S_m", defOf ["x"] (.var "x")), ("unknown_fn", defOf ["x"] (.app "S_m" [.var "x"]))]
-- The method `m` of `impl<const N: usize> Tr for S` is `Tr_m N x`, and its call resolved
-- to the `impl` at `4` is `Tr_m 4 x`; without const generic parameters both take none.
#guard implDefs (Json.arr #[constTraitImplJ ["N"] (constParamJ "N"),
    fnJ ["x"] (traitImplConstCallJ [constLitArgJ 4])]) ==
  some [("Tr_m", defOf ["N", "x"] (.var "N")),
    ("unknown_fn", defOf ["x"] (.app "Tr_m" [.lit (.int 4), .var "x"]))]
#guard implDefs (Json.arr #[constTraitImplJ [] (varJ u32J "x"),
    fnJ ["x"] (traitImplConstCallJ [])]) ==
  some [("Tr_m", defOf ["x"] (.var "x")), ("unknown_fn", defOf ["x"] (.app "Tr_m" [.var "x"]))]
-- A method reading a const generic parameter that neither it nor its `impl` declares.
#guard implRefusal (Json.arr #[constInherentImplJ ["N"] (constParamJ "K")]) ==
  some ("unsupported construct in `m`: the const generic parameters [K] are declared neither " ++
    "by the function nor by its `impl` (parameters of a trait or of another enclosing item)")
-- A const generic argument that is neither a literal nor a const generic parameter of the
-- caller, of the `impl` of a resolved trait-method call and of an inherent method call.
#guard implRefusal (Json.arr #[constTraitImplJ ["N"] (constParamJ "N"),
    fnJ ["x"] (traitImplConstCallJ [Json.mkObj [("Const", Json.mkObj [])]])]) ==
  some ("unsupported construct: a call of `m` through an `impl` with a const generic " ++
    "argument that is neither a literal nor a const generic parameter of the caller")
#guard implRefusal (Json.arr #[constInherentImplJ ["N"] (constParamJ "N"),
    fnJ ["x"] (inherentConstCallJ [Json.mkObj [("Const", Json.mkObj [])]])]) ==
  some "unsupported construct: a call of `m` with a const generic argument"

/-- `impl<const N: usize> Clone for u32 { fn clone() -> u32 { N } }`: an `impl` of a `core`
    trait, whose method reads a const generic parameter of the `impl`. -/
def constGenCloneImpl : Json :=
  Json.mkObj [
    ("owner_id", Json.mkObj [("contents", Json.mkObj [
      ("id", Json.num 7), ("value", Json.mkObj [("is_local", Json.bool true)])])]),
    ("kind", Json.mkObj [("Impl", Json.mkObj [
      ("of_trait", Json.mkObj [("value", Json.mkObj [("def_id", Json.mkObj [
        ("contents", Json.mkObj [("value",
          mkDefIdJson "core" [defIdSeg "TypeNs" "clone", defIdSeg "TypeNs" "Clone"])])])])]),
      ("self_ty", Json.mkObj [("value", Json.mkObj [("Uint", Json.str "U32")])]),
      ("items", Json.arr #[Json.mkObj [
        ("ident", Json.arr #[Json.str "clone"]),
        ("kind", Json.mkObj [("Fn", Json.mkObj [("def", Json.mkObj [
          ("params", Json.arr #[]), ("ret", u32J), ("body", constParamJ "N")])])])]])])])]

-- The method of an `impl` of a `core` trait contributes no definition and is not parsed.
#guard match parseHaxFileWithTExpr (Json.arr #[constGenCloneImpl, fnJ ["x"] (varJ u32J "x")]) with
  | .ok (_, _, _, proc) => proc.map (·.1) == ["unknown_fn"]
  | .error _ => false

/-- `impl IndexMut<usize> for u32 { fn index_mut(..) -> u32 { N } }`: an `impl` of the
    `core` trait `IndexMut` whose method the parse would refuse (Bertie's
    `impl IndexMut for Bytes` returns `&mut self.0[i]`). -/
def indexMutImplJ : Json :=
  Json.mkObj [
    ("owner_id", Json.mkObj [("contents", Json.mkObj [
      ("id", Json.num 8), ("value", Json.mkObj [("is_local", Json.bool true)])])]),
    ("kind", Json.mkObj [("Impl", Json.mkObj [
      ("of_trait", Json.mkObj [("value", Json.mkObj [("def_id", Json.mkObj [
        ("contents", Json.mkObj [("value", mkDefIdJson "core"
          [defIdSeg "TypeNs" "ops", defIdSeg "TypeNs" "index",
           defIdSeg "TypeNs" "IndexMut"])])])])]),
      ("self_ty", Json.mkObj [("value", Json.mkObj [("Uint", Json.str "U32")])]),
      ("items", Json.arr #[Json.mkObj [
        ("ident", Json.arr #[Json.str "index_mut"]),
        ("kind", Json.mkObj [("Fn", Json.mkObj [("def", Json.mkObj [
          ("params", Json.arr #[]), ("ret", u32J), ("body", constParamJ "N")])])])]])])])]

-- The `index_mut` method of a `core` `IndexMut` impl is neither a definition nor a
-- refusal under the keep-going mode, so a function next to it, here one calling
-- `core::ops::IndexMut::index_mut`, is kept and not omitted as a caller of a refused
-- `index_mut`.
#guard match HaxAdapter.parseHaxFileWithTExprReport (Json.arr #[indexMutImplJ,
    fnJ ["x"] (callJ u32J "core" [("TypeNs", "ops"), ("TypeNs", "index"),
      ("TypeNs", "IndexMut"), ("ValueNs", "index_mut")] [varJ u32J "x", varJ u32J "x"])])
    (keepGoing := true) with
  | .ok ((_, _, _, proc), refused) => proc.map (·.1) == ["unknown_fn"] && refused.isEmpty
  | .error _ => false

/-- The top-level constant `k::m::K` (`segs` ending in `K`) with the body `x`. -/
def constItemJ (segs : List (String × String)) : Json :=
  Json.mkObj [("def_id", defIdJ "k" segs), ("kind", Json.mkObj [("Const", Json.arr #[
    Json.arr #[Json.str ((segs.getLast?.map (·.2)).getD "")], Json.mkObj [], u32J,
    varJ u32J "x"])])]

/-- Two constants `K` of the modules `a` and `b`, and a function reading `a::K`. -/
def collidingConstsExport : Json :=
  Json.arr #[constItemJ [("TypeNs", "a"), ("ValueNs", "K")],
    constItemJ [("TypeNs", "b"), ("ValueNs", "K")],
    fnJ [] (VariantFnValue.globalNameJ (defIdJ "k" [("TypeNs", "a"), ("ValueNs", "K")]) u32J)]

-- The two constants are `a_K` and `b_K`, and the read of `a::K` is `a_K`.
#guard fnNameCollisions collidingConstsExport == ["K"]
#guard match parseHaxFileWithTExpr collidingConstsExport with
  | .ok (_, _, _, proc) => proc.map (·.1) == ["a_K", "b_K", "unknown_fn"] &&
      (proc.lookup "unknown_fn").map (·.erase) == some (.var "a_K")
  | .error _ => false
-- A reference type that is not `[region, inner(, mutability)]`.
#guard (bodyRefusal? none false (varJ (tyJ (Json.mkObj [("Ref", Json.mkObj [])])) "r")).isSome
#guard (bodyRefusal? none false
  (varJ (tyJ (Json.mkObj [("Ref", Json.arr #[Json.null, u32J, Json.bool true])])) "r")).isNone

/-- The block `{ x }` with the safety mode `mode`. -/
def blockJ (mode : String) : Json :=
  nodeJ u32J (Json.mkObj [("Block", Json.mkObj [("stmts", Json.arr #[]),
    ("expr", varJ u32J "x"), ("safety_mode", Json.str mode)])])

#guard bodyRefusal? none false (blockJ "ExplicitUnsafe") ==
  some "unsupported construct: an `unsafe` block"
#guard (bodyRefusal? none false (blockJ "BuiltinUnsafe")).isNone
#guard (bodyRefusal? none false (blockJ "Safe")).isNone

/-- `for i in 0..4 { acc = acc + i }` with the accumulator `acc`. -/
def accFold : ImpExpr :=
  .forFold "i" (.lit (.int 0)) (.lit (.int 4))
    (.seq (.letBind "acc" (.app "add" [.var "acc", .var "i"]) (.var "acc")) .unitVal)

-- An accumulator bound nowhere is listed; a bound one is not, and the pass leaves the
-- term unchanged.
#guard freeFoldAccums [] accFold == ["acc"]
#guard freeFoldAccums [] (.letBind "acc" (.lit (.int 0)) accFold) == []
#guard initMissingFoldAccums [] (.letBind "acc" (.lit (.int 0)) accFold) ==
  .letBind "acc" (.lit (.int 0)) accFold

/-- `for i in 0..4 { let mut buf = new(); if c { buf.push(i) }; use(buf) }`: `buf` is
    bound first in each iteration. -/
def localBufFold : ImpExpr :=
  .forFold "i" (.lit (.int 0)) (.lit (.int 4))
    (.seq (.letBind "buf" (.app "new" []) .unitVal)
      (.seq (.ifThenElse (.var "c")
        (.letBind "buf" (.app "push" [.var "buf", .var "i"]) (.var "buf")) .unitVal)
        (.app "use" [.var "buf"])))

/-- `for i in 0..4 { if c { buf = i }; use(buf) }`: the first iteration may read `buf`
    from before the fold. -/
def condBufFold : ImpExpr :=
  .forFold "i" (.lit (.int 0)) (.lit (.int 4))
    (.seq (.ifThenElse (.var "c") (.letBind "buf" (.var "i") (.var "buf")) .unitVal)
      (.app "use" [.var "buf"]))

-- An accumulator bound before every read of the iteration is not listed; one written on a
-- branch and read after it is.
#guard freeFoldAccums [] localBufFold == []
#guard freeFoldAccums [] condBufFold == ["buf"]
#guard (postPipelineRefusals [("f", localBufFold)]).all (·.2.1 != "unbound-fold-accumulator")

/-- `let r := cfContinue v; body`. -/
def cfLet (body : ImpExpr) : ImpExpr := .letBind "r" (.cfContinue (.var "v")) body

-- Pass D rewrites a binding that is not read and keeps one that is.
#guard Canonicalize.canonicalizeDeadCFBindings (cfLet .unitVal) ==
  .letBind "r" (.cfBreak .unitVal) .unitVal
#guard Canonicalize.canonicalizeDeadCFBindings (cfLet (.var "r")) == cfLet (.var "r")
#guard (Canonicalize.canonicalizeRefusals (cfLet .unitVal)).isEmpty
#guard (Canonicalize.canonicalizeRefusals (cfLet (.var "r"))).length == 1

/-- `let _assign1 := if c then a else _assign0; body`. -/
def assignLet (body : ImpExpr) : ImpExpr :=
  .letBind "_assign1" (.ifThenElse (.var "c") (.var "a") (.var "_assign0")) body

-- Pass G rewrites a binding that is not read and keeps one that is.
#guard Canonicalize.canonicalizeIfElseAssign (assignLet .unitVal) ==
  .letBind "_assign1" (.ifThenElse (.var "c") (.var "a") .unitVal) .unitVal
#guard Canonicalize.canonicalizeIfElseAssign (assignLet (.var "_assign1")) ==
  assignLet (.var "_assign1")
#guard (Canonicalize.canonicalizeRefusals (assignLet (.var "_assign1"))).length == 1

-- The post-pipeline refusals and their keep-going omission: `bad` holds a hax `Todo` and
-- an unbound accumulator, `g` calls `bad`, `f` is kept.
#guard (postPipelineRefusals [("f", .var "x"), ("bad", .seq (.app "todo:x" []) accFold)]).map
    (fun (n, k, _) => (n, k)) == [("bad", "unbound-fold-accumulator"), ("bad", "validate")]
#guard
  let defs : List (String × TExpr) :=
    [("f", .mk (.var "x") .int), ("bad", .mk .unitVal .unit), ("g", .mk (.app "bad" []) .unit)]
  let (kept, removed) := omitPostPipelineRefusals [("bad", "validate", "w")] defs
  kept == ["f"] && removed.map (·.1) == ["bad", "g"]

-- An unknown option is recorded; a known one is not.
#guard (parseArgs ["--hxa", "--emit-certified", "f.json"]).unknownArgs == ["--hxa"]
#guard (parseArgs ["--hax", "--emit-certified", "f.json"]).unknownArgs.isEmpty

/-! ### Functions made `Deps` operations, and iterator methods without a translation

`--opaque FN,FN` names functions of the crate, by emitted or Rust name, that contribute no
definition: every call of one calls the `Deps` field of its emitted name
(`fnItemIsOpaque`). A call of `core`'s `step_by`, `split_whitespace` or
`split_ascii_whitespace` is refused (`iterAdapterCallRefusal?`), so that the function
holding it can be passed to `--opaque`. -/

-- `--opaque` accumulates its comma-separated names over repeated uses.
#guard
  let o := parseArgs ["--hax", "--opaque", "f,S_m", "--opaque", "g", "x.json"]
  o.opaqueFns == ["f", "S_m", "g"] && o.unknownArgs.isEmpty && o.inputFile == some "x.json"

/-- An export of `enc (a : bool)` and of `g x y = enc x y`, neither under an attribute. -/
def opaqueCliExport : Json :=
  Json.arr #[fnItemWithParams "enc" #[boolParamJson "a"]
      (haxVarRefT (Json.mkObj [("value", Json.str "Bool")]) "a"),
    fnItemWithParams "g" #[boolParamJson "x", boolParamJson "y"] (callTwoJson "enc")]

-- Named by `--opaque`, `enc` has no definition and `g` calls the `Deps` field `enc`.
#guard match parseHaxFileWithTExprReport opaqueCliExport (opaqueFns := ["enc"]) with
  | .ok ((_, fnTypes, raw, proc), _) =>
    raw.map (·.1) == ["g"] &&
      ((toLeanCertifiedFileTyped raw "Test" [] fnTypes proc).splitOn
        "class TestDeps where\n  enc ").length == 2
  | .error _ => false
#guard match parseHaxFileWithTExprReport opaqueCliExport with
  | .ok ((_, _, raw, _), _) => raw.map (·.1) == ["enc", "g"]
  | .error _ => false
-- A method is named by its emitted name `S_u32_m` or by its Rust name `m`.
#guard match parseHaxFileWithTExprReport twoImplsExport (opaqueFns := ["S_u32_m"]) with
  | .ok ((_, _, raw, _), _) => raw.map (·.1) == ["S_bool_m"]
  | .error _ => false
#guard match parseHaxFileWithTExprReport twoImplsExport (opaqueFns := ["m"]) with
  | .ok _ => false
  | .error e => e == "no functions or constants found in hax export"

/-- `h (x : u32) = <core method f of seg>(x, x)` and `g x = h x`. -/
def iterMethodExport (seg f : String) : Json :=
  let ps := #[Json.mkObj [("pat", bindPatJ "x"), ("ty", u32J)]]
  Json.arr #[
    fnItemWithParams "h" ps
      (callJ u32J "core" [("TypeNs", seg), ("ValueNs", f)] [varJ u32J "x", varJ u32J "x"]),
    fnItemWithParams "g" ps (callJ u32J "k" [("ValueNs", "h")] [varJ u32J "x"])]

-- A call of `step_by` or `split_whitespace` is refused; under `--opaque h` the function
-- holding it is a `Deps` operation and its caller is kept.
#guard match parseHaxFileWithTExpr (iterMethodExport "Iterator" "step_by") with
  | .error e => e.startsWith "unsupported construct: a call of the iterator method `step_by`"
  | .ok _ => false
#guard match parseHaxFileWithTExpr (iterMethodExport "str" "split_whitespace") with
  | .error e =>
    e.startsWith "unsupported construct: a call of the iterator method `split_whitespace`"
  | .ok _ => false
#guard match parseHaxFileWithTExprReport (iterMethodExport "Iterator" "step_by")
    (opaqueFns := ["h"]) with
  | .ok ((_, _, raw, _), refused) => raw.map (·.1) == ["g"] && refused.isEmpty
  | .error _ => false
-- A `core` method of another name is not refused.
#guard (parseHaxFileWithTExpr (iterMethodExport "Iterator" "step")).toOption.isSome

end SilentDropRefusals

/-! ## The range decision of the monadic emission

The three outcomes of `MonadicEmit.rangePlan` on the examples of
`MonadicEmit.RangeExamples`: a function accepted at the full type ranges, one accepted under its
summary, and the rest; and the refusal of summaries that `Range.checkSums` does not accept. -/

#guard Hax.MonadicEmit.RangeExamples.chkPlan
#guard Hax.MonadicEmit.RangeExamples.chkEmission
#guard Hax.MonadicEmit.RangeExamples.chkBadSums

/-! ## Monadic emission

The A-normal `do` rendering of `--emit-monadic` (`MonadicEmit.renderBody`), one pin per
construct, and the effect closure. The rendered bodies follow in `MonadicOut` as
definitions over `HaxLean.RuntimeM`, so that they elaborate. -/

namespace MonadicEmission

open MonadicEmit

-- Checked arithmetic and indexing, a call of a monadic function, arguments left to right.
#guard renderBody { monadic := ["g"] } (.letBind "x" (.app "index" [.var "a", .var "i"])
    (.app "Add#64" [.var "x", .app "g" [.var "a"]])) ==
  "  do\n    let x ← Hax.indexM a i\n    let _m0 ← g a\n    Hax.addM_w 64 x _m0"

-- A partial operation in a branch is bound inside the branch.
#guard renderBody { monadic := [] } (.ifThenElse (.app "Lt" [.var "i", .app "len" [.var "a"]])
    (.app "index" [.var "a", .var "i"]) (.lit (.int 0))) ==
  "  do\n    if Hax.lt i (Hax.array_len a) then\n      Hax.indexM a i\n    else\n      pure (0 : Int)"

-- A counted loop with a monadic body.
#guard renderBody { monadic := [] } (.letBind "acc" (.lit (.int 0))
    (.seq (.forFold "j" (.lit (.int 0)) (.var "n") (.letBind "acc"
      (.app "Add#32" [.var "acc", .app "index" [.var "a", .var "j"]]) (.var "acc"))) (.var "acc"))) ==
  "  do\n    let acc := (0 : Int)\n    Hax.foldRangeM (0 : Int) n acc fun j acc => do\n      let _m0 ← Hax.indexM a j\n      Hax.addM_w 32 acc _m0"

-- A reverse loop with a `break`: the forward counter, the reverse one computed from it.
#guard renderBody { monadic := [] } (.letBind "acc" (.lit (.int 0))
    (.seq (.forFoldRev "j" (.lit (.int 0)) (.var "n")
      (.seq (.ifThenElse (.app "Gt" [.app "index" [.var "a", .var "j"], .lit (.int 9)])
        (.cfBreak .unitVal) .unitVal)
      (.letBind "acc" (.app "Add#32" [.var "acc", .lit (.int 1)]) (.var "acc")))) (.var "acc"))) ==
  "  do\n    let acc := (0 : Int)\n    let _wf ← Hax.forFoldM (0 : Int) n acc fun _k acc => do\n      let j := (0 : Int) + n - 1 - _k\n      let _m0 ← Hax.indexM a j\n      if Hax.gt _m0 (9 : Int) then\n        pure (Hax.cfBreak acc)\n      else\n        let acc ← Hax.addM_w 32 acc (1 : Int)\n        pure (Hax.cfContinue acc)\n    pure _wf.merge"

-- `map` with a monadic closure.
#guard renderBody { monadic := ["g"] } (.app "map" [.var "xs", .lam ["x"] (.app "g" [.var "x"])]) ==
  "  do\n    (xs).mapM (fun x => do\n        g x)"

-- `unwrap` of a scrutinee, signed division.
#guard renderBody { monadic := [] } (.match_ (.app "unwrap" [.var "o"])
    [(.wildcard, .app "Div#i32" [.var "a", .var "b"])]) ==
  "  do\n    let _m0 ← Hax.unwrapM o\n    match _m0 with\n    | _ =>\n      Hax.divM_iw 32 a b"

-- The `unwrap` of an `Option` that `markNamedProj` marks is guarded the same way.
#guard renderBody { monadic := [] } (.match_ (.app "::unwrapOption" [.var "o"])
    [(.wildcard, .app "Div#i32" [.var "a", .var "b"])]) ==
  "  do\n    let _m0 ← Hax.unwrapM o\n    match _m0 with\n    | _ =>\n      Hax.divM_iw 32 a b"

-- A variable rebound in a monadic branch is returned by the branch and rebound.
#guard renderBody { monadic := [] } (.letBind "y" (.lit (.int 0))
    (.seq (.ifThenElse (.app "Lt" [.var "i", .lit (.int 3)])
      (.letBind "y" (.app "index" [.var "a", .var "i"]) (.var "y")) .unitVal) (.var "y"))) ==
  "  do\n    let y := (0 : Int)\n    let y ← do\n      if Hax.lt i (3 : Int) then\n        let y ← Hax.indexM a i\n        pure y\n      else\n        pure y\n    pure y"

-- A `while` loop.
#guard renderBody { monadic := [] } (.letBind "x" (.lit (.int 0))
    (.seq (.whileFold (.app "Lt" [.var "x", .lit (.int 10)])
      (.letBind "x" (.app "Add#64" [.var "x", .lit (.int 1)]) (.var "x"))) (.var "x"))) ==
  "  do\n    let x := (0 : Int)\n    let _wf ← Hax.whileFoldM x (fun x => pure (Hax.lt x (10 : Int))) fun x => do\n      let x ← Hax.addM_w 64 x (1 : Int)\n      pure (Hax.cfContinue x)\n    pure _wf.merge"

-- `assert!` as a statement.
#guard renderBody { monadic := [] } (.seq (.app "assert" [.app "Lt" [.var "i", .lit (.int 3)]])
    (.app "index" [.var "a", .var "i"])) ==
  "  do\n    let _ ← Hax.assertM (Hax.lt i (3 : Int))\n    Hax.indexM a i"

-- A tuple returned by a monadic call is destructured by the bind.
#guard renderBody { monadic := ["g2"] } (.letBind "_tup" (.app "g2" [.var "a"])
    (.letBind "p" (.proj (.var "_tup") 0) (.letBind "q" (.proj (.var "_tup") 1)
      (.app "Add#64" [.var "p", .var "q"])))) ==
  "  do\n    let (p, q) ← g2 a\n    Hax.addM_w 64 p q"

-- A loop with an early return.
#guard renderBody { monadic := [] } (.seq (.forFoldReturn "j" (.lit (.int 0)) (.var "n")
    (.seq (.ifThenElse (.app "Gt" [.app "index" [.var "a", .var "j"], .lit (.int 9)])
      (.cfBreak (.var "j")) .unitVal) .unitVal)) (.lit (.int (-1)))) ==
  "  do\n    let _fr ← Hax.forFoldReturnM (0 : Int) n () fun j _acc => do\n      let _m0 ← Hax.indexM a j\n      if Hax.gt _m0 (9 : Int) then\n        pure (Hax.cfBreak (Hax.cfBreak j))\n      else\n        pure <|\n          Hax.cfContinue ()\n    match (show ControlFlow _ (ControlFlow Unit _) from _fr) with\n    | .Break _v => pure _v\n    | .Continue _ =>\n      pure (-1 : Int)"

-- Mutual recursion: a call of the other function of the cycle is a bind.
#guard renderBody { monadic := ["ev", "od"] } (.ifThenElse (.app "Eq" [.var "n", .lit (.int 0)])
    (.lit (.bool true)) (.app "od" [.app "Sub#64" [.var "n", .lit (.int 1)]])) ==
  "  do\n    if Hax.beq n (0 : Int) then\n      pure true\n    else\n      let _m0 ← Hax.subM_w 64 n (1 : Int)\n      od _m0"
#guard recursiveFns [("ev", ["od"]), ("od", ["ev"]), ("p", ["q"]), ("q", [])] ["ev", "od", "p"] ==
  ["ev", "od"]

-- The effect closure: `f` indexes, `g` calls `f`; the untagged `Add` of `h` is total; the
-- group `["n", "g"]` (a trait method and its `impl`) follows `g`.
#guard effectClosure [("f", .app "index" [.var "a", .lit (.int 0)]), ("g", .app "f" [.var "a"]),
    ("h", .app "Add" [.var "x", .var "y"]), ("k", .app "m" [.var "x"])]
    [["m", "h"], ["n", "g"]] == ["f", "g", "n"]
-- A function proved not to panic stays total, and so do its callers.
#guard effectClosure [("f", .app "index" [.var "a", .lit (.int 0)]), ("g", .app "f" [.var "a"])]
    [] { noPanic := ["f"] } == []

-- A width tag selects the guarded operation; a field tag and an untagged operator are total.
#guard (guardedHead? "Shl#i16" [.var "a", .var "b"]).map (·.1) == some "Hax.shlM_iw 16"
#guard (guardedHead? "Rem#size" [.var "a", .var "b"]).map (·.1) == some "Hax.remM_w Hax.usizeBits"
#guard (guardedHead? "Mul#p7" [.var "a", .var "b"]).isNone
#guard (guardedHead? "Mul" [.var "a", .var "b"]).isNone
#guard (guardedHead? "index" [.var "a", .var "RangeFull"]).isNone
#guard (guardedHead? "index" [.var "a", .app "Range" [.var "l", .var "h"]]).map (·.1) ==
  some "Hax.slice_rangeM"

-- The option is parsed.
#guard (parseArgs ["--hax", "--emit-certified", "--emit-monadic", "f.json"]).emitMonadic

/-- `fn f(a: u64, b: u64) -> u64 { a * b }` with the checked `*` of `u64`. -/
def mulFnU64Checked : TExpr :=
  .mk (.letBind "a" (.mk (.var "a") (.uint .w64))
    (.mk (.letBind "b" (.mk (.var "b") (.uint .w64))
      (.mk (.app "Mul#64" [.mk (.var "a") (.uint .w64), .mk (.var "b") (.uint .w64)])
        (.uint .w64))) (.uint .w64))) (.uint .w64)

-- A constant of the effect closure is bound by `←` where it is read: in an argument of
-- an arithmetic operation and in a loop bound. Its readers join the closure.
#guard renderBody { monadic := ["K"] } (.letBind "acc" (.lit (.int 0))
    (.seq (.forFold "j" (.lit (.int 0)) (.var "K")
      (.letBind "acc" (.app "Div#size" [.var "acc", .var "K"]) (.var "acc"))) (.var "acc"))) ==
  "  do\n    let acc := (0 : Int)\n    let _m0 ← K\n    Hax.foldRangeM (0 : Int) _m0 acc fun j acc => do\n      let _m1 ← K\n      Hax.divM_w Hax.usizeBits acc _m1"
#guard renderBody { monadic := ["K"] } (.var "K") == "  do\n    K"
#guard effectClosure [("K", .app "Add#size" [.var "A", .lit (.int 16)]),
    ("f", .app "Div#size" [.var "K", .lit (.int 16)]), ("A", .lit (.int 3))] == ["K", "f"]

-- In the file printer, the monadic function is a `do` block and the file imports the
-- guarded operations; without the option the file does not.
#guard ((toLeanCertifiedFileTyped [("f", mulFnU64Checked)] "Test" [] [] []
    (emitMonadic := true)).splitOn
      "def f (a : Int) (b : Int) :=\n  do\n    Hax.mulM_w 64 a b\n").length == 2
#guard ((toLeanCertifiedFileTyped [("f", mulFnU64Checked)] "Test" [] [] []
    (emitMonadic := true)).splitOn "import HaxLean.RuntimeM\n").length == 2
#guard ((toLeanCertifiedFileTyped [("f", mulFnU64Checked)] "Test" [] [] []).splitOn
    "HaxLean.RuntimeM").length == 1
-- A function without a partial operation prints as without the option.
#guard ((toLeanCertifiedFileTyped [("f", mulFnU64)] "Test" [] [] []
    (emitMonadic := true)).splitOn "def f (a : Int) (b : Int) :=\nHax.mul a b\n").length == 2

/-- The range candidates of `MonadicEmit.RangeExamples.input` at the printed literals. -/
def rangeCandsHK (ts : List (String × TExpr)) : MonadicEmit.RangeInput :=
  { MonadicEmit.RangeExamples.input with texprs := ts }

/-- The file of `h` (an index, accepted under its call site) and `k` (a loop calling `h`,
    accepted at the full type ranges), with or without the range candidates. -/
def rangeFileHK (cands : Bool) : String :=
  toLeanCertifiedFileTyped
    [("h", MonadicEmit.RangeExamples.hF), ("k", MonadicEmit.RangeExamples.kF)] "Test"
    (emitMonadic := true) (rangeCands := if cands then some rangeCandsHK else none)

-- With the candidates, `k` is total and calls `h_pure`, `h` is monadic with its total
-- surface `h_pure`, and the file carries `k_noPanic` and imports the range checker.
#guard ((rangeFileHK true).splitOn "theorem k_noPanic ").length == 2
#guard ((rangeFileHK true).splitOn "theorem h_noPanicOn ").length == 2
#guard ((rangeFileHK true).splitOn "def h_pure (a : Array (Int)) (i : Int) :=\n").length == 2
#guard ((rangeFileHK true).splitOn "import HaxLean.Range.Heads\n").length == 2
#guard ((rangeFileHK true).splitOn "let _ := h_pure a j\n").length == 2
-- Without them, the file is the `--emit-monadic` file of P3: no range text, `k` monadic.
#guard rangeFileHK false == toLeanCertifiedFileTyped
    [("h", MonadicEmit.RangeExamples.hF), ("k", MonadicEmit.RangeExamples.kF)] "Test"
    (emitMonadic := true)
#guard ((rangeFileHK false).splitOn "Range.").length == 1
#guard ((rangeFileHK false).splitOn "_pure").length == 1

end MonadicEmission

/-! The bodies pinned in `MonadicEmission`, as definitions over `HaxLean.RuntimeM`. -/

namespace MonadicOut

open HaxLean.Aeneas.Std (RustM)

/-- A constant of the effect closure. -/
def K :=
  do
    Hax.addM_w Hax.usizeBits (3 : Int) (16 : Int)

/-- A closure constant read in a loop bound and in a division. -/
def constUse :=
  do
    let acc := (0 : Int)
    let _m0 ← K
    Hax.foldRangeM (0 : Int) _m0 acc fun j acc => do
      let _m1 ← K
      Hax.divM_w Hax.usizeBits acc _m1

/-- Callee of `checked`. -/
def g (a : Array Int) :=
  do
    Hax.indexM a (0 : Int)

/-- Callee of `destructure`. -/
def g2 (a : Array Int) : RustM (Int × Int) :=
  do
    let x ← Hax.indexM a (0 : Int)
    pure (x, x)

/-- Checked arithmetic, indexing and a monadic call. -/
def checked (a : Array Int) (i : Int) :=
  do
    let x ← Hax.indexM a i
    let _m0 ← g a
    Hax.addM_w 64 x _m0

/-- A partial operation in a branch. -/
def guardedIf (a : Array Int) (i : Int) :=
  do
    if Hax.lt i (Hax.array_len a) then
      Hax.indexM a i
    else
      pure (0 : Int)

/-- A counted loop. -/
def sumLoop (a : Array Int) (n : Int) :=
  do
    let acc := (0 : Int)
    Hax.foldRangeM (0 : Int) n acc fun j acc => do
      let _m0 ← Hax.indexM a j
      Hax.addM_w 32 acc _m0

/-- A reverse loop with `break`. -/
def revBreak (a : Array Int) (n : Int) :=
  do
    let acc := (0 : Int)
    let _wf ← Hax.forFoldM (0 : Int) n acc fun _k acc => do
      let j := (0 : Int) + n - 1 - _k
      let _m0 ← Hax.indexM a j
      if Hax.gt _m0 (9 : Int) then
        pure (Hax.cfBreak acc)
      else
        let acc ← Hax.addM_w 32 acc (1 : Int)
        pure (Hax.cfContinue acc)
    pure _wf.merge

/-- `map` with a monadic closure. -/
def mapCall (xs : Array (Array Int)) :=
  do
    (xs).mapM (fun x => do
        g x)

/-- `unwrap` and signed division. -/
def unwrapDiv (o : Option Int) (a b : Int) :=
  do
    let _m0 ← Hax.unwrapM o
    match _m0 with
    | _ =>
      Hax.divM_iw 32 a b

/-- A variable rebound in a monadic branch. -/
def rebind (a : Array Int) (i : Int) :=
  do
    let y := (0 : Int)
    let y ← do
      if Hax.lt i (3 : Int) then
        let y ← Hax.indexM a i
        pure y
      else
        pure y
    pure y

/-- A `while` loop. -/
def whileLoop :=
  do
    let x := (0 : Int)
    let _wf ← Hax.whileFoldM x (fun x => pure (Hax.lt x (10 : Int))) fun x => do
      let x ← Hax.addM_w 64 x (1 : Int)
      pure (Hax.cfContinue x)
    pure _wf.merge

/-- `assert!` as a statement. -/
def asserted (a : Array Int) (i : Int) :=
  do
    let _ ← Hax.assertM (Hax.lt i (3 : Int))
    Hax.indexM a i

/-- A destructured monadic call. -/
def destructure (a : Array Int) :=
  do
    let (p, q) ← g2 a
    Hax.addM_w 64 p q

/-- A loop with an early return. -/
def earlyReturn (a : Array Int) (n : Int) :=
  do
    let _fr ← Hax.forFoldReturnM (0 : Int) n () fun j _acc => do
      let _m0 ← Hax.indexM a j
      if Hax.gt _m0 (9 : Int) then
        pure (Hax.cfBreak (Hax.cfBreak j))
      else
        pure <|
          Hax.cfContinue ()
    match (show ControlFlow _ (ControlFlow Unit _) from _fr) with
    | .Break _v => pure _v
    | .Continue _ =>
      pure (-1 : Int)

mutual
/-- Mutual recursion, a fixpoint in the order of `RustM`. -/
def ev (n : Int) :=
  do
    if Hax.beq n (0 : Int) then
      pure true
    else
      let _m0 ← Hax.subM_w 64 n (1 : Int)
      od _m0
partial_fixpoint
/-- The other function of the cycle. -/
def od (n : Int) :=
  do
    if Hax.beq n (0 : Int) then
      pure false
    else
      let _m0 ← Hax.subM_w 64 n (1 : Int)
      ev _m0
partial_fixpoint
end

end MonadicOut

namespace ConsumedFieldsGate

/-! The consumed-fields gate of the typed parse (`HaxAdapter.ConsumedFields`). A field of a
witness node is read when removing it changes `observe`, the body refusal and the erased
typed parse of the node; over the witnesses of an expression kind, the fields read are the
kind's `consumed` list and the fields not read its `irrelevant` list. A field no list
declares refuses the node, naming kind and field, and so does a kind without an arm. -/

open Lean Hax.HaxAdapter Hax.HaxAdapter.ConsumedFields

/-- The expression node of kind `k` with the fields `fs`, of type `bool`. -/
def node (k : String) (fs : List (String × Json)) : Json :=
  Json.mkObj [("ty", Json.str "Bool"), ("contents", Json.mkObj [(k, Json.mkObj fs)])]

/-- A read of the local variable `n`. -/
def var (n : String) : Json :=
  node "VarRef" [("id", Json.mkObj [("name", Json.str n), ("id", toJson (0 : Nat))])]

/-- The `DefId` of `krate` with the path segments `segs`, each `(namespace, name)`. -/
def defId (krate : String) (segs : List (String × String)) : Json :=
  Json.mkObj [("krate", Json.str krate), ("path", Json.arr (segs.map fun (ns, n) =>
    Json.mkObj [("data", Json.mkObj [(ns, Json.str n)]),
      ("disambiguator", toJson (0 : Nat))]).toArray)]

/-- A non-default value of an irrelevant field. -/
def other : Json := Json.mkObj [("id", toJson (1 : Nat))]

/-- The binding pattern of the variable `n`. -/
def bindPat (n : String) : Json :=
  Json.mkObj [("ty", Json.str "Bool"), ("contents", Json.mkObj [("Binding", Json.mkObj [
    ("mode", Json.mkObj [("by_ref", Json.str "No"), ("mutability", Json.str "Not")]),
    ("var", Json.mkObj [("name", Json.str n), ("id", toJson (1 : Nat))]),
    ("subpattern", Json.null), ("ty", Json.str "Bool"), ("is_primary", Json.bool true)])])]

/-- The fields of the payload of kind `k` of the node `j`. -/
def entries (j : Json) (k : String) : List (String × Json) :=
  match j.getObjVal? "contents" >>= (·.getObjVal? k) with
  | .ok (.obj kvs) => kvs.toList
  | _ => []

/-- The node `j` without the field `f` of its payload of kind `k`. -/
def drop (j : Json) (k f : String) : Json :=
  j.setObjVal! "contents" (Json.mkObj [(k, Json.mkObj ((entries j k).filter (·.1 != f)))])

/-- The body refusal and the erased typed parse of `j`. -/
def observe (j : Json) : Option String × Option ImpExpr :=
  (bodyRefusal? none false j, (parseHaxTExpr j).toOption.map (·.erase))

/-- Whether removing the field `f` from one of the witnesses `ws` of kind `k` changes it. -/
def reads (k : String) (ws : List Json) (f : String) : Bool :=
  ws.any fun w => (entries w k).any (·.1 == f) && observe (drop w k f) != observe w

/-- Whether the lists `a` and `b` have the same elements. -/
def sameSet (a b : List String) : Bool := a.all b.contains && b.all a.contains

/-- Whether, over the witnesses `ws` of the expression kind `k`, the fields read are
    `consumed .expr k` and the fields not read are `irrelevant .expr k`. -/
def readsExactly (k : String) (ws : List Json) : Bool :=
  let fs := ((ws.flatMap fun w => (entries w k).map (·.1)).eraseDups).filter (!isSpanField ·)
  sameSet (fs.filter (reads k ws)) (consumed .expr k) &&
    sameSet (fs.filter (!reads k ws ·)) (irrelevant .expr k)

/-- The witnesses of the expression kinds, each field of each kind given a value whose
    removal shows whether the parse reads it. -/
def witnesses : List (String × List Json) :=
  let item (n : String) := Json.mkObj [("def_id", defId "k" [("ValueNs", n)])]
  let lit (fs : List (String × Json)) := node "Literal" fs
  [("VarRef", [var "x"]),
   ("UpvarRef", [node "UpvarRef" [("var_hir_id", Json.mkObj [("name", Json.str "u")]),
      ("closure_def_id", defId "k" [("ValueNs", "f")])]]),
   ("GlobalName", [node "GlobalName" [("item", item "g"), ("constructor", other)]]),
   ("Literal", [lit [("lit", Json.mkObj [("node", Json.mkObj [("Int",
        Json.arr #[Json.str "5", Json.str "Unsuffixed"])])]), ("neg", Json.bool true)],
      lit [("Int", Json.arr #[Json.str "6", Json.str "Unsuffixed"])],
      lit [("Bool", Json.bool true)], lit [("Byte", toJson (7 : Nat))],
      lit [("ByteStr", Json.arr #[Json.arr #[toJson (1 : Nat)], Json.str "Cooked"])],
      lit [("Str", Json.str "s")]]),
   ("If", [node "If" [("cond", var "c"), ("then", var "a"), ("else_opt", var "b"),
      ("if_then_scope", other)]]),
   ("Call", [node "Call" [("fun", node "GlobalName" [("item", item "f")]),
      ("args", Json.arr #[var "x"]), ("ty", Json.str "Bool"),
      ("from_hir_call", Json.bool true)]]),
   ("Let", [node "Let" [("expr", var "x"), ("pat", bindPat "y")]]),
   ("Block", [node "Block" [("stmts", Json.arr #[Json.mkObj [("kind", Json.mkObj [("Expr",
        Json.mkObj [("expr", var "x"), ("scope", other)])])]]),
      ("expr", var "y"), ("safety_mode", Json.str "Safe"), ("region_scope", other),
      ("targeted_by_break", Json.bool true)],
      node "Block" [("expr", var "y"), ("safety_mode", Json.str "ExplicitUnsafe")]]),
   ("Match", [node "Match" [("scrutinee", var "s"), ("arms", Json.arr #[Json.mkObj [
      ("pattern", bindPat "z"), ("guard", Json.null), ("body", var "z"),
      ("lint_level", other), ("scope", other)]])]]),
   ("Tuple", [node "Tuple" [("fields", Json.arr #[var "a", var "b"])]]),
   ("Array", [node "Array" [("fields", Json.arr #[var "a"])]]),
   ("Assign", [node "Assign" [("lhs", var "x"), ("rhs", var "y")]]),
   ("AssignOp", [node "AssignOp" [("op", Json.str "Add"), ("lhs", var "x"),
      ("rhs", var "y")]]),
   ("Borrow", [node "Borrow" [("arg", var "x"), ("borrow_kind", Json.str "Shared")],
      node "Borrow" [("arg", var "x"),
        ("borrow_kind", Json.mkObj [("Mut", Json.mkObj [("kind", Json.str "Default")])])]]),
   ("Deref", [node "Deref" [("arg", var "x")]]),
   ("Loop", [node "Loop" [("body", var "x")]]),
   ("Return", [node "Return" [("value", var "x")]]),
   ("Binary", [node "Binary" [("op", Json.str "Add"), ("lhs", var "x"), ("rhs", var "y")]]),
   ("LogicalOp", [node "LogicalOp" [("op", Json.str "And"), ("lhs", var "x"),
      ("rhs", var "y")]]),
   ("Unary", [node "Unary" [("op", Json.str "Not"), ("arg", var "x")]]),
   ("Field", [node "Field" [("field", defId "k" [("TypeNs", "S"), ("ValueNs", "g")]),
      ("lhs", var "s")]]),
   ("TupleField", [node "TupleField" [("field", toJson (1 : Nat)), ("lhs", var "p")]]),
   ("Index", [node "Index" [("lhs", var "a"), ("index", var "i")]]),
   ("Cast", [node "Cast" [("source", var "x")]]),
   ("Use", [node "Use" [("source", var "x")]]),
   ("NeverToAny", [node "NeverToAny" [("source", var "x")]]),
   ("Box", [node "Box" [("value", var "x")]]),
   ("Adt", [node "Adt" [("info", Json.mkObj [("variant", defId "k" [("TypeNs", "S")])]),
      ("fields", Json.arr #[Json.mkObj [("field", defId "k" [("TypeNs", "S"),
        ("ValueNs", "a")]), ("value", var "x")]]),
      ("user_ty", other), ("repr", Json.str "Struct")],
      node "Adt" [("info", Json.mkObj [("variant", defId "k" [("TypeNs", "S")])]),
      ("base", Json.mkObj [("DefaultFields", Json.arr #[Json.str "Bool"])])]]),
   ("Repeat", [node "Repeat" [("value", var "x"), ("count", var "n")]]),
   ("PlaceTypeAscription", [node "PlaceTypeAscription" [("source", var "x"),
      ("user_ty", other)]]),
   ("ValueTypeAscription", [node "ValueTypeAscription" [("source", var "x"),
      ("user_ty", other)]]),
   ("PointerCoercion", [node "PointerCoercion" [("source", var "x"),
      ("cast", Json.str "Unsize")]]),
   ("NamedConst", [node "NamedConst" [("item", item "C"), ("user_ty", other)]]),
   ("ConstParam", [node "ConstParam" [("param", Json.mkObj [("name", Json.str "N"),
      ("index", toJson (0 : Nat))]), ("def_id", defId "k" [("TypeNs", "N")])]]),
   ("ConstRef", [node "ConstRef" [("id", Json.mkObj [("name", Json.str "N")])]]),
   ("StaticRef", [node "StaticRef" [("def_id", defId "k" [("ValueNs", "S")]),
      ("alloc_id", toJson (3 : Nat)), ("ty", Json.str "Bool")]]),
   ("Yield", [node "Yield" [("value", var "x")]])]

/-- The witnessed kinds whose reads differ from their declaration (expected empty). -/
def misread : List String :=
  (witnesses.filter fun (k, ws) => !readsExactly k ws).map (·.1)

#guard misread == []

/-- Whether the parse of `j` is refused with a message containing each of `subs`. -/
def refusedWith (j : Json) (subs : List String) : Bool :=
  match parseHaxTExpr j with
  | .error m => subs.all fun s => (m.splitOn s).length > 1
  | .ok _ => false

/-- The checks of the gate by name: undeclared fields and kinds without an arm refuse,
    default values do not, and the declared lists of each kind are disjoint. -/
def gateChecks : List (String × Bool) :=
  let one := toJson (1 : Nat)
  [("every expression kind refuses an undeclared field, naming kind and field",
      (kinds .expr).all fun k => refusedWith (node k [("zz_unread", one)]) [k, "zz_unread"]),
   ("a default value of an undeclared field is admitted",
      !refusedWith (node "Deref" [("arg", var "x"), ("zz_unread", Json.null)]) []),
   ("an expression kind without an arm is refused",
      ["ZstLiteral", "InlineAsm", "OffsetOf"].all fun k =>
        refusedWith (node k []) [k, "has no arm"]),
   ("the consumed and irrelevant lists are disjoint",
      [NodeClass.expr, .stmt, .arm, .adtExpr, .pat, .item].all fun c =>
        (kinds c).all fun k => (consumed c k).all (!(irrelevant c k).contains ·)),
   ("a statement with an undeclared field",
      refusedWith (node "Block" [("stmts", Json.arr #[Json.mkObj [("kind", Json.mkObj
        [("Let", Json.mkObj [("pattern", bindPat "y"), ("initializer", var "x"),
          ("zz_unread", one)])])]]), ("expr", var "y")]) ["Let", "zz_unread"]),
   ("a match arm with an undeclared field",
      refusedWith (node "Match" [("scrutinee", var "s"), ("arms", Json.arr #[Json.mkObj [
        ("pattern", bindPat "z"), ("body", var "z"), ("zz_unread", one)]])])
        ["Arm", "zz_unread"]),
   ("a struct expression with an undeclared field",
      refusedWith (node "Adt" [("info", Json.mkObj [("variant", defId "k" [("TypeNs", "S")])]),
        ("zz_unread", one)]) ["Adt", "zz_unread"]),
   ("a pattern with an undeclared field",
      (patRefusal? (Json.mkObj [("contents", Json.mkObj [("Binding", Json.mkObj [
        ("var", Json.mkObj [("name", Json.str "y")]), ("zz_unread", one)])])])).isSome),
   ("an item kind without an arm",
      (itemRefusal? (Json.mkObj [("kind", Json.mkObj [("Union", Json.arr #[])])])).isSome),
   ("a static mut",
      (itemRefusal? (Json.mkObj [("kind", Json.mkObj [("Static",
        Json.arr #[Json.bool true])])])).isSome),
   ("an immutable static has an arm",
      (itemRefusal? (Json.mkObj [("kind", Json.mkObj [("Static",
        Json.arr #[Json.bool false])])])).isNone),
   ("an undeclared field of a function's def",
      (itemRefusal? (Json.mkObj [("kind", Json.mkObj [("Fn", Json.mkObj [
        ("def", Json.mkObj [("body", Json.null), ("zz_unread", one)])])])])).isSome)]

/-- The names of the failing checks (expected empty). -/
def failedChecks : List String := (gateChecks.filter (!·.2)).map (·.1)

#guard failedChecks == []

end ConsumedFieldsGate

/-! ## ADT short-name collisions, string data, a `match` bound to a tuple

Two structs whose paths end in the same segment are named by their shortest
distinguishing module suffix (`HaxAdapter.qualifyAdtCollisions`), at their
definitions and at every type that names them. Rust `str` and `String` are both
read at the byte type `HaxAdapter.stringBytesType`. A `match` bound to a tuple
pattern is printed in parentheses. -/

namespace AdtCollision

open Lean

/-- The path segment `{"data": {ns: nm}}`. -/
def seg (ns nm : String) : Json := Json.mkObj [("data", Json.mkObj [(ns, Json.str nm)])]

/-- A `def_id` node of krate `krate` and path `segs`, in the inline form. -/
def did (krate : String) (segs : List Json) : Json :=
  Json.mkObj [("contents", Json.mkObj [("id", (7 : Nat)), ("value",
    Json.mkObj [("krate", Json.str krate), ("path", Json.arr segs.toArray)])])]

/-- The type of the ADT `k::mods::s` with no type arguments. -/
def adtTy (krate : String) (mods : List String) (s : String) : Json :=
  Json.mkObj [("value", Json.mkObj [("Adt", Json.mkObj [("value", Json.mkObj [
    ("def_id", did krate (mods.map (seg "TypeNs") ++ [seg "TypeNs" s])),
    ("generic_args", Json.arr #[])])])])]

/-- The Rust type `str`. -/
def strTy : Json := Json.mkObj [("value", Json.str "Str")]

/-- The Rust type `alloc::string::String`. -/
def stringTy : Json := adtTy "alloc" ["string"] "String"

/-- A struct field `nm : ty`. -/
def field (nm : String) (ty : Json) : Json :=
  Json.mkObj [("ident", Json.arr #[Json.str nm, Json.null]), ("ty", ty)]

/-- The item `struct k::mods::s { fields }`. -/
def structItem (mods : List String) (s : String) (fields : List Json) : Json :=
  Json.mkObj [("def_id", did "k" (mods.map (seg "TypeNs") ++ [seg "TypeNs" s])),
    ("kind", Json.mkObj [("Struct", Json.arr #[Json.arr #[Json.str s, Json.null], Json.null,
      Json.mkObj [("Struct", Json.mkObj [("fields", Json.arr fields.toArray)])]])])]

/-- `proto::Msg` and `protocol::Msg`, the second with a field of the first and a
    `String` field; `a::x::Key` and `b::x::Key`; `Other`. -/
def collidingExport : Json := Json.arr #[
  structItem ["proto"] "Msg" [field "a" (adtTy "k" [] "Other")],
  structItem ["protocol"] "Msg" [field "m" (adtTy "k" ["proto"] "Msg"), field "s" stringTy],
  structItem ["a", "x"] "Key" [field "t" strTy], structItem ["b", "x"] "Key" [],
  structItem [] "Other" []]

#guard (HaxAdapter.adtCollisionRenames (HaxAdapter.adtDefKeys collidingExport)).toOption ==
  some
  [(("k", #["proto", "Msg"]), "proto_Msg"), (("k", #["protocol", "Msg"]), "protocol_Msg"),
   (("k", #["a", "x", "Key"]), "a_x_Key"), (("k", #["b", "x", "Key"]), "b_x_Key")]

-- The structs keep apart, and the field of type `proto::Msg` names it.
#guard ((HaxAdapter.qualifyAdtCollisions collidingExport).map (fun j =>
    (HaxAdapter.parseStructDefsFromJson j).map (fun si =>
      (si.name, si.fields.map fun f => (f.name, f.impType.toLeanTypeStrSurface))))).toOption ==
  some
  [("proto_Msg", [("a", "Other")]),
   ("protocol_Msg", [("m", "proto_Msg"), ("s", "Array (Int)")]),
   ("a_x_Key", [("t", "Array (Int)")]), ("b_x_Key", []), ("Other", [])]

/-- An export without a collision. -/
def plainExport : Json := Json.arr #[structItem ["m"] "Msg" [], structItem [] "Other" []]

-- An export without a collision is returned unchanged.
#guard match HaxAdapter.qualifyAdtCollisions plainExport with
  | .ok j => j == plainExport
  | .error _ => false

-- Two definitions whose named segments agree at every depth are refused.
#guard (HaxAdapter.adtCollisionRenames [("k", #["a", "K"]), ("k", #["a", "", "K"])]).toOption
  |>.isNone

-- `str` and `String` are both the byte type, with no opaque ADT to declare.
#guard HaxAdapter.parseHaxType strTy == HaxAdapter.stringBytesType
#guard HaxAdapter.parseHaxType stringTy == HaxAdapter.stringBytesType
#guard (HaxAdapter.parseHaxType stringTy).collectOpaqueAdtNames == []

/-- `let (a, b) := match e { None => (x, y), Some(k) => (k, y) }; f(a, b)`. -/
def letMatch : ImpExpr :=
  .letBind "_tup" (.match_ (.var "e")
      [(.nonePat, .tuple [.var "x", .var "y"]),
       (.somePat (.varPat "k"), .tuple [.var "k", .var "y"])])
    (.letBind "a" (.proj (.var "_tup") 0) (.letBind "b" (.proj (.var "_tup") 1)
      (.app "f" [.var "a", .var "b"])))

#guard toLean letMatch 1 ==
  "  let (a, b) := (match e with\n  | none => (x, y)\n  | some (k) => (k, y))\n  f a b"

-- A call bound to a tuple pattern is printed without parentheses.
#guard toLean (.letBind "_tup" (.app "g" []) (.letBind "a" (.proj (.var "_tup") 0)
    (.letBind "b" (.proj (.var "_tup") 1) (.app "f" [.var "a", .var "b"])))) 1 ==
  "  let (a, b) := g\n  f a b"

end AdtCollision

/-! ## Ranges as values, equality of a `core` trait, `?` below the first level

A `core::ops::Range` value is the sequence of its positions (`HaxAdapter.adtAsType`),
the type of `Hax.Range lo hi`, and indexing by a variable of that type is the slice
from its first element over its length (`HaxAdapter.tRangeVarIndex`). A call of
`core::cmp::PartialEq::eq` keeps the builtin head `eq` when a local function is named
`eq` (`HaxAdapter.extractDefIdName`). A `match` or an `if` with a `?` in an arm or a
branch at any depth is bound in front of the application it is an argument of
(`HaxAdapter.tIsEarlyExitMatch`), and a `let` whose value returns early below its
first level takes the rest of the block as the continuation of each result
(`pushIntoCfTails`), also for a `let` in a sequence (a reassignment `x = e?;`). -/

namespace CfTailsRanges

open Lean Hax.HaxAdapter

/-- The path segment `{"data": {ns: nm}}`. -/
def seg (ns nm : String) : Json := Json.mkObj [("data", Json.mkObj [(ns, Json.str nm)])]

/-- A `def_id` node of krate `krate`, path `segs`, kind `kind` and parent `parent`. -/
def did (krate : String) (segs : List Json) (kind parent : Json) : Json :=
  Json.mkObj [("contents", Json.mkObj [("value", Json.mkObj [("krate", Json.str krate),
    ("path", Json.arr segs.toArray), ("kind", kind), ("parent", parent)])])]

/-- The trait method `core::<m>::<T>::<f>`. -/
def traitMethod (m t f : String) : Json :=
  did "core" [seg "TypeNs" m, seg "TypeNs" t, seg "ValueNs" f] (Json.str "AssocFn")
    (did "core" [seg "TypeNs" m, seg "TypeNs" t] (Json.str "Trait") .null)

-- `PartialEq::eq` keeps the builtin head beside a local `eq`; `Default::default`, whose
-- name is no builtin head, is qualified beside a local `default`.
#guard extractDefIdName (traitMethod "cmp" "PartialEq" "eq") []
  { krates := ["k"], fnNames := ["eq"] } == "eq"
#guard extractDefIdName (traitMethod "default" "Default" "default") []
  { krates := ["k"], fnNames := ["default"] } == "Default_default"

/-- The type `core::ops::Range<usize>`. -/
def rangeTy : Json := Json.mkObj [("value", Json.mkObj [("Adt", Json.mkObj [("value",
  Json.mkObj [("def_id", did "core" [seg "TypeNs" "ops", seg "TypeNs" "range",
    seg "TypeNs" "Range"] (Json.str "Struct") .null),
  ("generic_args", Json.arr #[Json.mkObj [("Type", Json.mkObj [("value",
    Json.mkObj [("Uint", Json.str "Usize")])])]])])])])]

-- A range is the sequence of its positions, printed `Array (Int)` as `Hax.Range` returns.
#guard parseHaxType rangeTy == .slice (.uint .wsize)
#guard (parseHaxType rangeTy).toLeanTypeStrSurface == "Array (Int)"

/-- `a[r]` with `r : Range<usize>`, after the adapter. -/
def rangeIndex : ImpExpr :=
  .app "index" [.var "a", (tRangeVarIndex (.mk (.var "r") .unknown)
    (Json.mkObj [("ty", rangeTy)])).erase]

#guard rangeIndex == .app "index" [.var "a", .app "Range"
  [.app "index" [.var "r", .lit (.int 0)],
   .app "add" [.app "index" [.var "r", .lit (.int 0)], .app "len" [.var "r"]]]]
-- The index is printed as a slice.
#guard (toLean rangeIndex).startsWith "Hax.slice_range a "

/-- A return of `Err(e)`. -/
def ret : TExpr :=
  .mk (.earlyReturn (.mk (.app "Err" [.mk (.var "e") .unknown]) .unknown)) .unknown

/-- `match a { A => X, _ => Err(E)? }`. -/
def labelsArg : TExpr := .mk (.match_ (.mk (.var "a") .unknown) [(.ctorPat "A" [],
  .mk (.app "X" []) .unknown), (.wildcard,
  .mk (.match_ (.mk (.app "Err" [.mk (.var "E") .unknown]) .unknown)
    [(.okPat (.varPat "v"), .mk (.var "v") .unknown), (.errPat (.varPat "e"), ret)]) .unknown)])
  .unknown

-- `Ok(f(match a { A => X, _ => Err(E)? }))`: the `match` is bound in front of both calls.
#guard (tFloatEarlyExitArgs "Ok" [tFloatEarlyExitArgs "f" [labelsArg] .unknown] .unknown).erase
  == .letBind "_try_a" labelsArg.erase (.app "Ok" [.app "f" [.var "_try_a"]])
-- An `if` without a return is not bound.
#guard !tIsEarlyExitMatch (.mk (.ifThenElse (.mk (.var "c") .bool) (.mk (.var "y") .unknown)
  (.mk (.var "z") .unknown)) .unknown)

/-- The `match` of `s?` after the pipeline, whose `Ok` arm yields `k val`. -/
def tryM (s : ImpExpr) (k : ImpExpr → ImpExpr) : ImpExpr :=
  .match_ s [(.okPat (.varPat "val"), k (.var "val")),
    (.errPat (.varPat "residual"), .cfBreak (.app "Err" [.var "residual"]))]

/-- `let mut o = g(x)?; o = h(o)?; Ok(o)` after the pipeline: the reassignment is a
    `let` in a sequence. -/
def reassign : ImpExpr :=
  .letBind "o" (tryM (.app "g" [.var "x"]) id)
    (.seq (.seq (.letBind "o" (tryM (.app "h" [.var "o"]) id) (.var "o")) .unitVal)
      (.app "Ok" [.var "o"]))

#guard toLean (stripFunctionTailCfBreak reassign) 1 ==
  "  match g x with\n  | Except.ok (val) =>\n    let o := val\n    match h o with\n" ++
  "    | Except.ok (val) =>\n      let o := val\n      Except.ok o\n" ++
  "    | Except.error (residual) => Except.error residual\n" ++
  "  | Except.error (residual) => Except.error residual"

/-- `let t = match a { A => X, _ => Err(E)? }; Ok(f(t))` after the pipeline. -/
def armTry : ImpExpr :=
  .letBind "_try" (.match_ (.var "a") [(.ctorPat "A" [], .app "X" []),
      (.wildcard, tryM (.app "Err" [.var "E"]) .cfContinue)])
    (.app "Ok" [.app "f" [.var "_try"]])

#guard toLean (stripFunctionTailCfBreak armTry) 1 ==
  "  match a with\n  | .A =>     let _try := X\n    Except.ok (f _try)\n" ++
  "  | _ =>     match Except.error E with\n    | Except.ok (val) =>       let _try := val\n" ++
  "      Except.ok (f _try)\n    | Except.error (residual) => Except.error residual"

/-- `let k = if c { l += 1; xpd(l)? } else { xpd(d)? }; (Ok(k), l)` after the pipeline. -/
def branchTry : ImpExpr :=
  .letBind "k" (.ifThenElse (.var "c")
      (.seq (.letBind "l" (.app "add" [.var "l", .lit (.int 1)]) (.var "l"))
        (tryM (.app "xpd" [.var "l"]) .cfContinue))
      (tryM (.app "xpd" [.var "d"]) .cfContinue))
    (.tuple [.app "Ok" [.var "k"], .var "l"])

#guard toLean (stripFunctionTailCfBreak branchTry) 1 ==
  "  if Hax.bne c 0 then\n    let l := Hax.add l (1 : Int)\n    match xpd l with\n" ++
  "    | Except.ok (val) =>       let k := val\n      (Except.ok k, l)\n" ++
  "    | Except.error (residual) => Except.error residual\n  else\n    match xpd d with\n" ++
  "    | Except.ok (val) =>       let k := val\n      (Except.ok k, l)\n" ++
  "    | Except.error (residual) => Except.error residual"

/-- `let out = match t { 0 => { chk(b)?; out } _ => out }; Ok(out)` after the pipeline:
    the `?` is a statement of an arm. -/
def stmtArmTry : ImpExpr :=
  .letBind "_mtup" (.match_ (.var "t") [
      (.litPat (.int 0), .match_ (.app "chk" [.var "b"]) [(.okPat (.varPat "val"), .var "out"),
        (.errPat (.varPat "residual"),
          .seq (.cfBreak (.app "Err" [.var "residual"])) (.var "out"))]),
      (.wildcard, .var "out")])
    (.letBind "out" (.var "_mtup") (.app "Ok" [.var "out"]))

#guard toLean (stripFunctionTailCfBreak stmtArmTry) 1 ==
  "  match t with\n  | 0 =>     match chk b with\n" ++
  "    | Except.ok (val) =>       let _mtup := out\n      let out := _mtup\n" ++
  "      Except.ok out\n    | Except.error (residual) => Except.error residual\n" ++
  "  | _ =>     let _mtup := out\n    let out := _mtup\n    Except.ok out"

end CfTailsRanges

/-! ## Polymorphic `core` helpers, enum casts, recursion, `BEq`, accessors, ascriptions

`o.ok_or(e)` and `r.map_err(f)` are printed as `Option.elim` and `Except.mapError` at
each call, so they are not `Deps` fields of one type. A cast `x as u8` of a field-less
enum reads `E.discriminant x`, defined from the variants' discriminants
(`HaxAdapter.variantDiscriminants`). A recursive definition with an annotated result
is a `partial def`. `BEq` is derived for the enums a body compares (`comparedAdts`).
A projection head qualified by its receiver's type keeps it under the usage-based
qualifier. A `let` ascription keyed by a name is dropped where another binding of the
name has another or an unknown type (`consistentLetTypes`). -/

namespace EnumCastsRecursion

open Lean Hax.HaxAdapter

-- `ok_or` and `map_err` print as core Lean terms and are no `Deps` fields.
#guard toLean (.app "f" [.app "ok_or" [.var "o", .var "e"],
    .app "map_err" [.app "g" [.var "x"], .lam ["_"] (.var "E")]]) ==
  "f (Option.elim o (Except.error e) Except.ok) (Except.mapError ((fun _ => E)) (g x))"
#guard isAlwaysBuiltin "ok_or" && isAlwaysBuiltin "map_err"
#guard builtinHeads.contains "ok_or" && builtinHeads.contains "map_err"

-- The printed `ok_or` elaborates at two payload types in one body.
example (o : Option (Array Int)) (p : Option Bool) (e : Int) :
    Except Int (Array Int) × Except Int Bool :=
  (Option.elim o (Except.error e) Except.ok, Option.elim p (Except.error e) Except.ok)

/-- A unit variant `n` with the discriminant entry `d` and, for `some s`, the literal
    `s` as its `disr_expr`. -/
def variant (n : String) (d : Json) (lit? : Option String) : Json :=
  Json.mkObj ([("ident", Json.arr #[Json.str n, Json.null]), ("discr", d)] ++
    match lit? with
    | some s => [("disr_expr", Json.mkObj [("body", Json.mkObj [("expr", Json.mkObj [
        ("contents", Json.mkObj [("Literal", Json.mkObj [("lit", Json.mkObj [("node",
          Json.mkObj [("Int", Json.arr #[Json.str s, Json.str "Unsuffixed"])])]),
          ("neg", Json.bool false)])])])])])]
    | none => [])

/-- `enum H { A = 1, B, C = 254 }`. -/
def enumH : Json := Json.arr #[Json.mkObj [("kind", Json.mkObj [("Enum", Json.arr #[
  Json.arr #[Json.str "H", Json.null], Json.null, Json.arr #[
    variant "A" (Json.mkObj [("Explicit", Json.null)]) (some "1"),
    variant "B" (Json.mkObj [("Relative", (1 : Nat))]) none,
    variant "C" (Json.mkObj [("Explicit", Json.null)]) (some "254")]])])]]

#guard (parseEnumDefsFromJson enumH).map (fun ei => ei.variants.map (·.discr)) ==
  [[some 1, some 2, some 254]]
#guard (parseEnumDefsFromJson enumH).map (·.discriminantDef?) ==
  [some ("/-- The discriminant of `H`, the value of an `as` cast. -/\n" ++
    "def H.discriminant : H → Int\n  | .A => 1\n  | .B => 2\n  | .C => 254")]
-- An enum with a payload has none.
#guard EnumInfo.discriminantDef?
  { name := "P", variants := [{ name := "V", payload := [.int], discr := some 0 }] } == none

/-- `x as u8` with `x : H`. -/
def castH : Json :=
  let adt := Json.mkObj [("value", Json.mkObj [("Adt", Json.mkObj [("value", Json.mkObj [
    ("def_id", Json.mkObj [("contents", Json.mkObj [("value", Json.mkObj [
      ("krate", Json.str "k"), ("path", Json.arr #[Json.mkObj [("data",
        Json.mkObj [("TypeNs", Json.str "H")])]])])])]),
    ("generic_args", Json.arr #[])])])])]
  let u8 := Json.mkObj [("value", Json.mkObj [("Uint", Json.str "U8")])]
  let v := Json.mkObj [("ty", adt), ("contents", Json.mkObj [("VarRef", Json.mkObj [
    ("id", Json.mkObj [("name", Json.str "x"), ("id", (0 : Nat))])])])]
  Json.mkObj [("ty", u8), ("contents", Json.mkObj [("Cast", Json.mkObj [("source", v)])])]

#guard (parseHaxTExpr castH).toOption.map (·.erase) ==
  some (.app "cast#8" [.app "H::discriminant" [.var "x"]])
#guard toLean (.app "cast#8" [.app "H::discriminant" [.var "x"]]) ==
  "Hax.castVal_w 8 (H.discriminant x)"

/-- The printed enum and its discriminant. -/
inductive H : Type where
  | A
  | B
  | C
  deriving Inhabited

/-- The discriminant of `H`, the value of an `as` cast. -/
def H.discriminant : H → Int
  | .A => 1
  | .B => 2
  | .C => 254

example : H.discriminant .C = 254 := rfl

/-- `fn padlen(n: u64) -> u64 { padlen(n) }`, one parameter binding and the body. -/
def padlen : TExpr :=
  .mk (.letBind "n" (.mk (.var "n") (.uint .w64))
    (.mk (.app "padlen" [.mk (.var "n") (.uint .w64)]) (.uint .w64))) (.uint .w64)

-- A recursive definition is a `partial def` with its `Int` result annotated.
#guard toLeanDefTyped "padlen" padlen (.app "padlen" [.var "n"]) (recursive := true) ==
  "partial def padlen (n : Int) : Int :=\npadlen n\n"
#guard toLeanDefTyped "padlen" padlen (.app "padlen" [.var "n"]) ==
  "def padlen (n : Int) :=\npadlen n\n"
-- A call of itself that passes its parameter unchanged has no measure.
#guard toLeanDefTyped "padlen" padlen (.app "padlen" [.var "n"]) (recursive := true)
    (selfRecursive := true) ==
  "partial def padlen (n : Int) : Int :=\npadlen n\n"

/-- The signature `fn f(b: &[u8], i: usize) -> usize`, a call of `f` as the body. -/
def sliceIdxSig (f : String) : TExpr :=
  .mk (.letBind "b" (.mk (.var "b") (.slice (.uint .w8)))
    (.mk (.letBind "i" (.mk (.var "i") (.uint .wsize))
      (.mk (.app f [.mk (.var "b") (.slice (.uint .w8)), .mk (.var "i") (.uint .wsize)])
        (.uint .wsize))) (.uint .wsize))) (.uint .wsize)

/-- `if i >= b.len() { 0 } else { b[i] + scan(b, i + 1) }`. -/
def scanBody : ImpExpr :=
  .ifThenElse (.app "ge" [.var "i", .app "len" [.var "b"]]) (.lit (.int 0))
    (.app "add" [.app "index" [.var "b", .var "i"],
      .app "scan" [.var "b", .app "add" [.var "i", .lit (.int 1)]]])

/-- The `decreasing_by` proof printed with a measure. -/
def decreasingText : String :=
  "decreasing_by\n" ++
  "  all_goals grind [Hax.add, Hax.sub, Hax.lt, Hax.le, Hax.gt, Hax.ge, Hax.band, Hax.bor,\n" ++
  "    Hax.bnot, Hax.array_len, Hax.slice_range, Hax.slice_from, Array.size_extract]\n"

-- An index passed as `i + 1` under the test `i < b.len()` is measured by the distance
-- to the bound.
#guard toLeanDefTyped "scan" (sliceIdxSig "scan") scanBody (recursive := true)
    (selfRecursive := true) ==
  "def scan (b : Array (Int)) (i : Int) : Int :=\n  if Hax.ge i (Hax.array_len b) then\n" ++
  "    (0 : Int)\n  else\n    Hax.add (Hax.index b i) (scan b (Hax.add i (1 : Int)))\n" ++
  "termination_by (Hax.array_len b - i).toNat\n" ++ decreasingText
-- Without the test, the index has no bound and the definition is a `partial def`.
#guard toLeanDefTyped "scan" (sliceIdxSig "scan")
    (.app "scan" [.var "b", .app "add" [.var "i", .lit (.int 1)]]) (recursive := true)
    (selfRecursive := true) ==
  "partial def scan (b : Array (Int)) (i : Int) : Int :=\nscan b (Hax.add i (1 : Int))\n"
-- On a cycle through another function, it is a `partial def`.
#guard (toLeanDefTyped "scan" (sliceIdxSig "scan") scanBody (recursive := true)).startsWith
  "partial def scan "

/-- `if b.len() < 4 { 0 } else { drop2(&b[2..b.len()], i) }`. -/
def drop2Body : ImpExpr :=
  .ifThenElse (.app "lt" [.app "len" [.var "b"], .lit (.int 4)]) (.lit (.int 0))
    (.app "drop2" [.app "index" [.var "b", .app "Range" [.lit (.int 2), .app "len" [.var "b"]]],
      .var "i"])

-- A slice passed as a suffix from a positive literal, under a test giving a nonempty
-- slice, is measured by its size.
#guard toLeanDefTyped "drop2" (sliceIdxSig "drop2") drop2Body (recursive := true)
    (selfRecursive := true) ==
  "def drop2 (b : Array (Int)) (i : Int) : Int :=\n" ++
  "  if Hax.lt (Hax.array_len b) (4 : Int) then\n" ++
  "    (0 : Int)\n  else\n    drop2 (Hax.slice_range b (2 : Int) (Hax.array_len b)) i\n" ++
  "termination_by b.size\n" ++ decreasingText

/-- The printed `scan`. -/
def scan (b : Array (Int)) (i : Int) : Int :=
  if Hax.ge i (Hax.array_len b) then
    (0 : Int)
  else
    Hax.add (Hax.index b i) (scan b (Hax.add i (1 : Int)))
termination_by (Hax.array_len b - i).toNat
decreasing_by
  all_goals grind [Hax.add, Hax.sub, Hax.lt, Hax.le, Hax.gt, Hax.ge, Hax.band, Hax.bor,
    Hax.bnot, Hax.array_len, Hax.slice_range, Hax.slice_from, Array.size_extract]

/-- The printed `drop2`. -/
def drop2 (b : Array (Int)) (i : Int) : Int :=
  if Hax.lt (Hax.array_len b) (4 : Int) then
    (0 : Int)
  else
    drop2 (Hax.slice_range b (2 : Int) (Hax.array_len b)) i
termination_by b.size
decreasing_by
  all_goals grind [Hax.add, Hax.sub, Hax.lt, Hax.le, Hax.gt, Hax.ge, Hax.band, Hax.bor,
    Hax.bnot, Hax.array_len, Hax.slice_range, Hax.slice_from, Array.size_extract]

/-- The printed form of Bertie's `padlen`, a count passed as `n - 1` under `n > 0`. -/
def padlenB (b : Array (Int)) (n : Int) : Int :=
  if Hax.band (Hax.gt n (0 : Int)) (Hax.beq (Hax.index b (Hax.sub n (1 : Int))) (0 : Int)) then
    Hax.add (1 : Int) (padlenB b (Hax.sub n (1 : Int)))
  else
    (0 : Int)
termination_by n.toNat
decreasing_by
  all_goals grind [Hax.add, Hax.sub, Hax.lt, Hax.le, Hax.gt, Hax.ge, Hax.band, Hax.bor,
    Hax.bnot, Hax.array_len, Hax.slice_range, Hax.slice_from, Array.size_extract]

-- `E` is compared and its payload names `F`; `G` is not compared.
#guard comparedAdts [("eq", 2, [.adt "E" [], .adt "E" []], .bool)] []
  [{ name := "E", variants := [{ name := "A", payload := [.adt "F" []] }] },
   { name := "F", variants := [] }, { name := "G", variants := [] }] [] == ["E", "F"]
-- An equality test at an unknown type takes every enum.
#guard comparedAdts [("eq", 2, [.unknown, .unknown], .bool)] []
  [{ name := "E", variants := [] }, { name := "G", variants := [] }] [] == ["E", "G"]

-- A head `SenderChain.chain_key` keeps its qualification; a bare `.chain_key` takes it
-- from the usage table.
#guard qualifyProjectionsFromUsageT [] [("c", "Chain")]
    [("Chain", [("chain_key", "int", .unknown)]),
     ("SenderChain", [("chain_key", "int", .unknown)])] ["chain_key"]
    (.tuple [.app "SenderChain.chain_key" [.var "c"], .app ".chain_key" [.var "c"]]) ==
  .tuple [.app "SenderChain.chain_key" [.var "c"], .app "Chain.chain_key" [.var "c"]]

/-- `let s = t.1; let s = g(s); s`, the first binding of unknown type. -/
def rebind : TExpr :=
  .mk (.letBind "s" (.mk (.proj (.mk (.var "t") .unknown) 1) .unknown)
    (.mk (.letBind "s" (.mk (.app "g" [.mk (.var "s") (.adt "S" [])]) (.adt "S" []))
      (.mk (.var "s") (.adt "S" []))) (.adt "S" []))) (.adt "S" [])

-- The ascription of the second `s` is collected and dropped, since the first `s` has
-- an unknown type.
#guard collectLetBindingTypes (fun _ => none) (tAnnotateLetBindings rebind) == [("s", "S")]
#guard consistentLetTypes (tAnnotateLetBindings rebind)
  (collectLetBindingTypes (fun _ => none) (tAnnotateLetBindings rebind)) == []

end EnumCastsRecursion

/-! ## Indexing a `Vec` by a range variable; ascriptions of a rebound name

`v[r]` for `v : Vec<T>` reaches hax as the call `core::ops::Index::index(&v, r)`; with
`r` a variable of type `core::ops::Range` the index is the slice of `v` over `r`
(`HaxAdapter.tRangeVarIndex`), as for an `Index` node. A `let` ascription is printed
when every binding of its name has its type (`PrettyPrintT.ascribedLetTypes`); an
integer binding takes no ascription of its own, so `let len = b.len(); let len =
f(len);` ascribes neither binding. A recursive function whose result is a newtype is
a `partial def` when the newtype's inner type names no opaque type
(`PrettyPrintT.toLeanCertifiedFileTyped`). -/

namespace RangeCallLetTypes

open Lean Hax.HaxAdapter

/-- `Index::index(a, range)` with `range : Range<usize>`. -/
def indexRangeCallJson : Json :=
  let range := haxNodeT CfTailsRanges.rangeTy
    (Json.mkObj [("VarRef", Json.mkObj [("id", Json.mkObj [("name", Json.str "range")])])])
  haxNode (Json.mkObj [("Call", Json.mkObj [
    ("fun", haxFnJson "core" [defIdSeg "TypeNs" "ops", defIdSeg "TypeNs" "index",
      defIdSeg "TypeNs" "Index", defIdSeg "ValueNs" "index"]),
    ("args", Json.arr #[haxVarRef "a", range])])])

-- The index is the range from the first position of `range` over its length.
#guard (parseT indexRangeCallJson).erase == .app "index" [.var "a", .app "Range"
  [.app "index" [.var "range", .lit (.int 0)],
   .app "add" [.app "index" [.var "range", .lit (.int 0)], .app "len" [.var "range"]]]]
#guard (toLean (parseT indexRangeCallJson).erase).startsWith "Hax.slice_range a "

/-- `let len = b.len(); let len = f(len); len`, an integer and then a byte array. -/
def lenRebind : TExpr :=
  .mk (.letBind "len" (.mk (.app "Bytes_len" [.mk (.var "b") (.adt "Bytes" [])]) (.uint .wsize))
    (.mk (.letBind "len" (.mk (.app "f" [.mk (.var "len") (.uint .wsize)]) (.slice (.uint .w8)))
      (.mk (.var "len") (.slice (.uint .w8)))) (.slice (.uint .w8)))) (.slice (.uint .w8))

-- Only the second binding carries an ascription mark; the type map keeps it.
#guard collectLetBindingTypes (fun _ => none) (tAnnotateLetBindings lenRebind) ==
  [("len", "Array (Int)")]
#guard consistentLetTypes (tAnnotateLetBindings lenRebind)
  (collectLetBindingTypes (fun _ => none) (tAnnotateLetBindings lenRebind)) ==
  [("len", "Array (Int)")]
-- The first binding has the type `Int`, so neither binding is ascribed.
#guard ascribedLetTypes (fun _ => none) (tAnnotateLetBindings lenRebind) == []

/-- `let len = f(b); len`, one binding of a byte array. -/
def lenOnce : TExpr :=
  .mk (.letBind "len" (.mk (.app "f" [.mk (.var "b") (.uint .wsize)]) (.slice (.uint .w8)))
    (.mk (.var "len") (.slice (.uint .w8)))) (.slice (.uint .w8))

#guard ascribedLetTypes (fun _ => none) (tAnnotateLetBindings lenOnce) ==
  [("len", "Array (Int)")]

/-- `fn fks(n: usize) -> Bytes { fks(n) }`, one parameter binding and the body. -/
def fks : TExpr :=
  .mk (.letBind "n" (.mk (.var "n") (.uint .wsize))
    (.mk (.app "fks" [.mk (.var "n") (.uint .wsize)]) (.adt "Bytes" []))) (.adt "Bytes" [])

/-- The `partial def` lines of the file emitted for `fks` with the newtype `Bytes` over
    `inner`. -/
def fksPartialLines (inner : ImpType) : List String :=
  (toLeanCertifiedFileTyped [("fks", fks)] "Test" []
    [("fks", { paramTypes := [("n", .uint .wsize)], retType := .adt "Bytes" [] })] []
    [("Bytes", inner)]).splitOn "\n" |>.filter (·.startsWith "partial def")

-- A recursive function whose result is a newtype over a byte array is a `partial def`;
-- over an opaque type, which has no `Inhabited` instance, it is not.
#guard fksPartialLines (.slice (.uint .w8)) == ["partial def fks (n : Int) : Bytes :="]
#guard fksPartialLines (.adt "Opq" []) == []

end RangeCallLetTypes

/-! ## External inherent methods of one name, value-typed panics, one-tuples, closures

Methods of distinct inherent `impl`s of a dependency crate that share a short name
are named `Impl<d>_<name>` (`HaxAdapter.qualifyExternalInherentCollisions`). A panic
whose type is a value type is printed `default`, a projection of component `0` of a
one-tuple is its receiver (`markNamedProj`), and the calls in the body of a closure
reach the `Deps` collection (`collectAppCalls`, `collectTAppCalls`). -/

namespace ExtInherent

open Lean

/-- The `def_id` node of the inherent `impl` `d` of krate `k`, interned at `id`. -/
def implDid (id : Nat) (k : String) (d : Nat) : Json :=
  Json.mkObj [("contents", Json.mkObj [("id", id), ("value", Json.mkObj [("krate", .str k),
    ("path", Json.arr #[Json.mkObj [("data", .str "Impl"), ("disambiguator", d)]]),
    ("is_local", .bool false),
    ("kind", Json.mkObj [("Impl", Json.mkObj [("of_trait", .bool false)])])])])]

/-- The `def_id` node of the method `m` of the inherent `impl` `d` of krate `k`. -/
def methDid (id implId : Nat) (k : String) (d : Nat) (m : String) : Json :=
  Json.mkObj [("contents", Json.mkObj [("id", id), ("value", Json.mkObj [("krate", .str k),
    ("path", Json.arr #[Json.mkObj [("data", .str "Impl"), ("disambiguator", d)],
      Json.mkObj [("data", Json.mkObj [("ValueNs", .str m)]), ("disambiguator", (0 : Nat))]]),
    ("parent", implDid implId k d), ("is_local", .bool false), ("kind", .str "AssocFn")])])]

/-- `kem::Impl#7::encode`, `kem::Impl#8::encode`, `kem::Impl#7::key_gen`, and the
    first again. -/
def collidingExport : Json := Json.arr #[methDid 1 10 "kem" 7 "encode",
  methDid 2 11 "kem" 8 "encode", methDid 3 10 "kem" 7 "key_gen", methDid 1 10 "kem" 7 "encode"]

/-- The emitted names of the `def_id` nodes of the export `j`. -/
def names (j : Json) : List String :=
  match j with
  | .arr xs => xs.toList.map fun d => HaxAdapter.extractDefIdName d
  | _ => []

#guard names collidingExport == ["encode", "encode", "key_gen", "encode"]
#guard names (HaxAdapter.qualifyExternalInherentCollisions collidingExport) ==
  ["Impl7_encode", "Impl8_encode", "key_gen", "Impl7_encode"]

-- An export without a collision is returned unchanged.
#guard HaxAdapter.qualifyExternalInherentCollisions
    (Json.arr #[methDid 1 10 "kem" 7 "encode", methDid 3 10 "kem" 7 "key_gen"]) ==
  Json.arr #[methDid 1 10 "kem" 7 "encode", methDid 3 10 "kem" 7 "key_gen"]

/-- `if c { panic!() } else { x }` at the type `Bytes`. -/
def panicBranch : TExpr :=
  .mk (.ifThenElse (.mk (.var "c") .bool) (.mk (.app "panic" []) (.adt "Bytes" []))
    (.mk (.var "x") (.adt "Bytes" []))) (.adt "Bytes" [])

#guard ((toLean (markNamedProj panicBranch).erase).splitOn "default").length == 2
#guard toLean (markNamedProj (.mk (.app "panic" []) .unit)).erase == "()"

-- Component `0` of the one-tuple `(&c,)` of `format!("{}", c)` is `args`.
#guard toLean (markNamedProj
  (.mk (.proj (.mk (.var "args") (.tuple [.ref .int false])) 0) .int)).erase == "args"

-- `(0..len).map(|_| rand::random())`: the call in the closure is collected, a call
-- of the closure's parameter is not.
#guard (collectTAppCalls (.mk (.lam ["f"]
  (.mk (.app "random" [.mk (.app "f" []) .int]) .int)) (.fn [] .int))).map (·.1) == ["random"]
#guard collectAppCalls (.lam ["f"] (.app "random" [.app "f" []])) == [("random", 1)]

end ExtInherent

/-! ## `unwrap` and `expect`, external ADTs of one name, inhabited opaque types

A call of `unwrap` or `expect` on an `Option` or a `Result` is printed as
`Option.getD`, through `Except.toOption` for a `Result`, with `default` for the
panic (`markNamedProj`), so it is no `Deps` field of one type; a receiver of unknown
type keeps the call. External structs, enums and unions that share a short name with
each other or with a definition of the export are named by their shortest
distinguishing qualification (`HaxAdapter.qualifyExternalAdtCollisions`). Each opaque
type of the emitted file has an `Inhabited` instance from an element declared
beside it. -/

namespace UnwrapOpaque

open Lean

-- The markers print as core terms.
#guard toLean (.letBind "pk" (.app "::unwrapResult" [.app "dec" [.var "b"]])
    (.app "::unwrapOption" [.var "o"])) 1 ==
  "  let pk := Option.getD (Except.toOption (dec b)) default\n  Option.getD o default"

-- The printed terms elaborate at two payload types in one body.
example (b : Except Int (Array Int)) (o : Option Bool) : Array Int × Bool :=
  (Option.getD (Except.toOption b) default, Option.getD o default)

-- An `unwrap` whose receiver has no known type stays a call.
#guard (markNamedProj (.mk (.app "unwrap" [.mk (.var "x") .unknown]) .int)).erase ==
  .app "unwrap" [.var "x"]

/-- The opaque `Algorithm`. -/
def alg : ImpType := .adt "Algorithm" []

/-- The opaque `PublicKey`. -/
def pk : ImpType := .adt "PublicKey" []

/-- `fn pick(b: Result<PublicKey, i64>) -> (PublicKey, Algorithm)
    { let o = f(); (b.unwrap(), o.expect(msg)) }`. -/
def pickDef : TExpr :=
  let t : ImpType := .tuple [pk, alg]
  let u : TExpr := .mk (.app "unwrap" [.mk (.var "b") (.result pk .int)]) pk
  let e : TExpr := .mk (.app "expect" [.mk (.var "o") (.option alg),
    .mk (.var "msg") .str]) alg
  let body : TExpr := .mk (.tuple [u, e]) t
  let inner : TExpr := .mk (.letBind "o" (.mk (.app "f" []) (.option alg)) body) t
  .mk (.letBind "b" (.mk (.var "b") (.result pk .int)) inner) t

/-- The emitted file of `pick`. -/
def file : String :=
  toLeanCertifiedFileTyped [("pick", pickDef)] "Test" (procTdefs := [("pick", pickDef)])

#guard (file.splitOn
  "  (Option.getD (Except.toOption b) default, Option.getD o default)\n").length == 2
#guard (file.splitOn "class TestDeps where\n  f : Option (Algorithm)\n\n").length == 2
#guard (file.splitOn "  unwrap (").length == 1 && (file.splitOn "  expect (").length == 1
#guard (file.splitOn ("def Algorithm.inhabitant : Algorithm := Algorithm.impl.2\n" ++
  "instance : Inhabited Algorithm := ⟨Algorithm.inhabitant⟩\n")).length == 2
#guard (file.splitOn ("def PublicKey.inhabitant : PublicKey := PublicKey.impl.2\n" ++
  "instance : Inhabited PublicKey := ⟨PublicKey.inhabitant⟩\n")).length == 2
#guard (file.splitOn "\naxiom ").length == 1

/-- The `def_id` node of the item `p` of krate `k` of kind `kind`, interned at `id`. -/
def tyDid (id : Nat) (k : String) (p : List String) (loc : Bool) (kind : String) : Json :=
  Json.mkObj [("contents", Json.mkObj [("id", id), ("value", Json.mkObj [("krate", .str k),
    ("path", Json.arr (p.toArray.map fun s =>
      Json.mkObj [("data", Json.mkObj [("TypeNs", .str s)]), ("disambiguator", (0 : Nat))])),
    ("is_local", .bool loc), ("kind", .str kind)])])]

/-- The enum `utils::Error` of the crate, `Algorithm` of `libcrux_kem` and of
    `libcrux_hkdf`, a variant of the first, `Error` and `PublicKey` of `libcrux_kem`,
    and the first `Algorithm` again. -/
def collidingExport : Json := Json.arr #[
  Json.mkObj [("kind", Json.mkObj [("Enum", Json.arr #[])]),
    ("def_id", tyDid 1 "bertie" ["utils", "Error"] true "Enum")],
  tyDid 2 "libcrux_kem" ["Algorithm"] false "Enum",
  tyDid 3 "libcrux_hkdf" ["Algorithm"] false "Enum",
  tyDid 4 "libcrux_kem" ["Algorithm", "X25519"] false "Variant",
  tyDid 5 "libcrux_kem" ["Error"] false "Enum",
  tyDid 6 "libcrux_kem" ["PublicKey"] false "Enum",
  tyDid 2 "libcrux_kem" ["Algorithm"] false "Enum"]

/-- The krate and path names of the `def_id` nodes of the export `j`. -/
def keys (j : Json) : List (Option (String × Array String)) :=
  match j with
  | .arr xs => xs.toList.map fun d => HaxAdapter.defIdKeyOf? (HaxAdapter.defIdValue d)
  | _ => []

#guard (keys <$> HaxAdapter.qualifyExternalAdtCollisions collidingExport).toOption ==
  some [none, some ("libcrux_kem", #["libcrux_kem_Algorithm"]),
    some ("libcrux_hkdf", #["libcrux_hkdf_Algorithm"]),
    some ("libcrux_kem", #["libcrux_kem_Algorithm", "X25519"]),
    some ("libcrux_kem", #["libcrux_kem_Error"]), some ("libcrux_kem", #["PublicKey"]),
    some ("libcrux_kem", #["libcrux_kem_Algorithm"])]

-- An export without a collision is returned unchanged.
#guard (HaxAdapter.qualifyExternalAdtCollisions
    (Json.arr #[tyDid 2 "libcrux_kem" ["Algorithm"] false "Enum",
      tyDid 6 "libcrux_kem" ["PublicKey"] false "Enum"])).toOption ==
  some (Json.arr #[tyDid 2 "libcrux_kem" ["Algorithm"] false "Enum",
    tyDid 6 "libcrux_kem" ["PublicKey"] false "Enum"])

end UnwrapOpaque

/-! ## Builtin heads defined by the crate, and `partial` only on cycles

A function or constant of the crate whose short name is a builtin head (a free
`fn new` beside `Vec::new`) is qualified by its parent module, or at the crate root
by its krate, at the definition and at every call (`HaxAdapter.fnNameCollisions`,
`HaxAdapter.extractDefIdName`); `alloc::vec::Vec::new` keeps the head `new`, which
prints as `#[]`. The definitions of a file with a `partial` definition are emitted by
the strongly connected components of the call graph (`ClassHooks.orderGroups`), so a
definition on no cycle is an ordinary `def`. -/

namespace BuiltinShadowCycles

open Lean Hax.HaxAdapter

/-- A path segment of a `DefId` with the data `d`. -/
def segJ (d : Json) : Json := Json.mkObj [("data", d), ("disambiguator", (0 : Nat))]

/-- A `DefId` of `krate` with the path segments `segs`. -/
def didJ (krate : String) (segs : List Json) : Json :=
  Json.mkObj [("contents", Json.mkObj [("value", Json.mkObj [("krate", Json.str krate),
    ("path", Json.arr segs.toArray)])])]

/-- `u32`. -/
def u32T : Json := Json.mkObj [("value", Json.mkObj [("Uint", Json.str "U32")])]

/-- An expression node of type `u32`. -/
def nodeT (c : Json) : Json := Json.mkObj [("ty", u32T), ("contents", c)]

/-- A call of the item `did` on `args`. -/
def callT (did : Json) (args : List Json) : Json :=
  nodeT (Json.mkObj [("Call", Json.mkObj [
    ("fun", nodeT (Json.mkObj [("GlobalName", Json.mkObj [
      ("item", Json.mkObj [("value", Json.mkObj [("def_id", did)])])])])),
    ("args", Json.arr args.toArray)])])

/-- The local variable `n`. -/
def varT (n : String) : Json :=
  nodeT (Json.mkObj [("VarRef", Json.mkObj [("id", Json.mkObj [("name", Json.str n)])])])

/-- The function item `nm` with `DefId` `did`, one parameter `x: u32` and the body
    `body`. -/
def fnT (did : Json) (nm : String) (body : Json) : Json :=
  Json.mkObj [("def_id", did), ("ident", Json.arr #[Json.str nm]),
    ("kind", Json.mkObj [("Fn", Json.mkObj [("def", Json.mkObj [
    ("params", Json.arr #[Json.mkObj [("pat", Json.mkObj [("contents", Json.mkObj [
      ("Binding", Json.mkObj [("var", Json.mkObj [("name", Json.str "x")])])])]),
      ("ty", u32T)]]), ("ret", u32T), ("body", body)])])])]

/-- The crate's `k::m::new`. -/
def localNew : Json :=
  didJ "k" [segJ (Json.mkObj [("TypeNs", "m")]), segJ (Json.mkObj [("ValueNs", "new")])]

/-- `alloc::vec::Vec::new`, an inherent method of `alloc`. -/
def vecNew : Json :=
  didJ "alloc" [segJ (Json.mkObj [("TypeNs", "vec")]), segJ (Json.str "Impl"),
    segJ (Json.mkObj [("ValueNs", "new")])]

/-- `fn new(x) { x }` and `fn user(x) { new(Vec::new()) }` of the module `k::m`. -/
def shadowExport : Json :=
  Json.arr #[fnT localNew "new" (varT "x"),
    fnT (didJ "k" [segJ (Json.mkObj [("TypeNs", "m")]),
      segJ (Json.mkObj [("ValueNs", "user")])]) "user"
      (callT localNew [callT vecNew []])]

-- `new` is a builtin head the crate defines; the crate's `new` is `m_new` at its
-- definition and its call, and `Vec::new` keeps the head `new`.
#guard fnNameCollisions shadowExport == ["new"]
#guard match parseHaxFileWithTExpr shadowExport with
  | .ok (_, _, _, proc) =>
    let p : List (String × TExpr) := proc
    p.map (·.1) == ["m_new", "user"] && (p.lookup "user").map TExpr.erase ==
      some (ImpExpr.letBind "x" (.var "x") (ImpExpr.app "m_new" [ImpExpr.app "new" []]))
  | .error _ => false
-- At the crate root the crate's `new` is qualified by its krate.
#guard extractDefIdName (didJ "k" [segJ (Json.mkObj [("ValueNs", "new")])]) ["new"] == "k_new"
#guard extractDefIdName vecNew ["new"] == "new"

-- Definitions on no cycle are components of their own, in dependency order; the
-- cycle `a ↔ b` is one component; a self-reference is no edge.
#guard (({} : ClassEmit.ClassHooks).orderGroups (fun _ => none)
    [("user", "U", ["a", "K"]), ("a", "A", ["b"]), ("b", "B", ["a", "K"]),
     ("K", "C", []), ("p", "P", ["p"])]) == [["C"], ["A", "B"], ["U"], ["P"]]
#guard (({} : ClassEmit.ClassHooks).orderGroups (fun _ => none)
    [("f", "F", ["g"]), ("g", "G", [])]) == [["G"], ["F"]]

end BuiltinShadowCycles

/-! ## `unwrap` on the adapter's `Option` and `Result`, generic functions by their names

The adapter reads `core`'s `Option<T>` and `Result<T, E>` as the ADTs `Option` and
`Result`; a call of `unwrap` or `expect` on a receiver of such a type, behind a
reference or not, is marked like one on `ImpType.option` and `ImpType.result`
(`unwrapMarker?`). The class plan names a generic function and the callee of a call
with type arguments as the adapter names the definition and the call
(`ClassEmit.genericFns`, `ClassEmit.typeArgCallsOf`): the crate's generic `m::new`
is `m_new`, which gets the binders of its type parameters and the head of its type
arguments at a call, and `Vec::new::<u32>` keeps the builtin head `new`, which is
no callee of the plan. -/

namespace GenericNames

open Lean Hax.HaxAdapter BuiltinShadowCycles

/-- The opaque `PrivateKey`. -/
def sk : ImpType := .adt "PrivateKey" []

/-- The receiver type `Result<PrivateKey, Error>` as the adapter reads it. -/
def resTy : ImpType := .adt "Result" [sk, .adt "Error" []]

#guard (markNamedProj (.mk (.app "unwrap" [.mk (.app "dec" [.mk (.var "b") .int]) resTy])
    sk)).erase == .app "::unwrapResult" [.app "dec" [.var "b"]]
#guard (markNamedProj (.mk (.app "expect" [.mk (.var "o") (.ref (.adt "Option" [.int]) false),
    .mk (.var "m") .str]) .int)).erase == .app "::unwrapOption" [.var "o"]
-- An ADT of another name keeps the call.
#guard (markNamedProj (.mk (.app "unwrap" [.mk (.var "o") (.adt "Opt" [.int])]) .int)).erase ==
  .app "unwrap" [.var "o"]

/-- `fn decap(b: u32) -> PrivateKey { dec(b).unwrap() }`, with `dec` external. -/
def decapDef : TExpr :=
  .mk (.letBind "b" (.mk (.var "b") .int)
    (.mk (.app "unwrap" [.mk (.app "dec" [.mk (.var "b") .int]) resTy]) sk)) sk

/-- The emitted file of `decap`. -/
def decapFile : String :=
  toLeanCertifiedFileTyped [("decap", decapDef)] "Test" (procTdefs := [("decap", decapDef)])

#guard (decapFile.splitOn "Option.getD (Except.toOption (dec b)) default").length == 2
#guard (decapFile.splitOn "  unwrap (").length == 1

/-- A call of the item `did` with the type arguments `targs` on `args`. -/
def callTyT (did : Json) (targs args : List Json) : Json :=
  nodeT (Json.mkObj [("Call", Json.mkObj [
    ("fun", nodeT (Json.mkObj [("GlobalName", Json.mkObj [
      ("item", Json.mkObj [("value", Json.mkObj [("def_id", did),
        ("generic_args", Json.arr (targs.map fun t => Json.mkObj [("Type", t)]).toArray),
        ("in_trait", Json.null)])])])])),
    ("args", Json.arr args.toArray)])])

/-- The generics `<D>`. -/
def genD : Json := Json.mkObj [("params", Json.arr #[Json.mkObj [
  ("kind", Json.mkObj [("Type", Json.mkObj [])]),
  ("name", Json.mkObj [("Plain", Json.mkObj [("name", Json.str "D")])])]])]

/-- The function item `nm<D>` with `DefId` `did`, one parameter `x: u32` and the
    body `body`. -/
def fnGenT (did : Json) (nm : String) (body : Json) : Json :=
  Json.mkObj [("def_id", did), ("ident", Json.arr #[Json.str nm]),
    ("kind", Json.mkObj [("Fn", Json.mkObj [("ident", Json.arr #[Json.str nm]),
      ("generics", genD), ("def", Json.mkObj [
    ("params", Json.arr #[Json.mkObj [("pat", Json.mkObj [("contents", Json.mkObj [
      ("Binding", Json.mkObj [("var", Json.mkObj [("name", Json.str "x")])])])]),
      ("ty", u32T)]]), ("ret", u32T), ("body", body)])])])]

/-- `fn new<D>(x) { x }` and `fn user<D>(x) { new::<D>(Vec::new::<u32>()) }` of the
    module `k::m`, with `u32` for the type argument `D`. -/
def genericShadowExport : Json :=
  Json.arr #[fnGenT localNew "new" (varT "x"),
    fnGenT (didJ "k" [segJ (Json.mkObj [("TypeNs", "m")]),
      segJ (Json.mkObj [("ValueNs", "user")])]) "user"
      (callTyT localNew [u32T] [callTyT vecNew [u32T] []])]

/-- The class plan of `genericShadowExport`. -/
def genericShadowPlan : ClassEmit.ClassHooks :=
  ClassEmit.plan (Json.arr #[]) genericShadowExport

#guard genericShadowPlan.genericFns.map (·.name) == ["m_new", "user"]
#guard genericShadowPlan.addBinders "m_new" "def m_new (x : Int) : Int := x" ==
  "def m_new {D : Type} [Inhabited D] (x : Int) : Int := x"
#guard genericShadowPlan.typeArgCalls.map (·.1) == ["user"]
#guard ((genericShadowPlan.typeArgCallHeads (fun _ => none) (fun _ => []) "user").toOption.map
  (·.map (·.1))) == some ["m_new"]

end GenericNames

/-! ## A type parameter in a `Deps` field

A Rust argument type `impl Rng` is the type parameter `impl_Rng` of the function
that takes it. An external function called at it, and a generic function of the
crate made a `Deps` operation, are `Deps` fields that bind the parameter
(`depFieldBinders`), so the emitted file elaborates under `autoImplicit false`,
which its header sets. -/

namespace ImplTraitDeps

/-- The type parameter `impl_Rng`. -/
def rng : ImpType := .typeVar "impl_Rng"

/-- `fn draw(rng: &mut impl Rng, b: &[u8]) { let _s = sign(rng); fill(rng, b) }`,
    with `fill` and `sign` external. -/
def drawDef : TExpr :=
  let t : ImpType := .tuple [rng, .slice (.uint .w8)]
  .mk (.letBind "rng" (.mk (.var "rng") (.ref rng true))
    (.mk (.letBind "b" (.mk (.var "b") (.slice (.uint .w8)))
      (.mk (.letBind "_s" (.mk (.app "sign" [.mk (.var "rng") (.ref rng true)]) rng)
        (.mk (.app "fill" [.mk (.var "rng") (.ref rng true),
          .mk (.var "b") (.slice (.uint .w8))]) t)) t)) t)) t

/-- The class plan of `draw`: `draw` and `sign` are generic in `impl_Rng`, and
    `draw` calls `sign` at it. -/
def drawHooks : ClassEmit.ClassHooks :=
  { genericFns := [{ name := "sign", typeParams := ["impl_Rng"], bounds := [] },
      { name := "draw", typeParams := ["impl_Rng"], bounds := [] }],
    typeArgCalls := [("draw", [("sign", [rng])])] }

/-- The emitted file of `draw`. -/
def drawFile : String :=
  toLeanCertifiedFileTyped [("draw", drawDef)] "Test" (procTdefs := [("draw", drawDef)])
    (classHooks := drawHooks)

#guard (drawFile.splitOn "-/\n\nset_option autoImplicit false\n").length == 2
#guard (drawFile.splitOn ("class TestDeps where\n" ++
  "  sign {impl_Rng : Type} [Inhabited impl_Rng] (a : impl_Rng) : impl_Rng\n" ++
  "  fill {impl_Rng : Type} [Inhabited impl_Rng] (a : impl_Rng) (b : Array (Int)) : " ++
  "impl_Rng × Array (Int)\n")).length == 2
#guard (drawFile.splitOn "  let _s := (sign (impl_Rng := impl_Rng)) rng\n").length == 2

end ImplTraitDeps

end Hax.EmitterRegressions
