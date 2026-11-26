/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/

module

public import HaxLean.Rust
public meta import Lean.Meta.Tactic.Simp.RegisterCommand
public meta import Lean.Elab.Command

/-!
# A prelude for the Aeneas Lean backend over the vendored Aeneas `Std` model

The Aeneas Lean backend prints code against the package `Aeneas`. This module gives the
names that output uses beyond the vendored `HaxLean.Aeneas.Std` (`HaxLean/Rust`, Aeneas commit
`6852e647`), so a backend file elaborates with `import Aeneas` replaced by
`import HaxLean.AeneasBackendPrelude`:

* `Result` is `HaxLean.Aeneas.Std.RustM`, with `Result.ok`, `Result.fail`, `Result.div`;
* `core.iter.range.Step`, `core.iter.range.StepUsize`, `core.iter.range.StepU8` to
  `core.iter.range.StepU64` and `core.iter.range.IteratorRange.next`, the iteration of
  `start..end`;
* the simp attributes `global_simps`, `rust_loop_body` and `rust_loop`, which the backend
  places on its definitions;
* the command `open N hiding namespace a b` and the `CoreModels.core` names the output of
  the hax 0.4.2 Lean backend (Aeneas `build-183e4f0`) uses beside `HaxLean.Aeneas.Std`: `Option`
  with `Some` and `None`, `ops.range.Range`, `iter.range.Step`,
  `Usize.Insts.CoreIterRangeStep`, `Range::next`, and `wrapping_add`, `wrapping_sub`,
  `wrapping_mul` on unsigned scalars in `RustM`. A file of that output elaborates with
  `import Aeneas` replaced by `import HaxLean.AeneasBackendPrelude`, `import CoreModels`
  removed, and the Mathlib linter options removed.

The Aeneas release that printed the output (commit `b08bf81`) defines `Result` as an
interaction tree over the effect `RustEffect`; the vendored model defines it as the flat
type with `ok`, `fail` and `div`. `core.iter.range.Step` here carries the comparison and
`forward_checked` only; upstream it also carries the `Clone` and `PartialOrd` instances
and `steps_between`, `backward_checked`. `IteratorRange.next` follows the upstream
definition with `clone` the identity and `lt` the comparison of values.
-/

register_simp_attr global_simps
register_simp_attr rust_loop_body
register_simp_attr rust_loop

open Lean Elab Command in
/-- `alias_namespace A => B`: each public declaration `B.n` gets the alias `A.n`, and each
namespace above such an alias is registered, so that `A.n`, `open A.m` and `open A.m (n)` resolve
to the declarations under `B`. The aliases are visible to the importers of the module that runs
the command. A module that extends the prelude under `B` runs the command again at its end; an
existing alias is not added twice. -/
elab "alias_namespace " a:ident " => " b:ident : command => do
  let src := b.getId
  let tgt := a.getId
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, _) in env.constants.toList do
    if src.isPrefixOf n && !n.isInternal && !isPrivateName n then
      names := names.push n
  for n in names do
    let n' := n.replacePrefix src tgt
    unless (getAliases env n' false).contains n do
      modifyEnv fun e => addAlias e n' n
    let mut ns := n'.getPrefix
    while !ns.isAnonymous do
      modifyEnv fun e => e.registerNamespace ns
      ns := ns.getPrefix

@[expose] public section

set_option autoImplicit false

namespace HaxLean.Aeneas.Std

/-- The result type of the Aeneas backend output. -/
abbrev Result := RustM

/-- A value. -/
abbrev Result.ok {α : Type} (v : α) : Result α := RustM.ok v

/-- A failure. -/
abbrev Result.fail {α : Type} (e : Error) : Result α := RustM.fail e

/-- Divergence. -/
abbrev Result.div {α : Type} : Result α := RustM.div

/-- The operations of `core::iter::Step` that `Range::next` uses. -/
structure core.iter.range.Step (Self : Type) where
  lt : Self → Self → RustM Bool
  forward_checked : Self → Usize → RustM (Option Self)

/-- `forward_checked` on an unsigned scalar: `start + n` when it is in range. -/
def core.iter.range.UScalarStep.forward_checked {ty : UScalarTy}
    (start : UScalar ty) (n : Usize) : RustM (Option (UScalar ty)) :=
  if h : start.val + n.val < 2 ^ ty.numBits then
    .ok (some (UScalar.ofNatCore (start.val + n.val) h))
  else .ok none

/-- `Step` on an unsigned scalar type. -/
def core.iter.range.UScalarStep (ty : UScalarTy) : core.iter.range.Step (UScalar ty) where
  lt a b := .ok (decide (a.val < b.val))
  forward_checked := core.iter.range.UScalarStep.forward_checked

/-- `Step` on `usize`. -/
abbrev core.iter.range.StepUsize := core.iter.range.UScalarStep .Usize

/-- `Step` on `u8`. -/
abbrev core.iter.range.StepU8 := core.iter.range.UScalarStep .U8

/-- `Step` on `u16`. -/
abbrev core.iter.range.StepU16 := core.iter.range.UScalarStep .U16

/-- `Step` on `u32`. -/
abbrev core.iter.range.StepU32 := core.iter.range.UScalarStep .U32

/-- `Step` on `u64`. -/
abbrev core.iter.range.StepU64 := core.iter.range.UScalarStep .U64

/-- `Range::next`: `some start` and the range from `start + 1` when `start < end`, `none`
    and the range unchanged otherwise. -/
def core.iter.range.IteratorRange.next {A : Type} (StepInst : core.iter.range.Step A)
    (range : core.ops.range.Range A) : RustM (Option A × core.ops.range.Range A) := do
  let cmp ← StepInst.lt range.start range.end
  if cmp then
    let n ← StepInst.forward_checked range.start (UScalar.ofNatCore 1 (by
      show 1 < 2 ^ System.Platform.numBits
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide))
    match n with
    | none => .fail .panic
    | some n => .ok (some range.start, { range with start := n })
  else .ok (none, range)

end HaxLean.Aeneas.Std

namespace CoreModels.Command

open Lean Elab Command

/-- `open N hiding namespace a b`: opens the namespace `N` except every declaration under
    `N.a` and `N.b`. The command of the hax Lean library `CoreModels.Command`
    (cryspen/hax, `hax-lib/proof-libs/lean`, Apache-2.0). -/
syntax (name := openHidingNs) "open" ident "hiding" "namespace" ident+ : command

/-- Elaborates `open N hiding namespace a b` as `open N hiding` the declarations under
    `N.a` and `N.b`. -/
@[command_elab openHidingNs]
meta def elabOpenHidingNs : CommandElab := fun stx => do
  let nsStx : Ident := ⟨stx[1]⟩
  let subs : Array Ident := stx[4].getArgs.map (⟨·⟩)
  let ns ← resolveUniqueNamespace nsStx
  let except : List Name := (← getEnv).constants.fold (init := []) fun acc nm _ =>
    if subs.any (fun sub => (ns ++ sub.getId).isPrefixOf nm) then
      nm.replacePrefix ns .anonymous :: acc
    else acc
  activateScoped ns
  modifyScope fun s => { s with openDecls := OpenDecl.simple ns except :: s.openDecls }

end CoreModels.Command

/-! ## The `CoreModels.core` names of the Aeneas backend output

The hax Lean library `CoreModels` gives the `core` items the backend output calls, under
`CoreModels.core`; the output opens `HaxLean.Aeneas.Std` without its `core` namespace. The names
below are those items over the vendored `HaxLean.Aeneas.Std` model. -/

namespace CoreModels.core

open HaxLean.Aeneas.Std HaxLean.Aeneas.Std.ScalarElab

namespace option

/-- Rust's `Option`: Lean's `Option`. -/
abbrev Option := _root_.Option

/-- `Option::Some`. -/
@[match_pattern] abbrev Option.Some {T : Type} (x : T) : Option T := _root_.Option.some x

/-- `Option::None`. -/
@[match_pattern] abbrev Option.None {T : Type} : Option T := _root_.Option.none

end option

/-- `core::ops::range::Range`: the vendored `Range`. -/
abbrev ops.range.Range := HaxLean.Aeneas.Std.core.ops.range.Range

/-- `core::iter::range::Step`: the comparison and `forward_checked`. -/
abbrev iter.range.Step := HaxLean.Aeneas.Std.core.iter.range.Step

/-- `Step` on `usize`. -/
abbrev Usize.Insts.CoreIterRangeStep : iter.range.Step Usize :=
  HaxLean.Aeneas.Std.core.iter.range.StepUsize

/-- `Iterator::next` on `Range<A>`. -/
abbrev ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next :=
  @HaxLean.Aeneas.Std.core.iter.range.IteratorRange.next

uscalar /-- `wrapping_add` on an unsigned scalar, in `RustM`. -/
def num.«%S».wrapping_add (x y : «%S») : RustM «%S» :=
  .ok (HaxLean.Aeneas.Std.core.num.«%S».wrapping_add x y)

uscalar /-- `wrapping_sub` on an unsigned scalar, in `RustM`. -/
def num.«%S».wrapping_sub (x y : «%S») : RustM «%S» :=
  .ok (HaxLean.Aeneas.Std.core.num.«%S».wrapping_sub x y)

uscalar /-- `wrapping_mul` on an unsigned scalar, in `RustM`. -/
def num.«%S».wrapping_mul (x y : «%S») : RustM «%S» :=
  .ok (HaxLean.Aeneas.Std.core.num.«%S».wrapping_mul x y)

/-- `core::slice::{[T]}::len` in `RustM`: the vendored pure `Slice.len`
    (`backends/lean/Aeneas/Std/Slice.lean`, `Slice.len`, `@[rust_fun "core::slice::{[@T]}::len"
    -canFail -lift]`), which the backend output calls through the lifted form. -/
def slice.Slice.len {T : Type} (s : Slice T) : RustM Usize :=
  .ok (HaxLean.Aeneas.Std.Slice.len s)

/-- `<usize as SliceIndex<[T]>>`: the vendored `SliceIndexUsizeSlice`
    (`backends/lean/Aeneas/Std/Slice.lean`, `core.slice.index.SliceIndexUsizeSlice`). -/
abbrev Usize.Insts.CoreSliceIndexSliceIndexSliceT (T : Type) :
    HaxLean.Aeneas.Std.core.slice.index.SliceIndex Usize (Slice T) T :=
  HaxLean.Aeneas.Std.core.slice.index.SliceIndexUsizeSlice T

end CoreModels.core

namespace CoreModels.alloc

open HaxLean.Aeneas.Std

/-- `alloc::vec::{Vec<T>}::len` in `RustM`: the vendored pure `Vec.len`
    (`backends/lean/Aeneas/Std/Vec.lean`, `Vec.len`, `-canFail -lift`), which the backend
    output calls through the lifted form. The pure form stays `HaxLean.Aeneas.Std.alloc.vec.Vec.len`. -/
def vec.Vec.len {T : Type} (v : HaxLean.Aeneas.Std.alloc.vec.Vec T) : RustM Usize :=
  .ok (HaxLean.Aeneas.Std.alloc.vec.Vec.len v)

/-- `<Vec<T> as IndexMut<I>>::index_mut`: the vendored `Vec.index_mut`
    (`backends/lean/Aeneas/Std/Vec.lean`, `Vec.index_mut`), under the instance name the
    backend output uses. -/
def vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut {T I Output : Type}
    (inst : HaxLean.Aeneas.Std.core.slice.index.SliceIndex I (Slice T) Output)
    (self : HaxLean.Aeneas.Std.alloc.vec.Vec T) (i : I) :
    RustM (Output × (Output → HaxLean.Aeneas.Std.alloc.vec.Vec T)) :=
  HaxLean.Aeneas.Std.alloc.vec.Vec.index_mut inst self i

end CoreModels.alloc

namespace HaxLean.Aeneas.Discriminant

open Lean

/-- The attribute `@[discriminant ty]` or `@[discriminant ty [v, ...]]` the backend places on
    an enumeration. It derives the `Discriminant` instance upstream
    (`backends/lean/Aeneas/Data/Discriminant.lean`, syntax `readDiscriminant`); here it
    accepts the syntax and does nothing. -/
syntax (name := readDiscriminant) "discriminant" ident ("[" num,* "]")? : attr

meta initialize registerBuiltinAttribute {
  ref := by exact decl_name%
  name := `readDiscriminant
  descr := "accepts @[discriminant ty] and does nothing"
  applicationTime := .afterTypeChecking
  add := fun _ _ _ => pure ()
}

end HaxLean.Aeneas.Discriminant

/-! The printed output names the vendored model `Aeneas.*`, as upstream does; the model lives
under `HaxLean.Aeneas` so that it does not clash with the Aeneas package. The aliases below are
the only place where `Aeneas.*` names the vendored model. -/

alias_namespace Aeneas => HaxLean.Aeneas

/-! The scalar literals `n#u32`, `n#i8`, … are scoped to `HaxLean.Aeneas.Std`. The printed output
opens the alias `Aeneas.Std`, which does not activate that scope, so the same literals are scoped
to `Aeneas.Std` here as well, elaborating to the vendored model. -/

namespace Aeneas.Std

scoped macro:max x:term:max noWs "#u8"    : term =>
  `(HaxLean.Aeneas.Std.U8.ofNat $x (by first | decide | omega))
scoped macro:max x:term:max noWs "#u16"   : term =>
  `(HaxLean.Aeneas.Std.U16.ofNat $x (by first | decide | omega))
scoped macro:max x:term:max noWs "#u32"   : term =>
  `(HaxLean.Aeneas.Std.U32.ofNat $x (by first | decide | omega))
scoped macro:max x:term:max noWs "#u64"   : term =>
  `(HaxLean.Aeneas.Std.U64.ofNat $x (by first | decide | omega))
scoped macro:max x:term:max noWs "#u128"  : term =>
  `(HaxLean.Aeneas.Std.U128.ofNat $x (by first | decide | omega))
scoped macro:max x:term:max noWs "#usize" : term =>
  `(HaxLean.Aeneas.Std.Usize.ofNat $x (by first | decide | omega))
scoped macro:max x:term:max noWs "#i8"    : term =>
  `(HaxLean.Aeneas.Std.I8.ofInt $x (by first | decide | omega))
scoped macro:max x:term:max noWs "#i16"   : term =>
  `(HaxLean.Aeneas.Std.I16.ofInt $x (by first | decide | omega))
scoped macro:max x:term:max noWs "#i32"   : term =>
  `(HaxLean.Aeneas.Std.I32.ofInt $x (by first | decide | omega))
scoped macro:max x:term:max noWs "#i64"   : term =>
  `(HaxLean.Aeneas.Std.I64.ofInt $x (by first | decide | omega))
scoped macro:max x:term:max noWs "#i128"  : term =>
  `(HaxLean.Aeneas.Std.I128.ofInt $x (by first | decide | omega))
scoped macro:max x:term:max noWs "#isize" : term =>
  `(HaxLean.Aeneas.Std.Isize.ofInt $x (by first | decide | omega))

end Aeneas.Std
